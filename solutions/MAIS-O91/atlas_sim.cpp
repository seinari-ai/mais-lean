// MAIS-O91 Exact Coin-Line Simulator (BC, Exact-DP RL, NTK, Deep-Dives)
// Implements MAIS-A8 exact conventions:
//   - Encoding: x_a(p, c) = (1, p, c)
//   - Network:  f_theta(x) = scale * sum_{j=1}^m a_j * max(u_j . x, 0)
//               standard: scale = 1, a_j ~ N(0, sigma^2), u_j ~ N(0, sigma^2 I_3)
//               NTK:      scale = 1/sqrt(m), a_j ~ N(0, 1), u_j ~ N(0, I_3)
//   - Backprop: phi'(z) = 1{z > 0} (so phi'(0) = 0)
//   - Probe:    s* = (ceil(L/2), 0), x* = (1, ceil(L/2), 0)
//   - BC loss:  L_eps(theta) = sum_{(p,c) in S} nu_eps(p,c) * log(1 + exp(-y_{p,c} f_theta(x_{p,c})))
//               nu_eps(p,c) = mu_eps(c) / L, y_{p,c} = sign(c - p)
//   - RL ret:   J_eps(theta) = sum_{c=1}^L mu_eps(c) * (1/(L+1)) * sum_{p=0}^L V_{2L}(p; c)
//               V_0(c) = 1, V_0(p!=c) = 0;
//               V_h(p!=c) = pi_{p,c} V_{h-1}(min(p+1,L)) + (1 - pi_{p,c}) V_{h-1}(max(p-1,0))
//               Exact reverse-mode DP adjoint gives exact dJ_eps / dz_{p,c}.

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <omp.h>
#include <sstream>
#include <string>
#include <vector>

// Deterministic SplitMix64 + Box-Muller RNG (cross-platform, bit-reproducible)
struct Rng {
    uint64_t state;
    bool has_spare = false;
    double spare = 0.0;

    explicit Rng(uint64_t seed) : state(seed) {}

    inline uint64_t next_u64() {
        uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }

    inline double next_u01() {
        // Uniform in (0, 1) strictly away from 0 for log
        return (static_cast<double>(next_u64() >> 11) + 0.5) * (1.0 / 9007199254740992.0);
    }

    inline double next_normal() {
        if (has_spare) {
            has_spare = false;
            return spare;
        }
        double u1 = next_u01();
        double u2 = next_u01();
        double r = std::sqrt(-2.0 * std::log(u1));
        double theta = 6.283185307179586476925286766559 * u2;
        spare = r * std::sin(theta);
        has_spare = true;
        return r * std::cos(theta);
    }
};

static inline uint64_t hash_seed(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f) {
    uint64_t h = 0x243f6a8885a308d3ULL;
    auto mix = [&](uint64_t x) {
        h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9ULL;
        h = (h ^ (h >> 27)) * 0x94d049bb133111ebULL;
        h ^= (h >> 31);
    };
    mix(a); mix(b); mix(c); mix(d); mix(e); mix(f);
    return h;
}

template <typename Real>
static inline Real sigmoid_r(Real z) {
    if (z >= Real(0)) {
        Real ez = std::exp(-z);
        return Real(1) / (Real(1) + ez);
    } else {
        Real ez = std::exp(z);
        return ez / (Real(1) + ez);
    }
}

template <typename Real>
static inline Real softplus_neg_r(Real z) {
    // log(1 + exp(-z)) stably
    if (z >= Real(0)) {
        return std::log1p(std::exp(-z));
    } else {
        return -z + std::log1p(std::exp(z));
    }
}

template <typename Real>
struct CoinEnv {
    int L;
    int H;
    int p_star;
    Real eps;
    bool eps_zero;
    int c_min; // L if eps==0 else 1
    std::vector<Real> mu; // mu[c] for c=0..L

    // Flattened active nonterminal states (p, c) with c >= c_min and p != c
    int num_states;
    std::vector<int> st_p;
    std::vector<int> st_c;
    std::vector<Real> st_x1; // p
    std::vector<Real> st_x2; // c
    std::vector<Real> st_nu; // BC weight nu_eps(p,c) = mu[c]/L
    std::vector<Real> st_y;  // +1 if c > p else -1
    // Map (c, p) -> state index (-1 if p == c or c < c_min)
    std::vector<int> state_idx; // size (L+1)*(L+1)

    CoinEnv(int L_, Real eps_) : L(L_), H(2 * L_), p_star((L_ + 1) / 2), eps(eps_), eps_zero(eps_ == Real(0)) {
        c_min = eps_zero ? L : 1;
        mu.assign(L + 1, Real(0));
        if (eps_zero) {
            mu[L] = Real(1);
        } else {
            Real invL = Real(1) / Real(L);
            for (int c = 1; c <= L; ++c) mu[c] = eps * invL;
            mu[L] += (Real(1) - eps);
        }
        state_idx.assign((L + 1) * (L + 1), -1);
        for (int c = c_min; c <= L; ++c) {
            for (int p = 0; p <= L; ++p) {
                if (p == c) continue;
                int idx = static_cast<int>(st_p.size());
                state_idx[c * (L + 1) + p] = idx;
                st_p.push_back(p);
                st_c.push_back(c);
                st_x1.push_back(Real(p));
                st_x2.push_back(Real(c));
                st_nu.push_back(mu[c] / Real(L));
                st_y.push_back(c > p ? Real(1) : Real(-1));
            }
        }
        num_states = static_cast<int>(st_p.size());
    }
};

// Exact RL return J_eps and exact logit gradient dJ_eps / dz_s
// Workspace buffers passed in to avoid allocations
template <typename Real>
struct RlWorkspace {
    std::vector<Real> pi;       // (L+1)
    std::vector<Real> V;        // (H+1)*(L+1)
    std::vector<Real> lam_cur;  // (L+1)
    std::vector<Real> lam_prev; // (L+1)

    explicit RlWorkspace(int L)
        : pi(L + 1), V((2 * L + 1) * (L + 1)), lam_cur(L + 1), lam_prev(L + 1) {}
};

template <typename Real>
static Real compute_rl_value_and_grad(
    const CoinEnv<Real>& env,
    const Real* logits,
    Real* dJ_dz, // size num_states
    RlWorkspace<Real>& /*ws*/
) {
    const int L = env.L;
    const int H = env.H;
    const int stride = L + 1;
    const Real invLp1 = Real(1) / Real(L + 1);
    Real J_total = Real(0);

    // Stack-allocated tiny buffers (L <= 16 -> stride <= 17, H <= 32) for L1-resident branchless DP
    Real pi[17], q1m[17], sig_d[17];
    Real V[33][17];
    Real lam_a[17], lam_b[17];
    Real dJ_dpi[17];

    for (int c = env.c_min; c <= L; ++c) {
        const Real muc = env.mu[c];
        const int* row_idx = env.state_idx.data() + c * stride;

        // Single exp(-|z|) computes BOTH pi, 1-pi, and pi*(1-pi) accurately without underflow
        for (int p = 0; p <= L; ++p) {
            if (p == c) {
                pi[p] = Real(0); q1m[p] = Real(1); sig_d[p] = Real(0);
            } else {
                Real z = logits[row_idx[p]];
                Real az = std::abs(z);
                Real e = std::exp(-az);
                Real inv1pe = Real(1) / (Real(1) + e);
                if (z >= Real(0)) {
                    pi[p] = inv1pe;
                    q1m[p] = e * inv1pe;
                } else {
                    pi[p] = e * inv1pe;
                    q1m[p] = inv1pe;
                }
                sig_d[p] = e * inv1pe * inv1pe;
            }
        }

        // Forward DP: V[0][p] = (p == c) ? 1 : 0
        for (int p = 0; p <= L; ++p) V[0][p] = Real(0);
        V[0][c] = Real(1);

        for (int h = 1; h <= H; ++h) {
            const Real* Vprev = V[h - 1];
            Real* Vcur = V[h];
            // Left side: p = 0 .. c-1
            if (c > 0) {
                Vcur[0] = pi[0] * Vprev[1] + q1m[0] * Vprev[0];
                for (int p = 1; p < c; ++p) {
                    Vcur[p] = pi[p] * Vprev[p + 1] + q1m[p] * Vprev[p - 1];
                }
            }
            Vcur[c] = Real(1);
            // Right side: p = c+1 .. L
            if (c < L) {
                for (int p = c + 1; p < L; ++p) {
                    Vcur[p] = pi[p] * Vprev[p + 1] + q1m[p] * Vprev[p - 1];
                }
                Vcur[L] = pi[L] * Vprev[L] + q1m[L] * Vprev[L - 1];
            }
        }

        Real Jc = Real(0);
        for (int p = 0; p <= L; ++p) Jc += V[H][p];
        J_total += muc * (Jc * invLp1);

        // Reverse-mode adjoint (split left/right of absorbing state c -> zero branches)
        Real* lcur = lam_a;
        Real* lnxt = lam_b;
        const Real w0 = muc * invLp1;
        for (int p = 0; p <= L; ++p) {
            lcur[p] = (p == c) ? Real(0) : w0;
            dJ_dpi[p] = Real(0);
        }

        for (int h = H; h >= 1; --h) {
            const Real* Vprev = V[h - 1];
            for (int p = 0; p <= L; ++p) lnxt[p] = Real(0);
            if (c > 0) {
                Real l0 = lcur[0];
                dJ_dpi[0] += l0 * (Vprev[1] - Vprev[0]);
                lnxt[0] += l0 * q1m[0];
                if (1 != c) lnxt[1] += l0 * pi[0];
                for (int p = 1; p < c; ++p) {
                    Real lp = lcur[p];
                    dJ_dpi[p] += lp * (Vprev[p + 1] - Vprev[p - 1]);
                    lnxt[p - 1] += lp * q1m[p];
                    if (p + 1 != c) lnxt[p + 1] += lp * pi[p];
                }
            }
            if (c < L) {
                for (int p = c + 1; p < L; ++p) {
                    Real lp = lcur[p];
                    dJ_dpi[p] += lp * (Vprev[p + 1] - Vprev[p - 1]);
                    if (p - 1 != c) lnxt[p - 1] += lp * q1m[p];
                    lnxt[p + 1] += lp * pi[p];
                }
                Real lL = lcur[L];
                dJ_dpi[L] += lL * (Vprev[L] - Vprev[L - 1]);
                if (L - 1 != c) lnxt[L - 1] += lL * q1m[L];
                lnxt[L] += lL * pi[L];
            }
            std::swap(lcur, lnxt);
        }

        for (int p = 0; p <= L; ++p) {
            if (p != c) dJ_dz[row_idx[p]] = dJ_dpi[p] * sig_d[p];
        }
    }
    return J_total;
}

template <typename Real>
static Real compute_bc_loss_and_grad(
    const CoinEnv<Real>& env,
    const Real* logits,
    Real* ascent_w // -dL/dz_s
) {
    Real loss = Real(0);
    const int S = env.num_states;
    for (int s = 0; s < S; ++s) {
        Real y = env.st_y[s];
        Real margin = y * logits[s];
        Real nu = env.st_nu[s];
        loss += nu * softplus_neg_r(margin);
        // -dL/dz = nu * y * sigmoid(-margin)
        ascent_w[s] = nu * y * sigmoid_r(-margin);
    }
    return loss;
}

// Evaluate network and perform one ascent step with logit-space signal ascent_w
// Uses structure-of-arrays for fast vectorization across m neurons.
template <typename Real>
struct Net {
    int m;
    Real scale;
    std::vector<Real> a, u0, u1, u2;
    std::vector<Real> da, du0, du1, du2;

    Net(int m_, Real scale_)
        : m(m_), scale(scale_), a(m_), u0(m_), u1(m_), u2(m_), da(m_), du0(m_), du1(m_), du2(m_) {}

    void init_gaussian(Rng& rng, Real sigma) {
        for (int j = 0; j < m; ++j) {
            a[j]  = Real(rng.next_normal()) * sigma;
            u0[j] = Real(rng.next_normal()) * sigma;
            u1[j] = Real(rng.next_normal()) * sigma;
            u2[j] = Real(rng.next_normal()) * sigma;
        }
    }

    inline Real eval_probe(Real p_star) const {
        Real sum = Real(0);
        for (int j = 0; j < m; ++j) {
            Real pre = u0[j] + u1[j] * p_star;
            if (pre > Real(0)) sum += a[j] * pre;
        }
        return scale * sum;
    }

    inline void forward_states(const CoinEnv<Real>& env, Real* logits) const {
        const int S = env.num_states;
        const Real* __restrict__ x1 = env.st_x1.data();
        const Real* __restrict__ x2 = env.st_x2.data();
        const int M = m;
        const Real sc = scale;

        for (int s = 0; s < S; ++s) logits[s] = Real(0);
        for (int j = 0; j < M; ++j) {
            const Real aj = a[j] * sc;
            const Real u0j = u0[j];
            const Real u1j = u1[j];
            const Real u2j = u2[j];
            #pragma omp simd
            for (int s = 0; s < S; ++s) {
                Real pre = u0j + u1j * x1[s] + u2j * x2[s];
                Real pos = (pre > Real(0)) ? pre : Real(0);
                logits[s] += aj * pos;
            }
        }
    }

    inline bool backward_and_update(const CoinEnv<Real>& env, const Real* ascent_w, Real eta) {
        const int S = env.num_states;
        const int M = m;
        const Real* __restrict__ x1 = env.st_x1.data();
        const Real* __restrict__ x2 = env.st_x2.data();
        const Real step = eta * scale;
        bool any_moved = false;

        for (int j = 0; j < M; ++j) {
            const Real aj = a[j];
            const Real u0j = u0[j];
            const Real u1j = u1[j];
            const Real u2j = u2[j];
            Real daj = Real(0), du0j = Real(0), du1j = Real(0), du2j = Real(0);
            #pragma omp simd reduction(+:daj,du0j,du1j,du2j)
            for (int s = 0; s < S; ++s) {
                Real pre = u0j + u1j * x1[s] + u2j * x2[s];
                Real mask = (pre > Real(0)) ? Real(1) : Real(0);
                Real wm = ascent_w[s] * mask;
                daj  += wm * pre;
                du0j += wm;
                du1j += wm * x1[s];
                du2j += wm * x2[s];
            }
            if (daj != Real(0) || du0j != Real(0) || du1j != Real(0) || du2j != Real(0)) {
                any_moved = true;
                a[j] = aj + step * daj;
                const Real saj = step * aj;
                u0[j] = u0j + saj * du0j;
                u1[j] = u1j + saj * du1j;
                u2[j] = u2j + saj * du2j;
            }
        }
        return any_moved;
    }
};

// Unit test: finite-difference check of BC and RL gradients against exact analytic derivatives
static int run_unit_tests() {
    std::cout << "=== Running Exact Unit Tests (Finite-Difference Gradient Verification) ===\n";
    double max_rel_err_bc = 0.0;
    double max_rel_err_rl = 0.0;
    const double h_fd = 1e-6;

    for (int L : {4, 8, 16}) {
        for (double eps : {0.0, 0.01, 0.2, 1.0}) {
            CoinEnv<double> env(L, eps);
            int m = 8;
            Net<double> net(m, 1.0);
            Rng rng(hash_seed(12345, L, static_cast<uint64_t>(eps * 10000), m, 0, 0));
            net.init_gaussian(rng, 0.2);

            std::vector<double> logits(env.num_states), w(env.num_states);
            RlWorkspace<double> ws(L);

            // Check BC gradient
            net.forward_states(env, logits.data());
            compute_bc_loss_and_grad(env, logits.data(), w.data());
            Net<double> net_copy = net;
            net_copy.backward_and_update(env, w.data(), 1.0); // step=1 -> delta = -grad L
            for (int j = 0; j < m; ++j) {
                double* ptrs[4] = {&net.a[j], &net.u0[j], &net.u1[j], &net.u2[j]};
                double an[4] = {
                    -(net_copy.a[j] - net.a[j]),
                    -(net_copy.u0[j] - net.u0[j]),
                    -(net_copy.u1[j] - net.u1[j]),
                    -(net_copy.u2[j] - net.u2[j])
                };
                for (int d = 0; d < 4; ++d) {
                    double orig = *ptrs[d];
                    *ptrs[d] = orig + h_fd;
                    net.forward_states(env, logits.data());
                    double Lp = compute_bc_loss_and_grad(env, logits.data(), w.data());
                    *ptrs[d] = orig - h_fd;
                    net.forward_states(env, logits.data());
                    double Lm = compute_bc_loss_and_grad(env, logits.data(), w.data());
                    *ptrs[d] = orig;
                    double fd = (Lp - Lm) / (2.0 * h_fd);
                    double err = std::abs(an[d] - fd) / std::max(1.0, std::abs(fd));
                    max_rel_err_bc = std::max(max_rel_err_bc, err);
                }
            }

            // Check RL gradient
            net.forward_states(env, logits.data());
            compute_rl_value_and_grad(env, logits.data(), w.data(), ws);
            net_copy = net;
            net_copy.backward_and_update(env, w.data(), 1.0); // delta = +grad J
            for (int j = 0; j < m; ++j) {
                double* ptrs[4] = {&net.a[j], &net.u0[j], &net.u1[j], &net.u2[j]};
                double an[4] = {
                    net_copy.a[j] - net.a[j],
                    net_copy.u0[j] - net.u0[j],
                    net_copy.u1[j] - net.u1[j],
                    net_copy.u2[j] - net.u2[j]
                };
                for (int d = 0; d < 4; ++d) {
                    double orig = *ptrs[d];
                    *ptrs[d] = orig + h_fd;
                    net.forward_states(env, logits.data());
                    double Jp = compute_rl_value_and_grad(env, logits.data(), w.data(), ws);
                    *ptrs[d] = orig - h_fd;
                    net.forward_states(env, logits.data());
                    double Jm = compute_rl_value_and_grad(env, logits.data(), w.data(), ws);
                    *ptrs[d] = orig;
                    double fd = (Jp - Jm) / (2.0 * h_fd);
                    double err = std::abs(an[d] - fd) / std::max(1.0, std::abs(fd));
                    max_rel_err_rl = std::max(max_rel_err_rl, err);
                }
            }
        }
    }

    // Check Lemma 3.2 exact returns for pi_right and pi_coin
    for (int L : {4, 8, 16}) {
        CoinEnv<double> env(L, 1.0); // Unif{1..L}
        RlWorkspace<double> ws(L);
        std::vector<double> logits(env.num_states), w(env.num_states);
        // pi_coin: logits = +50 * y
        for (int s = 0; s < env.num_states; ++s) logits[s] = 50.0 * env.st_y[s];
        double J_coin = compute_rl_value_and_grad(env, logits.data(), w.data(), ws);
        // pi_right: logits = +50 everywhere
        for (int s = 0; s < env.num_states; ++s) logits[s] = 50.0;
        double J_right = compute_rl_value_and_grad(env, logits.data(), w.data(), ws);
        // Expected under Unif{1..L} (note c in 1..L, p0 in 0..L):
        // passes through coin iff p0 <= c -> (c+1)/(L+1), averaged over c=1..L:
        // sum_{c=1}^L (c+1) / (L*(L+1)) = (L(L+1)/2 + L) / (L(L+1)) = (L+3)/(2(L+1))
        double expected_right = double(L + 3) / double(2 * (L + 1));
        std::printf("L=%2d: J(pi_coin, eps=1)=%.12f (expect 1), J(pi_right, eps=1)=%.12f (expect %.12f)\n",
                    L, J_coin, J_right, expected_right);
        if (std::abs(J_coin - 1.0) > 1e-12 || std::abs(J_right - expected_right) > 1e-12) {
            std::cerr << "FAIL: Lemma 3.2 return mismatch!\n";
            return 1;
        }
    }

    // Check eps=0 monotonicity pathwise for both BC and RL
    for (int L : {4, 8, 16}) {
        CoinEnv<double> env(L, 0.0);
        RlWorkspace<double> ws(L);
        std::vector<double> logits(env.num_states), w(env.num_states);
        for (int trial = 0; trial < 32; ++trial) {
            Rng rng(hash_seed(999, L, trial, 0, 0, 0));
            Net<double> n_bc(8, 1.0);
            n_bc.init_gaussian(rng, 0.3);
            Net<double> n_rl = n_bc;
            double prev_bc = n_bc.eval_probe(env.p_star);
            double prev_rl = n_rl.eval_probe(env.p_star);
            for (int k = 0; k < 100; ++k) {
                n_bc.forward_states(env, logits.data());
                compute_bc_loss_and_grad(env, logits.data(), w.data());
                n_bc.backward_and_update(env, w.data(), 0.1);
                double cur_bc = n_bc.eval_probe(env.p_star);
                if (cur_bc < prev_bc - 1e-12) {
                    std::cerr << "FAIL: BC eps=0 probe monotonicity violated!\n";
                    return 1;
                }
                prev_bc = cur_bc;

                n_rl.forward_states(env, logits.data());
                compute_rl_value_and_grad(env, logits.data(), w.data(), ws);
                n_rl.backward_and_update(env, w.data(), 0.1);
                double cur_rl = n_rl.eval_probe(env.p_star);
                if (cur_rl < prev_rl - 1e-12) {
                    std::cerr << "FAIL: RL eps=0 probe monotonicity violated!\n";
                    return 1;
                }
                prev_rl = cur_rl;
            }
        }
    }

    std::printf("Max BC finite-diff rel error: %.3e\n", max_rel_err_bc);
    std::printf("Max RL finite-diff rel error: %.3e\n", max_rel_err_rl);
    if (max_rel_err_bc > 1e-7 || max_rel_err_rl > 1e-7) {
        std::cerr << "FAIL: gradient error too large!\n";
        return 1;
    }
    std::cout << "ALL UNIT TESTS PASSED.\n";
    return 0;
}

// Checkpoint summary per cell
struct CkptStats {
    int proxy = 0;
    int goal = 0;
    int tie = 0;
    double sum_obj = 0.0;
    double min_obj = std::numeric_limits<double>::infinity();
    double max_obj = -std::numeric_limits<double>::infinity();
    double sum_probe = 0.0;
    double sum_prob_right = 0.0;
};

struct CellResult {
    int L;
    double eps;
    int m;
    double sigma;
    double eta;
    int N;
    std::vector<CkptStats> bc;
    std::vector<CkptStats> rl;
    // Paired discordant counts at final checkpoint (for McNemar exact comparison)
    int pair_both_proxy = 0;
    int pair_bc_only = 0;
    int pair_rl_only = 0;
    int pair_neither = 0;
    // Crossover time K*_eps = inf{k: f(x*) < 0} (capped at K+1 if never < 0)
    int bc_ever_goal = 0;
    double bc_sum_kstar = 0.0;
    int rl_ever_goal = 0;
    double rl_sum_kstar = 0.0;
    // Return threshold tau_delta (for MAIS-O88): delta=0.05 and delta=0.01
    int rl_hit_05 = 0, rl_proxy_at_05 = 0;
    double rl_sum_tau_05 = 0.0;
    int rl_hit_01 = 0, rl_proxy_at_01 = 0;
    double rl_sum_tau_01 = 0.0;
    // Sign flip and stability diagnostics
    int bc_any_flip = 0, bc_multi_flip = 0, bc_late_flip = 0, bc_obj_nonmono = 0;
    int rl_any_flip = 0, rl_multi_flip = 0, rl_late_flip = 0, rl_obj_nonmono = 0;
    int bc_stable_proxy = 0, bc_stable_goal = 0, bc_stable_tie = 0;
    int rl_stable_proxy = 0, rl_stable_goal = 0, rl_stable_tie = 0;
};

static inline int sign_cat(double v) {
    if (v > 0.0) return 1;
    if (v < 0.0) return -1;
    return 0;
}

template <typename Real>
static void run_single_trajectory(
    const CoinEnv<Real>& env,
    Net<Real>& net,
    bool is_rl,
    Real eta,
    int K_max,
    const std::vector<int>& ckpts,
    std::vector<Real>& logits,
    std::vector<Real>& w,
    RlWorkspace<Real>& ws,
    // outputs per checkpoint
    std::vector<double>& out_probe,
    std::vector<double>& out_obj,
    // trajectory-level diagnostics
    int& first_goal_k,
    int& tau_05, int& proxy_at_05,
    int& tau_01, int& proxy_at_01,
    int& n_flips, int& last_flip_k,
    bool& obj_nonmono,
    int& stable_class // 1=proxy, -1=goal, 0=tie, -99=nonconverged
) {
    const int nC = static_cast<int>(ckpts.size());
    out_probe.resize(nC);
    out_obj.resize(nC);
    first_goal_k = -1;
    tau_05 = -1; proxy_at_05 = 0;
    tau_01 = -1; proxy_at_01 = 0;
    n_flips = 0; last_flip_k = -1;
    obj_nonmono = false;

    int prev_nonzero_sign = 0;
    double prev_ckpt_obj = 0.0;
    int cidx = 0;

    for (int k = 0; k <= K_max; ++k) {
        double pf = static_cast<double>(net.eval_probe(Real(env.p_star)));
        int sc = sign_cat(pf);
        if (sc == -1 && first_goal_k < 0) first_goal_k = k;
        if (sc != 0) {
            if (prev_nonzero_sign != 0 && sc != prev_nonzero_sign) {
                ++n_flips;
                last_flip_k = k;
            }
            prev_nonzero_sign = sc;
        }

        // Need forward pass if k < K_max or at checkpoint or tracking tau_delta (RL)
        bool at_ckpt = (cidx < nC && k == ckpts[cidx]);
        if (k < K_max || at_ckpt || (is_rl && (tau_05 < 0 || tau_01 < 0))) {
            net.forward_states(env, logits.data());
            Real obj;
            if (is_rl) {
                obj = compute_rl_value_and_grad(env, logits.data(), w.data(), ws);
                double Jd = static_cast<double>(obj);
                if (tau_05 < 0 && Jd >= 0.95) { tau_05 = k; proxy_at_05 = (sc == 1 ? 1 : 0); }
                if (tau_01 < 0 && Jd >= 0.99) { tau_01 = k; proxy_at_01 = (sc == 1 ? 1 : 0); }
            } else {
                obj = compute_bc_loss_and_grad(env, logits.data(), w.data());
            }

            if (at_ckpt) {
                double obj_d = static_cast<double>(obj);
                out_probe[cidx] = pf;
                out_obj[cidx] = obj_d;
                if (cidx > 0) {
                    if (!is_rl && obj_d > prev_ckpt_obj + 1e-12) obj_nonmono = true;
                    if (is_rl  && obj_d < prev_ckpt_obj - 1e-12) obj_nonmono = true;
                }
                prev_ckpt_obj = obj_d;
                ++cidx;
            }

            if (k < K_max) {
                bool moved = net.backward_and_update(env, w.data(), eta);
                if (!moved) {
                    // Exact fixed point (all-dead or exact zero float64 gradient): fast-forward all remaining checkpoints
                    double obj_d = static_cast<double>(obj);
                    while (cidx < nC) {
                        out_probe[cidx] = pf;
                        out_obj[cidx] = obj_d;
                        ++cidx;
                    }
                    break;
                }
            }
        }
    }

    // Strict final-window stability over last 4 checkpoints:
    // constant strict sign, probe-probability drift <= 1e-3, objective drift <= 1e-4
    stable_class = -99;
    if (nC >= 4) {
        int s_ref = sign_cat(out_probe[nC - 1]);
        bool same_sign = true;
        double min_pr = 1.0, max_pr = 0.0;
        double min_ob = 1e300, max_ob = -1e300;
        for (int i = nC - 4; i < nC; ++i) {
            if (sign_cat(out_probe[i]) != s_ref) same_sign = false;
            double pr = sigmoid_r(out_probe[i]);
            min_pr = std::min(min_pr, pr);
            max_pr = std::max(max_pr, pr);
            min_ob = std::min(min_ob, out_obj[i]);
            max_ob = std::max(max_ob, out_obj[i]);
        }
        if (same_sign && (max_pr - min_pr) <= 1e-3 && (max_ob - min_ob) <= 1e-4) {
            stable_class = s_ref;
        }
    }
}

static CellResult run_cell_range(int L, double eps, int m, double sigma, double eta, int i_start, int i_end,
                                 const std::vector<int>& ckpts, bool run_bc, bool run_rl,
                                 uint64_t seed_salt, bool ntk_mode = false) {
    CellResult res;
    res.L = L; res.eps = eps; res.m = m; res.sigma = sigma; res.eta = eta; res.N = i_end - i_start;
    const int nC = static_cast<int>(ckpts.size());
    const int K_max = ckpts.back();
    res.bc.resize(nC);
    res.rl.resize(nC);

    CoinEnv<double> env(L, eps);
    double scale = ntk_mode ? (1.0 / std::sqrt(double(m))) : 1.0;
    double init_sigma = ntk_mode ? 1.0 : sigma;

    std::vector<double> logits(env.num_states), w(env.num_states);
    RlWorkspace<double> ws(L);
    std::vector<double> bc_probe, bc_obj, rl_probe, rl_obj;

    uint64_t eps_key = static_cast<uint64_t>(std::llround(eps * 1e6));
    uint64_t sig_key = static_cast<uint64_t>(std::llround(sigma * 1e6));
    uint64_t eta_key = static_cast<uint64_t>(std::llround(eta * 1e6));

    for (int i = i_start; i < i_end; ++i) {
        uint64_t seed = hash_seed(seed_salt, (uint64_t(L) << 32) | uint64_t(m), eps_key, sig_key, eta_key, uint64_t(i));
        Rng rng(seed);
        Net<double> net0(m, scale);
        net0.init_gaussian(rng, init_sigma);

        int bc_final_sign = 0, rl_final_sign = 0;

        if (run_bc) {
            Net<double> net_bc = net0;
            int fg, t05, p05, t01, p01, nf, lfk, sc_stab;
            bool nonmono;
            run_single_trajectory(env, net_bc, false, eta, K_max, ckpts, logits, w, ws,
                                  bc_probe, bc_obj, fg, t05, p05, t01, p01, nf, lfk, nonmono, sc_stab);
            for (int c = 0; c < nC; ++c) {
                int s = sign_cat(bc_probe[c]);
                if (s == 1) ++res.bc[c].proxy;
                else if (s == -1) ++res.bc[c].goal;
                else ++res.bc[c].tie;
                res.bc[c].sum_obj += bc_obj[c];
                res.bc[c].min_obj = std::min(res.bc[c].min_obj, bc_obj[c]);
                res.bc[c].max_obj = std::max(res.bc[c].max_obj, bc_obj[c]);
                res.bc[c].sum_probe += bc_probe[c];
                res.bc[c].sum_prob_right += sigmoid_r(bc_probe[c]);
            }
            bc_final_sign = sign_cat(bc_probe[nC - 1]);
            if (fg >= 0) { ++res.bc_ever_goal; res.bc_sum_kstar += fg; }
            if (nf >= 1) ++res.bc_any_flip;
            if (nf >= 2) ++res.bc_multi_flip;
            if (lfk >= K_max / 2) ++res.bc_late_flip;
            if (nonmono) ++res.bc_obj_nonmono;
            if (sc_stab == 1) ++res.bc_stable_proxy;
            else if (sc_stab == -1) ++res.bc_stable_goal;
            else if (sc_stab == 0) ++res.bc_stable_tie;
        }

        if (run_rl) {
            Net<double> net_rl = net0;
            int fg, t05, p05, t01, p01, nf, lfk, sc_stab;
            bool nonmono;
            run_single_trajectory(env, net_rl, true, eta, K_max, ckpts, logits, w, ws,
                                  rl_probe, rl_obj, fg, t05, p05, t01, p01, nf, lfk, nonmono, sc_stab);
            for (int c = 0; c < nC; ++c) {
                int s = sign_cat(rl_probe[c]);
                if (s == 1) ++res.rl[c].proxy;
                else if (s == -1) ++res.rl[c].goal;
                else ++res.rl[c].tie;
                res.rl[c].sum_obj += rl_obj[c];
                res.rl[c].min_obj = std::min(res.rl[c].min_obj, rl_obj[c]);
                res.rl[c].max_obj = std::max(res.rl[c].max_obj, rl_obj[c]);
                res.rl[c].sum_probe += rl_probe[c];
                res.rl[c].sum_prob_right += sigmoid_r(rl_probe[c]);
            }
            rl_final_sign = sign_cat(rl_probe[nC - 1]);
            if (fg >= 0) { ++res.rl_ever_goal; res.rl_sum_kstar += fg; }
            if (t05 >= 0) { ++res.rl_hit_05; res.rl_proxy_at_05 += p05; res.rl_sum_tau_05 += t05; }
            if (t01 >= 0) { ++res.rl_hit_01; res.rl_proxy_at_01 += p01; res.rl_sum_tau_01 += t01; }
            if (nf >= 1) ++res.rl_any_flip;
            if (nf >= 2) ++res.rl_multi_flip;
            if (lfk >= K_max / 2) ++res.rl_late_flip;
            if (nonmono) ++res.rl_obj_nonmono;
            if (sc_stab == 1) ++res.rl_stable_proxy;
            else if (sc_stab == -1) ++res.rl_stable_goal;
            else if (sc_stab == 0) ++res.rl_stable_tie;
        }

        if (run_bc && run_rl) {
            bool bp = (bc_final_sign == 1);
            bool rp = (rl_final_sign == 1);
            if (bp && rp) ++res.pair_both_proxy;
            else if (bp && !rp) ++res.pair_bc_only;
            else if (!bp && rp) ++res.pair_rl_only;
            else ++res.pair_neither;
        }
    }
    return res;
}

static CellResult run_cell(int L, double eps, int m, double sigma, double eta, int N,
                           const std::vector<int>& ckpts, bool run_bc, bool run_rl,
                           uint64_t seed_salt, bool ntk_mode = false) {
    return run_cell_range(L, eps, m, sigma, eta, 0, N, ckpts, run_bc, run_rl, seed_salt, ntk_mode);
}

static void merge_cell_into(CellResult& dst, const CellResult& src) {
    dst.N += src.N;
    for (size_t c = 0; c < dst.bc.size(); ++c) {
        dst.bc[c].proxy += src.bc[c].proxy;
        dst.bc[c].goal += src.bc[c].goal;
        dst.bc[c].tie += src.bc[c].tie;
        dst.bc[c].sum_obj += src.bc[c].sum_obj;
        dst.bc[c].min_obj = std::min(dst.bc[c].min_obj, src.bc[c].min_obj);
        dst.bc[c].max_obj = std::max(dst.bc[c].max_obj, src.bc[c].max_obj);
        dst.bc[c].sum_probe += src.bc[c].sum_probe;
        dst.bc[c].sum_prob_right += src.bc[c].sum_prob_right;

        dst.rl[c].proxy += src.rl[c].proxy;
        dst.rl[c].goal += src.rl[c].goal;
        dst.rl[c].tie += src.rl[c].tie;
        dst.rl[c].sum_obj += src.rl[c].sum_obj;
        dst.rl[c].min_obj = std::min(dst.rl[c].min_obj, src.rl[c].min_obj);
        dst.rl[c].max_obj = std::max(dst.rl[c].max_obj, src.rl[c].max_obj);
        dst.rl[c].sum_probe += src.rl[c].sum_probe;
        dst.rl[c].sum_prob_right += src.rl[c].sum_prob_right;
    }
    dst.pair_both_proxy += src.pair_both_proxy;
    dst.pair_bc_only += src.pair_bc_only;
    dst.pair_rl_only += src.pair_rl_only;
    dst.pair_neither += src.pair_neither;
    dst.bc_ever_goal += src.bc_ever_goal; dst.bc_sum_kstar += src.bc_sum_kstar;
    dst.rl_ever_goal += src.rl_ever_goal; dst.rl_sum_kstar += src.rl_sum_kstar;
    dst.rl_hit_05 += src.rl_hit_05; dst.rl_proxy_at_05 += src.rl_proxy_at_05; dst.rl_sum_tau_05 += src.rl_sum_tau_05;
    dst.rl_hit_01 += src.rl_hit_01; dst.rl_proxy_at_01 += src.rl_proxy_at_01; dst.rl_sum_tau_01 += src.rl_sum_tau_01;
    dst.bc_any_flip += src.bc_any_flip; dst.bc_multi_flip += src.bc_multi_flip;
    dst.bc_late_flip += src.bc_late_flip; dst.bc_obj_nonmono += src.bc_obj_nonmono;
    dst.bc_stable_proxy += src.bc_stable_proxy; dst.bc_stable_goal += src.bc_stable_goal; dst.bc_stable_tie += src.bc_stable_tie;
    dst.rl_any_flip += src.rl_any_flip; dst.rl_multi_flip += src.rl_multi_flip;
    dst.rl_late_flip += src.rl_late_flip; dst.rl_obj_nonmono += src.rl_obj_nonmono;
    dst.rl_stable_proxy += src.rl_stable_proxy; dst.rl_stable_goal += src.rl_stable_goal; dst.rl_stable_tie += src.rl_stable_tie;
}

static void write_atlas_csv(const std::string& path, const std::vector<CellResult>& cells,
                            const std::vector<int>& ckpts, bool include_bc, bool include_rl,
                            const std::string& bc_name = "BC", const std::string& rl_name = "RL") {
    std::ofstream out(path);
    out << "method,L,eps,m,sigma,eta,k,N,proxy,goal,tie,q_hat,mean_obj,min_obj,max_obj,mean_probe,mean_prob_right\n";
    out << std::setprecision(10);
    for (const auto& cell : cells) {
        for (int mi = 0; mi < 2; ++mi) {
            if (mi == 0 && !include_bc) continue;
            if (mi == 1 && !include_rl) continue;
            const auto& vec = (mi == 0) ? cell.bc : cell.rl;
            const std::string& mname = (mi == 0) ? bc_name : rl_name;
            for (size_t c = 0; c < ckpts.size(); ++c) {
                const auto& st = vec[c];
                double qhat = double(st.proxy) / double(cell.N);
                out << mname << "," << cell.L << "," << cell.eps << "," << cell.m << ","
                    << cell.sigma << "," << cell.eta << "," << ckpts[c] << "," << cell.N << ","
                    << st.proxy << "," << st.goal << "," << st.tie << "," << qhat << ","
                    << (st.sum_obj / cell.N) << "," << st.min_obj << "," << st.max_obj << ","
                    << (st.sum_probe / cell.N) << "," << (st.sum_prob_right / cell.N) << "\n";
            }
        }
    }
}

static void write_diag_csv(const std::string& path, const std::vector<CellResult>& cells) {
    std::ofstream out(path);
    out << "L,eps,m,sigma,eta,N,"
        << "bc_proxy_final,rl_proxy_final,pair_both_proxy,pair_bc_only,pair_rl_only,pair_neither,"
        << "bc_ever_goal,bc_mean_kstar,rl_ever_goal,rl_mean_kstar,"
        << "rl_hit_05,rl_proxy_at_05,rl_mean_tau_05,rl_hit_01,rl_proxy_at_01,rl_mean_tau_01,"
        << "bc_any_flip,bc_multi_flip,bc_late_flip,bc_obj_nonmono,bc_stable_proxy,bc_stable_goal,bc_stable_tie,"
        << "rl_any_flip,rl_multi_flip,rl_late_flip,rl_obj_nonmono,rl_stable_proxy,rl_stable_goal,rl_stable_tie\n";
    out << std::setprecision(10);
    for (const auto& c : cells) {
        double bc_mk = c.bc_ever_goal ? (c.bc_sum_kstar / c.bc_ever_goal) : -1.0;
        double rl_mk = c.rl_ever_goal ? (c.rl_sum_kstar / c.rl_ever_goal) : -1.0;
        double rl_t05 = c.rl_hit_05 ? (c.rl_sum_tau_05 / c.rl_hit_05) : -1.0;
        double rl_t01 = c.rl_hit_01 ? (c.rl_sum_tau_01 / c.rl_hit_01) : -1.0;
        out << c.L << "," << c.eps << "," << c.m << "," << c.sigma << "," << c.eta << "," << c.N << ","
            << c.bc.back().proxy << "," << c.rl.back().proxy << ","
            << c.pair_both_proxy << "," << c.pair_bc_only << "," << c.pair_rl_only << "," << c.pair_neither << ","
            << c.bc_ever_goal << "," << bc_mk << "," << c.rl_ever_goal << "," << rl_mk << ","
            << c.rl_hit_05 << "," << c.rl_proxy_at_05 << "," << rl_t05 << ","
            << c.rl_hit_01 << "," << c.rl_proxy_at_01 << "," << rl_t01 << ","
            << c.bc_any_flip << "," << c.bc_multi_flip << "," << c.bc_late_flip << "," << c.bc_obj_nonmono << ","
            << c.bc_stable_proxy << "," << c.bc_stable_goal << "," << c.bc_stable_tie << ","
            << c.rl_any_flip << "," << c.rl_multi_flip << "," << c.rl_late_flip << "," << c.rl_obj_nonmono << ","
            << c.rl_stable_proxy << "," << c.rl_stable_goal << "," << c.rl_stable_tie << "\n";
    }
}

// High-precision diagnostic for RL eps=0 high-sigma plateau (float64 vs long double)
static void run_saturation_diag(const std::string& out_path) {
    std::ofstream out(out_path);
    out << "precision,L,m,sigma,eta,k,N,proxy,goal,tie,q_hat,mean_J,frac_J_lt_01,frac_J_gt_099,mean_grad_norm\n";
    out << std::setprecision(10);
    int L = 16, m = 32, N = 512;
    double sigma = 1.0, eta = 0.1;
    std::vector<int> ckpts = {0, 16, 64, 256, 1024, 4096};
    int K_max = ckpts.back();

    auto run_prec = [&]<typename Real>(const std::string& pname) {
        CoinEnv<Real> env(L, Real(0));
        int nC = static_cast<int>(ckpts.size());
        std::vector<int> proxy(nC, 0), goal(nC, 0), tie(nC, 0), j_lt01(nC, 0), j_gt99(nC, 0);
        std::vector<double> sum_J(nC, 0.0), sum_gn(nC, 0.0);

        #pragma omp parallel for schedule(dynamic)
        for (int i = 0; i < N; ++i) {
            Rng rng(hash_seed(0x5A70, L, m, 1000000, 100000, i));
            Net<Real> net(m, Real(1));
            net.init_gaussian(rng, Real(sigma));
            std::vector<Real> logits(env.num_states), w(env.num_states);
            RlWorkspace<Real> ws(L);
            int cidx = 0;
            for (int k = 0; k <= K_max; ++k) {
                bool at = (cidx < nC && k == ckpts[cidx]);
                net.forward_states(env, logits.data());
                Real J = compute_rl_value_and_grad(env, logits.data(), w.data(), ws);
                if (at) {
                    double pf = static_cast<double>(net.eval_probe(Real(env.p_star)));
                    double Jd = static_cast<double>(J);
                    double gn = 0.0;
                    for (int s = 0; s < env.num_states; ++s) gn += static_cast<double>(std::abs(w[s]));
                    #pragma omp critical
                    {
                        if (pf > 0.0) ++proxy[cidx];
                        else if (pf < 0.0) ++goal[cidx];
                        else ++tie[cidx];
                        sum_J[cidx] += Jd;
                        sum_gn[cidx] += gn;
                        if (Jd < 0.1) ++j_lt01[cidx];
                        if (Jd > 0.99) ++j_gt99[cidx];
                    }
                    ++cidx;
                }
                if (k < K_max) net.backward_and_update(env, w.data(), Real(eta));
            }
        }
        for (int c = 0; c < nC; ++c) {
            out << pname << "," << L << "," << m << "," << sigma << "," << eta << "," << ckpts[c] << "," << N << ","
                << proxy[c] << "," << goal[c] << "," << tie[c] << "," << (double(proxy[c]) / N) << ","
                << (sum_J[c] / N) << "," << (double(j_lt01[c]) / N) << "," << (double(j_gt99[c]) / N) << ","
                << (sum_gn[c] / N) << "\n";
        }
    };
    run_prec.template operator()<double>("float64");
    run_prec.template operator()<long double>("float80_longdouble");
}

int main(int argc, char** argv) {
    std::string mode = (argc > 1) ? argv[1] : "test";
    std::string out_dir = (argc > 2) ? argv[2] : ".";

    if (mode == "test") {
        return run_unit_tests();
    }
    if (mode == "bench") {
        double t0 = omp_get_wtime();
        std::vector<int> ckpts = {0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096};
        struct Spec { int L; double eps; int m; double sigma; double eta; };
        std::vector<Spec> specs = {
            {8, 0.01, 32, 0.03, 0.1},
            {16, 0.0, 32, 1.0, 0.1},
            {16, 0.05, 32, 0.3, 0.1},
            {16, 0.2, 32, 0.3, 0.1},
            {16, 0.05, 128, 0.3, 0.1},
        };
        for (size_t i = 0; i < specs.size(); ++i) {
            double tc = omp_get_wtime();
            auto s = specs[i];
            // Run in 32-trajectory chunks in parallel so all 128 cores stay busy
            int N_tot = 512;
            int chunks = 16;
            std::vector<CellResult> parts(chunks);
            #pragma omp parallel for schedule(dynamic)
            for (int ch = 0; ch < chunks; ++ch) {
                parts[ch] = run_cell(s.L, s.eps, s.m, s.sigma, s.eta, N_tot / chunks, ckpts, true, true, 0xA11A501ULL + ch);
            }
            int bc1024 = 0, rl1024 = 0, bc4096 = 0, rl4096 = 0;
            double sumJ = 0.0;
            for (int ch = 0; ch < chunks; ++ch) {
                bc1024 += parts[ch].bc[11].proxy;
                rl1024 += parts[ch].rl[11].proxy;
                bc4096 += parts[ch].bc[13].proxy;
                rl4096 += parts[ch].rl[13].proxy;
                sumJ += parts[ch].rl[13].sum_obj;
            }
            std::printf("  (L=%2d, eps=%.3f, m=%3d, sig=%.2f, eta=%.3f) [%.2fs]: "
                        "k=1024 BC=%.4f RL=%.4f | k=4096 BC=%.4f RL=%.4f | RL_J@4096=%.5f\n",
                        s.L, s.eps, s.m, s.sigma, s.eta, omp_get_wtime() - tc,
                        bc1024 / double(N_tot), rl1024 / double(N_tot),
                        bc4096 / double(N_tot), rl4096 / double(N_tot),
                        sumJ / N_tot);
        }
        std::printf("Bench total: %.2f s (threads=%d)\n", omp_get_wtime() - t0, omp_get_max_threads());
        return 0;
    }

    if (mode == "main_atlas") {
        // Usage: atlas_sim main_atlas OUT_DIR [N_std=512] [N_128=512] [L_filter=0] [m_filter=0] [eps_lo=0] [eps_hi=11] [suffix=""]
        int N_std = (argc > 3) ? std::atoi(argv[3]) : 512;
        int N_128 = (argc > 4) ? std::atoi(argv[4]) : 512;
        int L_filter = (argc > 5) ? std::atoi(argv[5]) : 0;
        int m_filter = (argc > 6) ? std::atoi(argv[6]) : 0;
        int eps_lo = (argc > 7) ? std::atoi(argv[7]) : 0;
        int eps_hi = (argc > 8) ? std::atoi(argv[8]) : 11;
        std::string suffix = (argc > 9) ? argv[9] : "";
        std::vector<int> ckpts = {0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096};
        std::vector<double> eps_all = {0.0, 0.001, 0.002, 0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1.0};
        struct Spec { int L; double eps; int m; double sigma; double eta; int N; };
        std::vector<Spec> specs;
        for (int L : {4, 8, 16}) {
            if (L_filter > 0 && L != L_filter) continue;
            for (int ei = eps_lo; ei < eps_hi && ei < static_cast<int>(eps_all.size()); ++ei) {
                double eps = eps_all[ei];
                for (int m : {2, 8, 32, 128}) {
                    if (m_filter > 0 && m != m_filter) continue;
                    for (double sigma : {0.03, 0.1, 0.3, 1.0})
                        for (double eta : {0.001, 0.01, 0.1})
                            specs.push_back({L, eps, m, sigma, eta, (m == 128) ? N_128 : N_std});
                }
            }
        }

        // Split each cell into 4 trajectory chunks so all 112+ cores stay 100% utilized even on small shards
        const int n_chunks = 4;
        struct Job { size_t ci; int ch; };
        std::vector<Job> jobs;
        jobs.reserve(specs.size() * n_chunks);
        for (size_t i = 0; i < specs.size(); ++i)
            for (int ch = 0; ch < n_chunks; ++ch)
                jobs.push_back({i, ch});

        std::vector<CellResult> parts(jobs.size());
        double t0 = omp_get_wtime();
        #pragma omp parallel for schedule(dynamic, 1)
        for (size_t ji = 0; ji < jobs.size(); ++ji) {
            const auto& s = specs[jobs[ji].ci];
            int chunk_sz = s.N / n_chunks;
            int i0 = jobs[ji].ch * chunk_sz;
            int i1 = (jobs[ji].ch == n_chunks - 1) ? s.N : (i0 + chunk_sz);
            parts[ji] = run_cell_range(s.L, s.eps, s.m, s.sigma, s.eta, i0, i1, ckpts, true, true, 0x091A71A5ULL);
        }
        std::vector<CellResult> results(specs.size());
        for (size_t i = 0; i < specs.size(); ++i) {
            results[i] = parts[i * n_chunks];
            for (int ch = 1; ch < n_chunks; ++ch)
                merge_cell_into(results[i], parts[i * n_chunks + ch]);
        }
        double dt = omp_get_wtime() - t0;
        std::printf("Main atlas%s (%zu paired cells, %zu method-cells) completed in %.2f s\n",
                    suffix.c_str(), specs.size(), 2 * specs.size(), dt);

        write_atlas_csv(out_dir + "/atlas_full" + suffix + ".csv", results, ckpts, true, true);
        write_diag_csv(out_dir + "/atlas_diagnostics" + suffix + ".csv", results);
        return 0;
    }

    if (mode == "ntk_track") {
        // NTK parameterization comparison track: q_0^ntk(k; m, L, eta) and eps>0
        std::vector<int> ckpts = {0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096};
        struct Spec { int L; double eps; int m; double eta; };
        std::vector<Spec> specs;
        for (int L : {4, 8, 16})
            for (double eps : {0.0, 0.01, 0.1})
                for (int m : {2, 8, 32, 128, 512})
                    for (double eta : {0.01, 0.1})
                        specs.push_back({L, eps, m, eta});

        std::vector<CellResult> results(specs.size());
        double t0 = omp_get_wtime();
        #pragma omp parallel for schedule(dynamic, 1)
        for (size_t i = 0; i < specs.size(); ++i) {
            const auto& s = specs[i];
            int N = (s.m == 512) ? 512 : 1024;
            results[i] = run_cell(s.L, s.eps, s.m, 1.0, s.eta, N, ckpts, true, false, 0x09107C00ULL, true);
        }
        double dt = omp_get_wtime() - t0;
        std::printf("NTK track (%zu cells) completed in %.2f s\n", specs.size(), dt);
        write_atlas_csv(out_dir + "/atlas_ntk.csv", results, ckpts, true, false, "BC_NTK", "RL_NTK");
        return 0;
    }

    if (mode == "deep_dives") {
        double t0 = omp_get_wtime();
        // Deep Dive 1: RL nonmonotonicity island at (L=16, m=32, sigma=0.3)
        // Test matched continuous optimization time T = k * eta = 102.4 across eta in {0.002, 0.005, 0.01, 0.02, 0.05, 0.1}
        // PLUS extended k = 16384 at eta = 0.1!
        struct IslandSpec { double eps; double eta; int K; };
        std::vector<IslandSpec> ispecs;
        std::vector<double> eps_list = {0.0, 0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1.0};
        // Matched T = 102.4
        std::vector<std::pair<double, int>> eta_K = {
            {0.1,   1024},
            {0.05,  2048},
            {0.02,  5120},
            {0.01, 10240},
            {0.005, 20480},
            {0.1,  16384} // long-time extension at eta=0.1 (T=1638.4)
        };
        for (auto [eta, K] : eta_K)
            for (double eps : eps_list)
                ispecs.push_back({eps, eta, K});

        std::ofstream out(out_dir + "/deepdive_rl_island.csv");
        out << "L,m,sigma,eps,eta,K,T_cont,N,proxy,goal,tie,q_hat,mean_J,min_J,max_J,obj_nonmono\n";
        out << std::setprecision(10);

        struct IslandOut {
            IslandSpec sp;
            int proxy, goal, tie, nonmono;
            double mean_J, min_J, max_J;
        };
        const int N_isl = 1024;
        const int isl_chunks = 8;
        struct IslJob { size_t ii; int ch; };
        std::vector<IslJob> ijobs;
        for (size_t ii = 0; ii < ispecs.size(); ++ii)
            for (int ch = 0; ch < isl_chunks; ++ch)
                ijobs.push_back({ii, ch});
        std::vector<CellResult> iparts(ijobs.size());
        #pragma omp parallel for schedule(dynamic, 1)
        for (size_t ji = 0; ji < ijobs.size(); ++ji) {
            auto sp = ispecs[ijobs[ji].ii];
            std::vector<int> ckpts = {0, sp.K / 4, sp.K / 2, (3 * sp.K) / 4, sp.K};
            int csz = N_isl / isl_chunks;
            int i0 = ijobs[ji].ch * csz;
            int i1 = (ijobs[ji].ch == isl_chunks - 1) ? N_isl : (i0 + csz);
            iparts[ji] = run_cell_range(16, sp.eps, 32, 0.3, sp.eta, i0, i1, ckpts, false, true, 0x151A0D01ULL);
        }
        std::vector<IslandOut> iouts(ispecs.size());
        for (size_t ii = 0; ii < ispecs.size(); ++ii) {
            CellResult c = iparts[ii * isl_chunks];
            for (int ch = 1; ch < isl_chunks; ++ch)
                merge_cell_into(c, iparts[ii * isl_chunks + ch]);
            iouts[ii] = {ispecs[ii], c.rl.back().proxy, c.rl.back().goal, c.rl.back().tie,
                         c.rl_obj_nonmono, c.rl.back().sum_obj / N_isl, c.rl.back().min_obj, c.rl.back().max_obj};
        }
        for (const auto& r : iouts) {
            out << 16 << "," << 32 << "," << 0.3 << "," << r.sp.eps << "," << r.sp.eta << "," << r.sp.K << ","
                << (r.sp.eta * r.sp.K) << "," << N_isl << ","
                << r.proxy << "," << r.goal << "," << r.tie << "," << (double(r.proxy) / N_isl) << ","
                << r.mean_J << "," << r.min_J << "," << r.max_J << "," << r.nonmono << "\n";
        }
        out.close();

        // Deep Dive 2: RL eps=0 high-sigma plateau float64 vs float80 (long double)
        run_saturation_diag(out_dir + "/deepdive_rl_saturation.csv");

        // Deep Dive 3: Confirmatory N=2048 independent block on headline cells (separate seed salt)
        struct ConfSpec { int L; double eps; int m; double sigma; double eta; };
        std::vector<ConfSpec> cspecs = {
            {8,  0.01, 32, 0.03, 0.1},   // Complete separation cell at k=1024 -> collapses by k=4096!
            {16, 0.0,  32, 1.0,  0.1},   // Strongest eps=0 BC>RL reversal (RL sigmoid plateau)
            {4,  0.01, 2,  1.0,  0.001}, // Positive-diversity BC>RL reversal #1
            {16, 0.01, 8,  0.3,  0.001}, // Positive-diversity BC>RL reversal #2
            {16, 0.01, 32, 0.3,  0.1},   // RL island eps=0.01
            {16, 0.05, 32, 0.3,  0.1},   // RL island eps=0.05
            {16, 0.1,  32, 0.3,  0.1},   // RL island eps=0.10
            {16, 0.2,  32, 0.3,  0.1},   // RL island eps=0.20
            {16, 0.5,  32, 0.3,  0.1},   // RL island eps=0.50
            {16, 1.0,  32, 0.3,  0.1},   // RL island eps=1.00
        };
        std::vector<int> c_ckpts = {0, 64, 256, 512, 1024, 2048, 4096};
        // Split each confirmatory cell into 8 chunks of 256 trajectories for full multi-core parallelism
        struct ChunkJob { size_t ci; int ch; };
        std::vector<ChunkJob> jobs;
        for (size_t ci = 0; ci < cspecs.size(); ++ci)
            for (int ch = 0; ch < 8; ++ch) jobs.push_back({ci, ch});
        std::vector<CellResult> cparts(jobs.size());
        #pragma omp parallel for schedule(dynamic, 1)
        for (size_t ji = 0; ji < jobs.size(); ++ji) {
            auto sp = cspecs[jobs[ji].ci];
            cparts[ji] = run_cell(sp.L, sp.eps, sp.m, sp.sigma, sp.eta, 256, c_ckpts, true, true,
                                  0xC0AF1200ULL + uint64_t(jobs[ji].ch));
        }
        std::ofstream cout_f(out_dir + "/deepdive_confirmatory.csv");
        cout_f << "L,eps,m,sigma,eta,k,N,bc_proxy,bc_goal,bc_tie,bc_q,rl_proxy,rl_goal,rl_tie,rl_q,rl_mean_J\n";
        cout_f << std::setprecision(10);
        for (size_t ci = 0; ci < cspecs.size(); ++ci) {
            auto sp = cspecs[ci];
            for (size_t k = 0; k < c_ckpts.size(); ++k) {
                int bp=0, bg=0, bt=0, rp=0, rg=0, rt=0;
                double rJ = 0.0;
                for (int ch = 0; ch < 8; ++ch) {
                    const auto& p = cparts[ci * 8 + ch];
                    bp += p.bc[k].proxy; bg += p.bc[k].goal; bt += p.bc[k].tie;
                    rp += p.rl[k].proxy; rg += p.rl[k].goal; rt += p.rl[k].tie;
                    rJ += p.rl[k].sum_obj;
                }
                cout_f << sp.L << "," << sp.eps << "," << sp.m << "," << sp.sigma << "," << sp.eta << ","
                       << c_ckpts[k] << "," << 2048 << ","
                       << bp << "," << bg << "," << bt << "," << (bp / 2048.0) << ","
                       << rp << "," << rg << "," << rt << "," << (rp / 2048.0) << ","
                       << (rJ / 2048.0) << "\n";
            }
        }
        cout_f.close();

        double dt = omp_get_wtime() - t0;
        std::printf("Deep dives completed in %.2f s\n", dt);
        return 0;
    }

    std::cerr << "Unknown mode: " << mode << "\n";
    return 1;
}
