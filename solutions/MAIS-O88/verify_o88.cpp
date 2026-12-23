// MAIS-O88: Exact-DP reinforcement learning verification suite for the coin line.
// Build & run:
//   g++ -std=c++20 -O3 -march=native -fopenmp verify_o88.cpp -o verify_o88
//   ./verify_o88 .
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

struct Unit {
    double a, b, p, c;
    inline double z(int pos, int coin) const { return b + p * pos + c * coin; }
};
using Net = std::vector<Unit>;

inline double net_out(const Net& net, int pos, int coin) {
    double f = 0.0;
    for (const auto& u : net) {
        double v = u.z(pos, coin);
        if (v > 0.0) f += u.a * v;
    }
    return f;
}

template <int L>
struct Eval {
    static constexpr int H = 2 * L;
    static constexpr int h_probe = (L + 1) / 2;
    double fail = 0.0;
    double grad[L + 1][L + 1] = {}; // grad[c][p] = dJ_eps / dz_{p,c}
};

// Positive-recurrence exact DP on one side of coin c (s = +1: p < c; s = -1: p > c).
// Avoids catastrophic cancellation when returns are close to 1.
template <int L>
void eval_side(const Net& net, int c, int s, double w, Eval<L>& E) {
    constexpr int H = 2 * L;
    const int n = (s == 1) ? c : (L - c);
    if (n == 0) return;
    using Row = std::array<double, L + 2>;
    Row q{}, p{}, mass{};
    for (int i = 1; i <= n; ++i) {
        double z = s * net_out(net, c - s * i, c);
        double b = std::exp(-std::abs(z));
        p[i] = (z >= 0.0 ? 1.0 : b) / (1.0 + b);
        q[i] = (z >= 0.0 ? b : 1.0) / (1.0 + b);
        mass[i] = w;
    }
    Row D[H + 1]{};
    Row first{};
    first[0] = 1.0;
    D[0][1] = 1.0;
    for (int t = 1; t <= H; ++t) {
        Row next{};
        for (int i = 1; i <= n; ++i)
            next[i] = p[i] * first[i - 1] + q[i] * first[std::min(i + 1, n)];
        for (int i = 1; i <= n; ++i)
            D[t][i] = next[i - 1] + q[i] * (D[t - 1][i] + D[t - 1][i + 1]);
        first = next;
    }
    for (int i = 1; i <= n; ++i) E.fail += w * (n + 1 - i) * D[H][i];
    for (int t = H - 1; t >= 0; --t) {
        Row next{};
        for (int i = 1; i <= n; ++i) {
            E.grad[c][c - s * i] += s * mass[i] * p[i] * q[i] * (D[t][i] + D[t][i + 1]);
            next[i - 1] += mass[i] * p[i];
            next[std::min(i + 1, n)] += mass[i] * q[i];
        }
        mass = next;
    }
}

template <int L>
Eval<L> evaluate_rl(const Net& net, double eps) {
    Eval<L> E;
    const int c_start = (eps == 0.0) ? L : 1;
    for (int c = c_start; c <= L; ++c) {
        double w = ((c == L) ? (1.0 - eps) : 0.0) + eps / L;
        eval_side<L>(net, c, +1, w / (L + 1), E);
        eval_side<L>(net, c, -1, w / (L + 1), E);
    }
    return E;
}

template <int L>
bool pg_step(Net& net, const Eval<L>& E, double eta, double eps) {
    bool live = false;
    const int c_start = (eps == 0.0) ? L : 1;
    for (auto& u : net) {
        Unit v = u;
        for (int c = c_start; c <= L; ++c) {
            for (int pos = 0; pos <= L; ++pos) {
                if (pos == c) continue;
                double pre = u.z(pos, c);
                if (pre <= 0.0) continue;
                live = true;
                double g = eta * E.grad[c][pos];
                v.a += g * pre;
                v.b += g * u.a;
                v.p += g * u.a * pos;
                v.c += g * u.a * c;
            }
        }
        u = v;
    }
    return live;
}

// 1. Exhaustive action-tree verification at L = 4 + finite-difference verification at L = 8.
void run_self_tests() {
    // Exhaustive tree check at L = 4 (2^8 = 256 action paths per start)
    constexpr int L = 4, H = 8;
    double max_val_err = 0.0, max_grad_err = 0.0;
    std::vector<Net> nets = {
        Net{},
        Net{{1.2, 1.0, -0.2, 0.3}, {-1.5, -0.4, 0.7, -0.1}},
        Net{{0.8, -0.5, 0.4, 0.2}, {1.1, 0.2, -0.9, 0.5}, {-0.7, 0.3, 0.1, -0.4}}
    };
    for (const auto& net : nets) {
        for (double eps : {0.0, 0.02, 0.25, 1.0}) {
            auto A = evaluate_rl<L>(net, eps);
            Eval<L> B;
            for (int c = 1; c <= L; ++c) {
                double w_c = ((c == L) ? (1.0 - eps) : 0.0) + eps / L;
                if (w_c == 0.0) continue;
                for (int start = 0; start <= L; ++start) {
                    auto visit = [&](auto&& walk, int pos, int t, double w,
                                     std::array<double, L + 1> score) -> void {
                        if (pos == c) return;
                        if (t == H) {
                            B.fail += w;
                            for (int j = 0; j <= L; ++j) B.grad[c][j] -= score[j] * w;
                            return;
                        }
                        double z = net_out(net, pos, c);
                        double r = 1.0 / (1.0 + std::exp(-z));
                        for (int d : {-1, 1}) {
                            auto next = score;
                            next[pos] += (d > 0 ? 1.0 : 0.0) - r;
                            int npos = std::clamp(pos + d, 0, L);
                            walk(walk, npos, t + 1, w * (d > 0 ? r : (1.0 - r)), next);
                        }
                    };
                    visit(visit, start, 0, w_c / (L + 1), {});
                }
            }
            max_val_err = std::max(max_val_err, std::abs(A.fail - B.fail));
            for (int c = 1; c <= L; ++c)
                for (int pos = 0; pos <= L; ++pos)
                    max_grad_err = std::max(max_grad_err, std::abs(A.grad[c][pos] - B.grad[c][pos]));
        }
    }
    assert(max_val_err < 1e-13);
    assert(max_grad_err < 1e-13);

    // Finite-difference check at L = 8
    constexpr int L8 = 8;
    Net net8 = {{0.7, 0.3, -0.15, 0.25}, {-0.9, -0.2, 0.35, -0.05}, {0.4, 0.1, 0.05, 0.1}};
    double eps8 = 0.15;
    auto E8 = evaluate_rl<L8>(net8, eps8);
    double max_fd_err = 0.0;
    const double h_fd = 1e-6;
    for (int j = 0; j < (int)net8.size(); ++j) {
        // Compute analytic dJ/da_j from E8.grad
        double ana_a = 0.0;
        for (int c = 1; c <= L8; ++c)
            for (int pos = 0; pos <= L8; ++pos)
                if (pos != c && net8[j].z(pos, c) > 0.0)
                    ana_a += E8.grad[c][pos] * net8[j].z(pos, c);
        Net np = net8, nm = net8;
        np[j].a += h_fd; nm[j].a -= h_fd;
        double fd_a = -(evaluate_rl<L8>(np, eps8).fail - evaluate_rl<L8>(nm, eps8).fail) / (2.0 * h_fd);
        max_fd_err = std::max(max_fd_err, std::abs(ana_a - fd_a));
    }
    assert(max_fd_err < 1e-9);
    std::printf("[SELF-TEST PASS] L=4 tree max_val_err=%.3e max_grad_err=%.3e | L=8 FD max_err=%.3e\n",
                max_val_err, max_grad_err, max_fd_err);
}

// 2. Exact structural constants (F_0(L), D(L,eps)/eps, eps*(delta,L), width-1 witness).
double fair_side_sum(int L, int n) {
    if (n == 0) return 0.0;
    int H = 2 * L;
    std::vector<double> v(n + 1, 1.0);
    v[0] = 0.0;
    for (int t = 0; t < H; ++t) {
        std::vector<double> nv(n + 1, 0.0);
        for (int i = 1; i <= n; ++i)
            nv[i] = 0.5 * (v[i - 1] + v[std::min(i + 1, n)]);
        v = std::move(nv);
    }
    double s = 0.0;
    for (int i = 1; i <= n; ++i) s += v[i];
    return s;
}

void print_structural_constants(const std::string& out_dir) {
    std::ofstream f(out_dir + "/o88_constants.tsv");
    f << "L\tF0_fair_eps0\tF_fair_eps1\tD_over_eps\tar_slope\teps_star_005\teps_star_02\teps_star_05\teps_star_1\tD1_wit_gap_eps01\n";
    std::printf("\n=== Structural Constants ===\n");
    std::printf("%-4s %-12s %-12s %-12s %-10s %-10s %-10s %-10s\n",
                "L", "F0(L)", "F_fair(1)", "D/eps", "AR_slope", "eps*(.005)", "eps*(.05)", "eps*(.1)");
    for (int L : {4, 5, 6, 8, 12, 16}) {
        double A_L = fair_side_sum(L, L);
        double F0 = A_L / (L + 1);
        double sum_all = 0.0, sum_above = 0.0;
        for (int c = 1; c <= L; ++c) {
            sum_all += fair_side_sum(L, c) + fair_side_sum(L, L - c);
            if (c < L) sum_above += fair_side_sum(L, L - c);
        }
        double F_fair_1 = sum_all / (L * (L + 1.0));
        double D_over_eps = sum_above / (L * (L + 1.0));
        double ar_slope = (L - 1.0) / (2.0 * (L + 1.0));
        double e005 = 0.005 / ar_slope;
        double e02  = 0.02  / ar_slope;
        double e05  = 0.05  / ar_slope;
        double e1   = 0.1   / ar_slope;
        // Width-1 witness u = (1 + d/2, -d, -1), d = 1/(4L), a = 1 at eps = 0.1
        double gap = 0.0;
        if (L == 4) {
            double d = 1.0 / (4.0 * L);
            Net w1{{1.0, 1.0 + 0.5 * d, -d, -1.0}};
            assert(net_out(w1, (L + 1) / 2, 0) > 0.0);
            gap = evaluate_rl<4>(Net{}, 0.1).fail - evaluate_rl<4>(w1, 0.1).fail;
            assert(gap > 0.0);
        } else if (L == 8) {
            double d = 1.0 / (4.0 * L);
            Net w1{{1.0, 1.0 + 0.5 * d, -d, -1.0}};
            assert(net_out(w1, (L + 1) / 2, 0) > 0.0);
            gap = evaluate_rl<8>(Net{}, 0.1).fail - evaluate_rl<8>(w1, 0.1).fail;
            assert(gap > 0.0);
        }
        std::printf("%-4d %-12.8f %-12.8f %-12.8f %-10.6f %-10.6f %-10.6f %-10.6f\n",
                    L, F0, F_fair_1, D_over_eps, ar_slope, e005, e05, e1);
        f << L << "\t" << std::setprecision(12) << F0 << "\t" << F_fair_1 << "\t"
          << D_over_eps << "\t" << ar_slope << "\t" << e005 << "\t" << e02 << "\t"
          << e05 << "\t" << e1 << "\t" << gap << "\n";
    }
}

// 3. Inverse-diversity onset witness verification for BOTH L=4 and L=8 (using fixed z_* = b_*/(4L)).
template <int L>
void verify_onset_witness(std::ofstream& out, double delta) {
    auto fair = evaluate_rl<L>(Net{}, 0.0);
    double Gamma = fair.grad[L][0];
    double A = 1.0;
    double b_star = (0.5 * Gamma) / (12.0 * L); // ensures 3*L*b_* < eta*A*Gamma/4 with eta=1
    double b = 0.75 * b_star;
    double u_p = -2.5 * b;
    double z = 0.5 * (b_star / (4.0 * L)); // strictly inside (0, b_*/(4L))
    double u_c = -(b + z) / L;
    Net init{{A, b, u_p, u_c}};
    // Verify initial gates
    for (int p = 0; p < L; ++p) assert(init[0].z(p, L) < 0.0);
    for (int c = 1; c < L; ++c) {
        assert(init[0].z(0, c) > 0.0);
        for (int p = 1; p <= L; ++p) if (p != c) assert(init[0].z(p, c) < 0.0);
    }
    std::printf("\n=== Onset Witness L=%d (Gamma=%.8f, b*=%.6g, z=%.6g) ===\n", L, Gamma, b_star, z);
    for (int j = 0; j <= 9; ++j) {
        double eps = std::ldexp(1e-5, -j);
        Net net = init;
        int gate = -1;
        int hit = -1;
        double probe_at_hit = 0.0;
        for (int k = 0; k <= 5000000; ++k) {
            if (gate < 0 && net[0].z(0, L) > 0.0) gate = k;
            auto E = evaluate_rl<L>(net, eps);
            if (E.fail <= delta) {
                hit = k;
                probe_at_hit = net_out(net, (L + 1) / 2, 0);
                break;
            }
            bool live = pg_step<L>(net, E, 1.0, eps);
            assert(live);
        }
        assert(gate > 0 && hit > gate && probe_at_hit > 0.0);
        if (j == 0 || j == 4 || j == 9)
            std::printf("  eps=%.6e gate=%d hit=%d eps*hit=%.8f probe=%.6f\n",
                        eps, gate, hit, eps * hit, probe_at_hit);
        out << L << "\t" << std::setprecision(12) << eps << "\t" << gate << "\t"
            << hit << "\t" << eps * gate << "\t" << eps * hit << "\t" << probe_at_hit << "\n";
    }
}

// 4. Wide-limit (m -> inf) exact Gaussian step-function curves (P_{U,inf}, P_{V,inf}).
// Exact arc-cosine kernel K(x, y) = ||x|| ||y|| / (2pi) * (sin th + (pi - th) cos th).
template <int L>
void compute_wide_limit(std::ofstream& out, int n_draws) {
    struct State { int p, c; };
    std::vector<State> states;
    int idx_map[L + 1][L + 1];
    std::memset(idx_map, -1, sizeof(idx_map));
    for (int c = 1; c <= L; ++c) {
        for (int p = 0; p <= L; ++p) {
            if (p == c) continue;
            idx_map[c][p] = (int)states.size();
            states.push_back({p, c});
        }
    }
    const int n_train = (int)states.size();
    const int probe_idx = n_train;
    states.push_back({(L + 1) / 2, 0});
    const int D = (int)states.size();

    // Build exact arc-cosine covariance in long double
    std::vector<long double> K(D * D, 0.0L);
    const long double pi = std::acos(-1.0L);
    for (int i = 0; i < D; ++i) {
        long double x0 = 1.0L, x1 = states[i].p, x2 = states[i].c;
        long double nx = std::sqrt(x0 * x0 + x1 * x1 + x2 * x2);
        for (int j = 0; j <= i; ++j) {
            long double y0 = 1.0L, y1 = states[j].p, y2 = states[j].c;
            long double ny = std::sqrt(y0 * y0 + y1 * y1 + y2 * y2);
            long double dot = x0 * y0 + x1 * y1 + x2 * y2;
            long double cos_t = std::clamp(dot / (nx * ny), -1.0L, 1.0L);
            long double th = std::acos(cos_t);
            long double val = (nx * ny / (2.0L * pi)) * (std::sin(th) + (pi - th) * cos_t);
            K[i * D + j] = K[j * D + i] = val;
        }
    }

    // Exact Cholesky in long double (zero diagonal perturbation)
    std::vector<long double> Chol(D * D, 0.0L);
    for (int i = 0; i < D; ++i) {
        for (int j = 0; j <= i; ++j) {
            long double s = K[i * D + j];
            for (int k = 0; k < j; ++k) s -= Chol[i * D + k] * Chol[j * D + k];
            if (i == j) {
                assert(s > 0.0L);
                Chol[i * D + j] = std::sqrt(s);
            } else {
                Chol[i * D + j] = s / Chol[j * D + j];
            }
        }
    }
    std::vector<double> C_f64(D * D);
    for (int i = 0; i < D * D; ++i) C_f64[i] = (double)Chol[i];

    // Pre-store counts of (a, b, probe_pos) across n_draws:
    // a in [0..L], b in [0..L*L], probe_pos in {0, 1}.
    // Wait: for a deterministic policy on coin c, from start p < c it reaches c iff
    // ALL states q in [p, c-1] move right! From start p > c it reaches c iff
    // ALL states q in [c+1, p] move left! (Because horizon H = 2L >= L and any wrong move
    // at q blocks crossing q forever under a deterministic policy!)
    const int A_MAX = L + 1;
    const int B_MAX = L * L + 1;
    std::vector<uint64_t> hist_all(A_MAX * B_MAX, 0);
    std::vector<uint64_t> hist_pos(A_MAX * B_MAX, 0);

    constexpr int DRAW_BLOCK = 4096;
    const int n_blocks = (n_draws + DRAW_BLOCK - 1) / DRAW_BLOCK;

    #pragma omp parallel
    {
        std::vector<uint64_t> local_all(A_MAX * B_MAX, 0);
        std::vector<uint64_t> local_pos(A_MAX * B_MAX, 0);
        std::vector<double> g(D), z(D);

        #pragma omp for schedule(static)
        for (int blk = 0; blk < n_blocks; ++blk) {
            std::mt19937_64 rng(20261222ULL + 10007ULL * L + 9973ULL * static_cast<uint64_t>(blk));
            std::normal_distribution<double> norm(0.0, 1.0);
            int draw_begin = blk * DRAW_BLOCK;
            int draw_end = std::min(n_draws, draw_begin + DRAW_BLOCK);
            for (int draw = draw_begin; draw < draw_end; ++draw) {
                for (int i = 0; i < D; ++i) g[i] = norm(rng);
                for (int i = 0; i < D; ++i) {
                    double sum = 0.0;
                    const double* row = &C_f64[i * D];
                    for (int k = 0; k <= i; ++k) sum += row[k] * g[k];
                    z[i] = sum;
                }
                int a = 0, b = 0;
                for (int c = 1; c <= L; ++c) {
                    int fail_c = 0;
                    // Left side p = c-1 down to 0: once a state has z <= 0, all p <= that state fail.
                    bool blocked = false;
                    for (int p = c - 1; p >= 0; --p) {
                        if (z[idx_map[c][p]] <= 0.0) blocked = true;
                        if (blocked) ++fail_c;
                    }
                    // Right side p = c+1 up to L: once a state has z > 0, all p >= that state fail.
                    blocked = false;
                    for (int p = c + 1; p <= L; ++p) {
                        if (z[idx_map[c][p]] > 0.0) blocked = true;
                        if (blocked) ++fail_c;
                    }
                    if (c == L) a = fail_c;
                    b += fail_c;
                }
                int idx = a * B_MAX + b;
                local_all[idx]++;
                if (z[probe_idx] > 0.0) local_pos[idx]++;
            }
        }
        #pragma omp critical
        {
            for (size_t i = 0; i < hist_all.size(); ++i) {
                hist_all[i] += local_all[i];
                hist_pos[i] += local_pos[i];
            }
        }
    }

    double ar_slope = (L - 1.0) / (2.0 * (L + 1.0));
    std::printf("\n=== Wide Limit (m -> inf) L=%d, N=%d draws ===\n", L, n_draws);
    // Print zero-failure exact limit (delta -> 0+)
    double p_u_zero = (double)hist_all[0] / n_draws;
    double p_v_zero = (double)hist_pos[0] / n_draws;
    uint64_t a0_all = 0, a0_pos = 0;
    for (int b = 0; b < B_MAX; ++b) { a0_all += hist_all[b]; a0_pos += hist_pos[b]; }
    std::printf("  Strict delta->0+: eps=0: (PU=%.6f, PV=%.6f, share=%.4f) | eps>0: (PU=%.6f, PV=%.6f, share=%.4f)\n",
                (double)a0_all / n_draws, (double)a0_pos / n_draws, (double)a0_pos / a0_all,
                p_u_zero, p_v_zero, p_v_zero / p_u_zero);

    for (double delta : {0.005, 0.02, 0.05, 0.1}) {
        double eps_star = delta / ar_slope;
        std::vector<double> ratios = {0.0, 0.25, 0.5, 0.9, 0.99, 1.01, 1.2, 1.5, 2.0, 4.0};
        for (double r : ratios) {
            double eps = r * eps_star;
            if (eps > 1.0) continue;
            uint64_t u_cnt = 0, v_cnt = 0;
            for (int a = 0; a < A_MAX; ++a) {
                for (int b = 0; b < B_MAX; ++b) {
                    uint64_t cnt = hist_all[a * B_MAX + b];
                    if (!cnt) continue;
                    double f_inf = ((1.0 - eps) * a + eps * (double)b / L) / (L + 1.0);
                    if (f_inf < delta - 1e-12) {
                        u_cnt += cnt;
                        v_cnt += hist_pos[a * B_MAX + b];
                    }
                }
            }
            double pu = (double)u_cnt / n_draws;
            double pv = (double)v_cnt / n_draws;
            double share = (u_cnt > 0) ? (double)v_cnt / u_cnt : 0.0;
            out << L << "\t" << delta << "\t" << std::setprecision(8) << eps_star << "\t"
                << r << "\t" << eps << "\t" << pu << "\t" << pv << "\t" << share << "\n";
            if (delta == 0.05 && (r == 0.0 || r == 0.99 || r == 1.01 || r == 1.5 || r == 4.0)) {
                std::printf("  delta=%.3f eps/eps*=%.2f (eps=%.5f): PU=%.5f PV=%.5f PV/PU=%.4f\n",
                            delta, r, eps, pu, pv, share);
            }
        }
    }
}

// 5. Paired finite-width exact-DP RL simulations.
struct RunResult {
    int hit_k;       // <= K if hit, else K+1
    bool pos_at_hit; // probe > 0 at hit
    bool dead;       // all-dead before hitting
    int dead_k;
};

template <int L>
RunResult run_trajectory(Net net, double eps, double delta, double eta, int K_max) {
    for (int k = 0; k <= K_max; ++k) {
        auto E = evaluate_rl<L>(net, eps);
        if (E.fail <= delta) return {k, net_out(net, (L + 1) / 2, 0) > 0.0, false, -1};
        if (k == K_max) break;
        if (!pg_step<L>(net, E, eta, eps)) return {K_max + 1, false, true, k};
    }
    return {K_max + 1, false, false, -1};
}

void run_finite_width_panels(const std::string& out_dir) {
    constexpr int L = 4;
    // Panel A: L=4, delta=0.005, sigma=eta=1, m in {1, 2, 3, 8}, N=2048, K=8192
    {
        std::ofstream f(out_dir + "/o88_panel_widths.tsv");
        f << "L\tm\tdelta\teps\tK\ttrials\thit\tpos\tpos_gain_vs_0\tpos_loss_vs_0\tdead\tinit_hit\tinit_pos\n";
        const int N = 2048;
        const double delta = 0.005;
        const std::array<int, 4> budgets = {128, 512, 2048, 8192};
        const std::vector<double> eps_grid = {0.0, 0.00025, 0.0005, 0.001, 0.005, 0.01, 0.02, 0.05, 0.1, 0.5, 1.0};

        std::printf("\n=== Panel A: Paired Finite-Width RL (L=4, delta=0.005, sigma=eta=1, N=2048, K=8192) ===\n");
        for (int m : {1, 2, 3, 8}) {
            std::mt19937_64 rng(881625ULL + m);
            std::normal_distribution<double> norm(0.0, 1.0);
            std::vector<Net> init(N, Net(m));
            for (auto& net : init)
                for (auto& u : net)
                    u = {norm(rng), norm(rng), norm(rng), norm(rng)};
            std::vector<RunResult> base(N), cur(N);
            std::printf("  Width m=%d:\n", m);
            for (double eps : eps_grid) {
                #pragma omp parallel for schedule(dynamic, 8)
                for (int i = 0; i < N; ++i)
                    cur[i] = run_trajectory<L>(init[i], eps, delta, 1.0, budgets.back());
                if (eps == 0.0) base = cur;
                for (int K : budgets) {
                    int hit = 0, pos = 0, gain = 0, loss = 0, dead = 0, init_hit = 0, init_pos = 0;
                    for (int i = 0; i < N; ++i) {
                        bool h_i = (cur[i].hit_k <= K);
                        bool p_i = h_i && cur[i].pos_at_hit;
                        bool p_0 = (base[i].hit_k <= K) && base[i].pos_at_hit;
                        hit += h_i;
                        pos += p_i;
                        gain += (p_i && !p_0);
                        loss += (p_0 && !p_i);
                        dead += (cur[i].dead && cur[i].dead_k <= K);
                        init_hit += (cur[i].hit_k == 0);
                        init_pos += (cur[i].hit_k == 0 && cur[i].pos_at_hit);
                    }
                    f << L << "\t" << m << "\t" << delta << "\t" << eps << "\t" << K << "\t"
                      << N << "\t" << hit << "\t" << pos << "\t" << gain << "\t" << loss << "\t"
                      << dead << "\t" << init_hit << "\t" << init_pos << "\n";
                    if (K == 8192 && (eps == 0.0 || eps == 0.001 || eps == 0.01 || eps == 0.02 || eps == 0.05 || eps == 0.1 || eps == 1.0)) {
                        std::printf("    eps=%-7g hit=%4d (%.3f) pos=%4d (%.3f) +%-3d/-%-4d dead=%4d\n",
                                    eps, hit, (double)hit / N, pos, (double)pos / N, gain, loss, dead);
                    }
                }
            }
        }
    }

    // Panel B: Multi-delta cliff scaling (L=4, m=8, sigma=eta=1, N=1024, K=8192)
    {
        std::ofstream f(out_dir + "/o88_panel_deltas.tsv");
        f << "L\tm\tdelta\teps_star\teps\tK\ttrials\thit\tpos\tundecided\tdead\n";
        const int N = 1024, m = 8, K = 8192;
        std::mt19937_64 rng(998877ULL);
        std::normal_distribution<double> norm(0.0, 1.0);
        std::vector<Net> init(N, Net(m));
        for (auto& net : init)
            for (auto& u : net)
                u = {norm(rng), norm(rng), norm(rng), norm(rng)};
        const std::vector<double> eps_grid = {0.0, 0.01, 0.02, 0.05, 0.1, 0.15, 0.2, 0.3, 0.5, 1.0};
        std::printf("\n=== Panel B: Tolerance Cliff Scaling (L=4, m=8, sigma=eta=1, N=1024, K=8192) ===\n");
        for (double delta : {0.005, 0.02, 0.05, 0.1}) {
            double eps_star = 10.0 * delta / 3.0;
            std::printf("  delta=%.3f (eps*=%.4f):", delta, eps_star);
            for (double eps : eps_grid) {
                int hit = 0, pos = 0, dead = 0;
                #pragma omp parallel for reduction(+:hit,pos,dead) schedule(dynamic, 8)
                for (int i = 0; i < N; ++i) {
                    auto r = run_trajectory<L>(init[i], eps, delta, 1.0, K);
                    if (r.hit_k <= K) { ++hit; if (r.pos_at_hit) ++pos; }
                    else if (r.dead) ++dead;
                }
                int undecided = N - hit - dead;
                f << L << "\t" << m << "\t" << delta << "\t" << eps_star << "\t" << eps << "\t"
                  << K << "\t" << N << "\t" << hit << "\t" << pos << "\t" << undecided << "\t" << dead << "\n";
                std::printf(" %.2f", (double)pos / N);
            }
            std::printf("\n");
        }
    }

    // Panel C: Polynomial first-hit scaling tau_delta = delta^{-1+o(1)} on separating basin (m=2, L=4, eps=0.1)
    {
        std::ofstream f(out_dir + "/o88_basin_scaling.tsv");
        f << "L\tm\teps\tdelta\ttau_delta\tfail\tprobe\tr_sq\tlog_tau_over_log_inv_delta\n";
        // Two-unit separator: +r*[c - p]_+ - r*[p - c]_+ starting at r = 0.7 (F_0 > 0.1)
        Net net{{0.7, 0.0, -0.7, 0.7}, {-0.7, 0.0, 0.7, -0.7}};
        double eps = 0.1, eta = 1.0;
        std::vector<double> targets = {1e-1, 3e-2, 1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 1e-5};
        size_t ti = 0;
        std::printf("\n=== Panel C: Path-Margin Basin Scaling (L=4, m=2, eps=0.1, eta=1) ===\n");
        for (int k = 0; k <= 300000 && ti < targets.size(); ++k) {
            auto E = evaluate_rl<L>(net, eps);
            while (ti < targets.size() && E.fail <= targets[ti]) {
                double d = targets[ti];
                double rsq = 0.0;
                for (const auto& u : net) rsq += u.a*u.a + u.b*u.b + u.p*u.p + u.c*u.c;
                double exp_ratio = (k > 0) ? (std::log((double)k) / std::log(1.0 / d)) : 0.0;
                double pr = net_out(net, (L + 1) / 2, 0);
                std::printf("  delta=%.0e tau=%6d fail=%.4e probe=%.4f r^2=%.3f log(tau)/log(1/d)=%.4f\n",
                            d, k, E.fail, pr, rsq, exp_ratio);
                f << L << "\t2\t" << eps << "\t" << d << "\t" << k << "\t" << E.fail << "\t"
                  << pr << "\t" << rsq << "\t" << exp_ratio << "\n";
                ++ti;
            }
            pg_step<L>(net, E, eta, eps);
        }
    }
}

} // namespace

int main(int argc, char** argv) {
    std::string out_dir = (argc >= 2) ? argv[1] : ".";
    run_self_tests();
    print_structural_constants(out_dir);

    {
        std::ofstream f(out_dir + "/o88_onset_witness.tsv");
        f << "L\teps\tgate_k\thit_k\teps_gate\teps_hit\tprobe_at_hit\n";
        verify_onset_witness<4>(f, 0.005);
        verify_onset_witness<8>(f, 0.005);
    }

    {
        std::ofstream f(out_dir + "/o88_wide_limit.tsv");
        f << "L\tdelta\teps_star\teps_over_star\teps\tP_U_inf\tP_V_inf\tproxy_share\n";
        compute_wide_limit<4>(f, 2000000);
        compute_wide_limit<8>(f, 1000000);
    }

    run_finite_width_panels(out_dir);
    std::printf("\n[ALL VERIFICATION CHECKS COMPLETED]\n");
    return 0;
}
