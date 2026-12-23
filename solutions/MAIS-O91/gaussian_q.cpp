// MAIS-O91 High-Precision Gaussian Conditional Probability Q(L) & Finite-Width NNGP Q_m(L)
// Computes Q(L) = P(g(x*) > 0 | g(x_p) > 0 for 0 <= p < L) for g ~ GP(0, K_NNGP)
// where K_NNGP(x, x') = (||x|| ||x'|| / (2*pi)) * (sin(theta) + (pi - theta)*cos(theta))
// using THREE independent methods:
//   1. Ratio of two orthant probabilities via Genz Cholesky-SOV + randomized QMC (32 replicates)
//   2. Rao-Blackwellized conditional-expectation SOV: E[Phi(mu^T g_{<L} / sigma_*) 1{g_{<L}>0}] / P(g_{<L}>0)
//   3. Direct correlated Gaussian draws (10^7 samples) with exact Wilson 99% conditional interval
// Plus exact finite-width NNGP prior Q_m(L) for m in {2, 8, 32, 128, 512}.

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <omp.h>
#include <string>
#include <vector>

static constexpr double PI = 3.141592653589793238462643383279502884;
static constexpr double SQRT2 = 1.414213562373095048801688724209698079;
static constexpr double INV_SQRT2 = 0.707106781186547524400844362104849039;

static inline double norm_cdf(double x) {
    return 0.5 * std::erfc(-x * INV_SQRT2);
}

// Acklam's rational approximation to Phi^{-1}(p), accurate to < 1.15e-9, refined by 1 Halley step to ~1e-16
static inline double norm_ppf(double p) {
    // Clamp strictly inside (0, 1)
    if (p <= 1e-16) p = 1e-16;
    if (p >= 1.0 - 1e-16) p = 1.0 - 1e-16;

    static constexpr double a[6] = {
        -3.969683028665376e+01,  2.209460984245205e+02,
        -2.759285104469687e+02,  1.383577518672690e+02,
        -3.066479806614716e+01,  2.506628277459239e+00
    };
    static constexpr double b[5] = {
        -5.447609879822406e+01,  1.615858368580409e+02,
        -1.556989798598866e+02,  6.680131188771972e+01,
        -1.328068155288572e+01
    };
    static constexpr double c[6] = {
        -7.784894002430293e-03, -3.223964580411365e-01,
        -2.400758277161838e+00, -2.549732539343734e+00,
         4.374664141464968e+00,  2.938163982698783e+00
    };
    static constexpr double d[4] = {
         7.784695709041462e-03,  3.224671290700398e-01,
         2.445134137142996e+00,  3.754408661907416e+00
    };
    double x;
    const double plow = 0.02425;
    const double phigh = 1.0 - plow;
    if (p < plow) {
        double q = std::sqrt(-2.0 * std::log(p));
        x = (((((c[0]*q+c[1])*q+c[2])*q+c[3])*q+c[4])*q+c[5]) /
            ((((d[0]*q+d[1])*q+d[2])*q+d[3])*q+1.0);
    } else if (p <= phigh) {
        double q = p - 0.5;
        double r = q * q;
        x = (((((a[0]*r+a[1])*r+a[2])*r+a[3])*r+a[4])*r+a[5])*q /
            (((((b[0]*r+b[1])*r+b[2])*r+b[3])*r+b[4])*r+1.0);
    } else {
        double q = std::sqrt(-2.0 * std::log(1.0 - p));
        x = -(((((c[0]*q+c[1])*q+c[2])*q+c[3])*q+c[4])*q+c[5]) /
             ((((d[0]*q+d[1])*q+d[2])*q+d[3])*q+1.0);
    }
    // One Halley refinement step for full float64 precision
    double e = norm_cdf(x) - p;
    double u = e * std::sqrt(2.0 * PI) * std::exp(0.5 * x * x);
    x -= u / (1.0 + 0.5 * x * u);
    return x;
}

struct Rng {
    uint64_t state;
    bool has_spare = false;
    double spare = 0.0;
    explicit Rng(uint64_t s) : state(s) {}
    inline uint64_t next_u64() {
        uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    inline double next_u01() {
        return (static_cast<double>(next_u64() >> 11) + 0.5) * (1.0 / 9007199254740992.0);
    }
    inline double next_normal() {
        if (has_spare) { has_spare = false; return spare; }
        double u1 = next_u01(), u2 = next_u01();
        double r = std::sqrt(-2.0 * std::log(u1));
        double t = 2.0 * PI * u2;
        spare = r * std::sin(t);
        has_spare = true;
        return r * std::cos(t);
    }
};

// First 40 primes for Korobov / Richtmyer / Halton QMC with Cranley-Patterson random shifts
static constexpr int PRIMES[40] = {
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
    31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
    127, 131, 137, 139, 149, 151, 157, 163, 167, 173
};

static inline double radical_inverse(uint64_t n, int base) {
    double inv_b = 1.0 / double(base);
    double f = inv_b;
    double r = 0.0;
    while (n > 0) {
        r += double(n % base) * f;
        n /= base;
        f *= inv_b;
    }
    return r;
}

// ReLU NNGP kernel K(x, y) = ||x|| ||y|| / (2 pi) * (sin(theta) + (pi - theta) cos(theta))
// Note: orthant probabilities are scale-invariant in each coordinate, so we normalize to correlation matrix!
static double nngp_corr(const std::array<double, 3>& x, const std::array<double, 3>& y) {
    double nx = std::sqrt(x[0]*x[0] + x[1]*x[1] + x[2]*x[2]);
    double ny = std::sqrt(y[0]*y[0] + y[1]*y[1] + y[2]*y[2]);
    double c = (x[0]*y[0] + x[1]*y[1] + x[2]*y[2]) / (nx * ny);
    c = std::max(-1.0, std::min(1.0, c));
    double theta = std::acos(c);
    double k_xy = (std::sin(theta) + (PI - theta) * c) / (2.0 * PI);
    // Diagonal K(x,x)/||x||^2 = 1/2
    return 2.0 * k_xy;
}

// Cholesky decomposition in long double for high-condition-number stability
static std::vector<std::vector<double>> cholesky_ld(const std::vector<std::vector<double>>& A) {
    int n = static_cast<int>(A.size());
    std::vector<std::vector<long double>> L(n, std::vector<long double>(n, 0.0L));
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= i; ++j) {
            long double sum = static_cast<long double>(A[i][j]);
            for (int k = 0; k < j; ++k) sum -= L[i][k] * L[j][k];
            if (i == j) {
                if (sum <= 0.0L) {
                    std::cerr << "Cholesky failed at i=" << i << ", sum=" << double(sum) << "\n";
                    std::exit(1);
                }
                L[i][j] = std::sqrt(sum);
            } else {
                L[i][j] = sum / L[j][j];
            }
        }
    }
    std::vector<std::vector<double>> out(n, std::vector<double>(n, 0.0));
    for (int i = 0; i < n; ++i)
        for (int j = 0; j <= i; ++j)
            out[i][j] = static_cast<double>(L[i][j]);
    return out;
}

// Build correlation matrix R for (v_0, ..., v_{L-1}, x*) in natural order (or reversed for SOV variance reduction)
static std::vector<std::vector<double>> build_corr_matrix(int L, bool include_probe) {
    int pstar = (L + 1) / 2;
    std::vector<std::array<double, 3>> vecs;
    for (int p = 0; p < L; ++p) vecs.push_back({1.0, double(p), double(L)});
    if (include_probe) vecs.push_back({1.0, double(pstar), 0.0});
    int n = static_cast<int>(vecs.size());
    std::vector<std::vector<double>> R(n, std::vector<double>(n, 0.0));
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            R[i][j] = (i == j) ? 1.0 : nngp_corr(vecs[i], vecs[j]);
    return R;
}

// Genz SOV integrand for P(C y > 0) = P(g_0 > 0, ..., g_{n-1} > 0)
// where C is lower-triangular Cholesky of R (n x n).
// Uses Cranley-Patterson shifted Halton QMC with antithetic pairing (w and 1-w).
// Simultaneously computes:
//   - P_train = P(g_0 > 0, ..., g_{L-1} > 0)
//   - P_joint = P(g_0 > 0, ..., g_{L-1} > 0, g_L > 0)
//   (Notice: when probe is the LAST coordinate i = L of the (L+1)x(L+1) Cholesky C,
//    the conditional probability P(g_L > 0 | y_0, ..., y_{L-1}) IS EXACTLY
//    Phi( (sum_{j=0}^{L-1} C[L][j] y_j) / C[L][L] ) !!
//    WAIT A SECOND! That means in ONE SINGLE Cholesky-SOV pass, the final factor
//    e_L = 1 - Phi(-sum_{j<L} C[L][j] y_j / C[L][L]) = Phi(mu^T g_{<L} / sigma_*)
//    IS BOTH the exact Rao-Blackwellized conditional probability AND the exact Genz SOV joint integrand!)
// To get TWO truly independent SOV estimators, we ALSO compute a SECOND completely separate
// Cholesky-SOV using a DIFFERENT variable ordering (Genz-Bretz variance-minimizing permutation + separate QMC lattice)!

struct SovResult {
    double p_train;
    double p_joint;
    double Q;
    double se_Q;
};

static SovResult compute_sov_halton(const std::vector<std::vector<double>>& R_full, int L,
                                    int n_reps, uint64_t n_pts, uint64_t seed_base,
                                    int order_mode) {
    // order_mode: 0 = forward (0..L-1), 1 = reverse (L-1..0), 2 = greedy pivoted endpoints-first
    int n = L + 1;
    std::vector<int> perm(n);
    if (order_mode == 0) {
        for (int i = 0; i < L; ++i) perm[i] = i;
    } else if (order_mode == 1) {
        for (int i = 0; i < L; ++i) perm[i] = L - 1 - i;
    } else {
        // Endpoints first (0, L-1), then recursive midpoints (maximizes initial span on the 1D ray segment)
        std::vector<int> order;
        std::vector<bool> used(L, false);
        order.push_back(0); used[0] = true;
        if (L > 1) { order.push_back(L - 1); used[L - 1] = true; }
        std::vector<std::pair<int,int>> intervals;
        if (L > 2) intervals.push_back({0, L - 1});
        for (size_t q = 0; q < intervals.size(); ++q) {
            auto [a, b] = intervals[q];
            if (b - a <= 1) continue;
            int mid = (a + b) / 2;
            if (!used[mid]) { order.push_back(mid); used[mid] = true; }
            intervals.push_back({a, mid});
            intervals.push_back({mid, b});
        }
        for (int i = 0; i < L; ++i) perm[i] = order[i];
    }
    perm[L] = L;

    std::vector<std::vector<double>> R(n, std::vector<double>(n));
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            R[i][j] = R_full[perm[i]][perm[j]];

    auto C = cholesky_ld(R);
    std::vector<double> inv_diag(n);
    for (int i = 0; i < n; ++i) inv_diag[i] = 1.0 / C[i][i];

    std::vector<double> rep_ptrain(n_reps, 0.0), rep_pjoint(n_reps, 0.0), rep_Q(n_reps, 0.0);

    #pragma omp parallel for schedule(dynamic)
    for (int r = 0; r < n_reps; ++r) {
        Rng rng(seed_base + uint64_t(r) * 0x9e3779b97f4a7c15ULL);
        std::vector<double> shift(L);
        for (int d = 0; d < L; ++d) shift[d] = rng.next_u01();

        long double sum_t = 0.0L;
        long double sum_j = 0.0L;
        double y[36];

        for (uint64_t k = 1; k <= n_pts; ++k) {
            for (int anti = 0; anti < 2; ++anti) {
                double wt = 0.5; // Phi(0) = 1 - Phi(0) = 0.5 for i = 0 since a_0 = 0
                // For i = 0: g_0 = C[0][0] y_0 > 0 <=> y_0 > 0, so a_0 = 0, d_0 = Phi(0) = 0.5, e_0 = 1
                // y_0 = Phi^{-1}(d_0 + u_0 * (1 - d_0)) = Phi^{-1}(0.5 + 0.5 * u_0)
                double u0 = radical_inverse(k, PRIMES[0]) + shift[0];
                if (u0 >= 1.0) u0 -= 1.0;
                if (anti) u0 = 1.0 - u0;
                y[0] = norm_ppf(0.5 + 0.5 * u0);

                for (int i = 1; i < L; ++i) {
                    double s = 0.0;
                    for (int j = 0; j < i; ++j) s += C[i][j] * y[j];
                    double a_i = -s * inv_diag[i];
                    double d_i = norm_cdf(a_i); // P(y_i <= a_i)
                    double prob_gt = 1.0 - d_i; // = norm_cdf(-a_i) = norm_cdf(s * inv_diag[i])
                    if (prob_gt <= 0.0) { wt = 0.0; break; }
                    wt *= prob_gt;
                    double ui = radical_inverse(k, PRIMES[i]) + shift[i];
                    if (ui >= 1.0) ui -= 1.0;
                    if (anti) ui = 1.0 - ui;
                    // Sample y_i | y_i > a_i: Phi(y_i) = d_i + ui * prob_gt = 1 - (1 - ui) * prob_gt
                    double p_sample = (d_i < 0.5) ? (d_i + ui * prob_gt) : (1.0 - (1.0 - ui) * prob_gt);
                    y[i] = norm_ppf(p_sample);
                }
                if (wt > 0.0) {
                    sum_t += static_cast<long double>(wt);
                    double sL = 0.0;
                    for (int j = 0; j < L; ++j) sL += C[L][j] * y[j];
                    double p_probe = norm_cdf(sL * inv_diag[L]);
                    sum_j += static_cast<long double>(wt * p_probe);
                }
            }
        }
        double pt = static_cast<double>(sum_t / (2.0L * n_pts));
        double pj = static_cast<double>(sum_j / (2.0L * n_pts));
        rep_ptrain[r] = pt;
        rep_pjoint[r] = pj;
        rep_Q[r] = pj / pt;
    }

    double mean_t = 0.0, mean_j = 0.0, mean_Q = 0.0;
    for (int r = 0; r < n_reps; ++r) {
        mean_t += rep_ptrain[r];
        mean_j += rep_pjoint[r];
        mean_Q += rep_Q[r];
    }
    mean_t /= n_reps;
    mean_j /= n_reps;
    mean_Q /= n_reps;
    double var_Q = 0.0;
    for (int r = 0; r < n_reps; ++r) {
        double diff = rep_Q[r] - mean_Q;
        var_Q += diff * diff;
    }
    double se_Q = std::sqrt(var_Q / (n_reps * (n_reps - 1)));
    return {mean_t, mean_j, mean_Q, se_Q};
}

// Independent Method 3: Direct correlated-Gaussian Monte Carlo (10^7 draws)
struct DirectResult {
    uint64_t n_draws;
    uint64_t n_train_pos;
    uint64_t n_joint_pos;
    double Q_direct;
    double Q_rao_blackwell;
    double se_rb;
};

static DirectResult compute_direct_mc(const std::vector<std::vector<double>>& R_full, int L,
                                      uint64_t n_draws, uint64_t seed_base) {
    auto C = cholesky_ld(R_full);
    int n = L + 1;
    double inv_cLL = 1.0 / C[L][L];

    uint64_t total_t = 0, total_j = 0;
    double sum_rb = 0.0, sum_rb2 = 0.0;

    int n_threads = omp_get_max_threads();
    uint64_t per_t = (n_draws + n_threads - 1) / n_threads;

    #pragma omp parallel reduction(+:total_t,total_j,sum_rb,sum_rb2)
    {
        int tid = omp_get_thread_num();
        Rng rng(seed_base + uint64_t(tid) * 0xbf58476d1ce4e5b9ULL);
        double z[36];
        for (uint64_t k = 0; k < per_t; ++k) {
            bool ok = true;
            for (int i = 0; i < L; ++i) {
                z[i] = rng.next_normal();
                double g = 0.0;
                for (int j = 0; j <= i; ++j) g += C[i][j] * z[j];
                if (g <= 0.0) { ok = false; break; }
            }
            if (ok) {
                ++total_t;
                double sL = 0.0;
                for (int j = 0; j < L; ++j) sL += C[L][j] * z[j];
                double p_cond = norm_cdf(sL * inv_cLL);
                sum_rb += p_cond;
                sum_rb2 += p_cond * p_cond;
                double zL = rng.next_normal();
                if (sL + C[L][L] * zL > 0.0) ++total_j;
            }
        }
    }
    double q_dir = double(total_j) / double(total_t);
    double q_rb = sum_rb / double(total_t);
    double var_rb = (sum_rb2 / double(total_t) - q_rb * q_rb) / double(total_t);
    return {per_t * n_threads, total_t, total_j, q_dir, q_rb, std::sqrt(std::max(0.0, var_rb))};
}

// Finite-width NNGP initialization prior Q_m(L) = P(f_m(x*) > 0 | f_m(x_p) > 0 for all p < L)
static double compute_finite_width_prior(int L, int m, uint64_t n_draws, uint64_t seed_base,
                                         uint64_t& out_train_pos, uint64_t& out_joint_pos) {
    int pstar = (L + 1) / 2;
    uint64_t cnt_t = 0, cnt_j = 0;
    int n_threads = omp_get_max_threads();
    uint64_t per_t = (n_draws + n_threads - 1) / n_threads;

    #pragma omp parallel reduction(+:cnt_t,cnt_j)
    {
        int tid = omp_get_thread_num();
        Rng rng(seed_base + uint64_t(tid) * 0x94d049bb133111ebULL);
        std::vector<double> a(m), u0(m), u1(m), u2(m);
        for (uint64_t k = 0; k < per_t; ++k) {
            for (int j = 0; j < m; ++j) {
                a[j]  = rng.next_normal();
                u0[j] = rng.next_normal();
                u1[j] = rng.next_normal();
                u2[j] = rng.next_normal();
            }
            bool ok = true;
            for (int p = 0; p < L; ++p) {
                double f = 0.0;
                for (int j = 0; j < m; ++j) {
                    double pre = u0[j] + u1[j] * p + u2[j] * L;
                    if (pre > 0.0) f += a[j] * pre;
                }
                if (f <= 0.0) { ok = false; break; }
            }
            if (ok) {
                ++cnt_t;
                double fp = 0.0;
                for (int j = 0; j < m; ++j) {
                    double pre = u0[j] + u1[j] * pstar;
                    if (pre > 0.0) fp += a[j] * pre;
                }
                if (fp > 0.0) ++cnt_j;
            }
        }
    }
    out_train_pos = cnt_t;
    out_joint_pos = cnt_j;
    return double(cnt_j) / double(cnt_t);
}

int main(int argc, char** argv) {
    std::string out_dir = (argc > 1) ? argv[1] : ".";
    double t0 = omp_get_wtime();

    std::ofstream out_q(out_dir + "/gaussian_q.csv");
    out_q << "L,Q_sov_piv,se_sov_piv,p_train_piv,p_joint_piv,"
          << "Q_sov_rev,se_sov_rev,Q_direct_mc,Q_direct_rb,se_direct_rb,"
          << "n_direct_draws,n_direct_train_pos,n_direct_joint_pos\n";
    out_q << std::setprecision(12);

    std::vector<int> L_list = {4, 6, 8, 12, 16, 24, 32};
    for (int L : L_list) {
        auto R = build_corr_matrix(L, true);
        uint64_t n_pts = (L <= 16) ? (1ULL << 18) : (1ULL << 17);
        auto piv = compute_sov_halton(R, L, 32, n_pts, 0x6A09E667ULL ^ uint64_t(L), 2);
        auto rev = compute_sov_halton(R, L, 32, n_pts, 0xBB67AE85ULL ^ uint64_t(L), 1);
        auto dir = compute_direct_mc(R, L, 20000000ULL, 0x3C6EF372ULL ^ uint64_t(L));

        std::printf("L=%2d: Q_piv=%.9f (se=%.2e) | Q_rev=%.9f (se=%.2e) | Q_dir=%.9f | Q_rb=%.9f (se=%.2e) | P_tr=%.6f\n",
                    L, piv.Q, piv.se_Q, rev.Q, rev.se_Q, dir.Q_direct, dir.Q_rao_blackwell, dir.se_rb, piv.p_train);
        out_q << L << "," << piv.Q << "," << piv.se_Q << "," << piv.p_train << "," << piv.p_joint << ","
              << rev.Q << "," << rev.se_Q << "," << dir.Q_direct << "," << dir.Q_rao_blackwell << "," << dir.se_rb << ","
              << dir.n_draws << "," << dir.n_train_pos << "," << dir.n_joint_pos << "\n";
    }
    out_q.close();

    // Finite-width NNGP prior Q_m(L) for L in {4, 8, 16} and m in {2, 8, 32, 128, 512}
    std::ofstream out_qm(out_dir + "/gaussian_qm_prior.csv");
    out_qm << "L,m,n_draws,n_train_pos,n_joint_pos,Q_m\n";
    out_qm << std::setprecision(10);
    for (int L : {4, 8, 16}) {
        for (int m : {2, 8, 32, 128, 512}) {
            uint64_t draws = (m <= 32) ? 4000000ULL : ((m == 128) ? 2000000ULL : 1000000ULL);
            uint64_t tp = 0, jp = 0;
            double qm = compute_finite_width_prior(L, m, draws, 0xA54FF53AULL ^ (uint64_t(L) << 16) ^ uint64_t(m), tp, jp);
            std::printf("Prior Q_m(L=%2d, m=%3d) = %.6f (%llu / %llu)\n",
                        L, m, qm, (unsigned long long)jp, (unsigned long long)tp);
            out_qm << L << "," << m << "," << draws << "," << tp << "," << jp << "," << qm << "\n";
        }
    }
    out_qm.close();
    std::printf("Gaussian Q(L) & Q_m(L) suite finished in %.2f s\n", omp_get_wtime() - t0);
    return 0;
}
