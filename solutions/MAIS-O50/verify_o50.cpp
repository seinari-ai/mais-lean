#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <random>
#include <vector>

// Finite-time numerical illustrations for (5,2) and the two-layer (2,2) model.

static constexpr int GL4_N = 4;
static constexpr double GL4_X[GL4_N] = {
    0.06943184420297371, 0.33000947820757187,
    0.66999052179242813, 0.93056815579702629
};
static constexpr double GL4_W[GL4_N] = {
    0.17392742256872693, 0.32607257743127307,
    0.32607257743127307, 0.17392742256872693
};

static inline void int_1d(double coef, double c, bool is_self, double x_i,
                          double& L, double& dcoef, double& dc) {
    if (std::abs(coef) < 1e-13) {
        double p = c > 0.0 ? c : 0.0;
        if (is_self) {
            L = 1.0/3.0 - p + p*p;
            if (c > 0.0) { dc = 2.0*c - 1.0; dcoef = c - 2.0/3.0; }
            else { dc = 0.0; dcoef = 0.0; }
        } else {
            double r = p - x_i; L = r*r;
            if (c > 0.0) { dc = 2.0*r; dcoef = r; }
            else { dc = 0.0; dcoef = 0.0; }
        }
        return;
    }
    double u0, u1;
    if (coef > 0.0) { u0 = std::clamp(-c/coef, 0.0, 1.0); u1 = 1.0; }
    else { u0 = 0.0; u1 = std::clamp(-c/coef, 0.0, 1.0); }
    double I0 = u1 - u0, I1 = 0.5*(u1*u1 - u0*u0), I2 = (u1*u1*u1 - u0*u0*u0)/3.0;
    if (is_self) {
        L = 1.0/3.0 + (coef*coef - 2*coef)*I2 + 2*(coef - 1)*c*I1 + c*c*I0;
        dcoef = 2*((coef - 1)*I2 + c*I1);
        dc = 2*((coef - 1)*I1 + c*I0);
    } else {
        L = x_i*x_i + coef*coef*I2 + 2*coef*(c - x_i)*I1 + (c*c - 2*c*x_i)*I0;
        dcoef = 2*(coef*I2 + (c - x_i)*I1);
        dc = 2*(coef*I1 + (c - x_i)*I0);
    }
}

// --- Part 2: (5,2) ---
struct Toy52 {
    double S, lam;
    double loss_and_grad(const double y[15], double g[15]) const {
        for (int i = 0; i < 15; ++i) g[i] = 0.0;
        double G[5][5];
        for (int i = 0; i < 5; ++i)
            for (int j = i; j < 5; ++j)
                G[i][j] = G[j][i] = y[2*i]*y[2*j] + y[2*i+1]*y[2*j+1];
        double dG[5][5] = {}, db[5] = {};
        double total_L = 0.0, q = 1.0 - S;
        for (int i = 0; i < 5; ++i) {
            double bi = y[10+i];
            for (int mask = 0; mask < 32; ++mask) {
                int act[5], k = 0; double prob = 1.0;
                for (int j = 0; j < 5; ++j) {
                    if (mask & (1<<j)) { act[k++] = j; prob *= q; } else prob *= S;
                }
                if (k == 0) {
                    double p = bi > 0 ? bi : 0; total_L += prob*p*p; db[i] += prob*2*p; continue;
                }
                int best = 0;
                for (int a = 1; a < k; ++a)
                    if (std::abs(G[i][act[a]]) > std::abs(G[i][act[best]])) best = a;
                int j_star = act[best], oth[4], ko = 0;
                for (int a = 0; a < k; ++a) if (a != best) oth[ko++] = act[a];
                double coef = G[i][j_star];
                bool is_self = (j_star == i), i_in_oth = (!is_self) && ((mask & (1<<i)) != 0);
                int total_pts = 1; for (int a = 0; a < ko; ++a) total_pts *= GL4_N;
                double xs[4];
                for (int pt = 0; pt < total_pts; ++pt) {
                    int tmp = pt; double w = prob, c = bi, xi_val = 0;
                    for (int a = 0; a < ko; ++a) {
                        int idx = tmp % GL4_N; tmp /= GL4_N;
                        double xv = GL4_X[idx]; xs[a] = xv; w *= GL4_W[idx];
                        c += G[i][oth[a]] * xv;
                        if (oth[a] == i) xi_val = xv;
                    }
                    double L_pt, dcoef, dc;
                    int_1d(coef, c, is_self, i_in_oth ? xi_val : 0.0, L_pt, dcoef, dc);
                    total_L += w * L_pt; dG[i][j_star] += w * dcoef; db[i] += w * dc;
                    for (int a = 0; a < ko; ++a) dG[i][oth[a]] += w * dc * xs[a];
                }
            }
        }
        double R = 0;
        for (int i = 0; i < 5; ++i)
            for (int j = 0; j < 5; ++j)
                if (i != j) { R += G[i][j]*G[i][j]; dG[i][j] += 2*lam*G[i][j]; }
        total_L += lam * R;
        for (int i = 0; i < 5; ++i) {
            for (int j = 0; j < 5; ++j) {
                double cf = dG[i][j] + dG[j][i];
                g[2*i] += cf*y[2*j]; g[2*i+1] += cf*y[2*j+1];
            }
            g[10+i] = db[i];
        }
        return total_L;
    }
    double coherence(const double y[15], double tol = 1e-3) const {
        int nz[5], k = 0; double norms[5];
        for (int i = 0; i < 5; ++i) {
            norms[i] = std::hypot(y[2*i], y[2*i+1]);
            if (norms[i] > tol) nz[k++] = i;
        }
        if (k <= 1) return 0.0;
        double mu = 0.0;
        for (int a = 0; a < k; ++a)
            for (int b = a+1; b < k; ++b) {
                int i = nz[a], j = nz[b];
                mu = std::max(mu, std::abs(y[2*i]*y[2*j] + y[2*i+1]*y[2*j+1])/(norms[i]*norms[j]));
            }
        return mu;
    }
    void integrate(const double W0[10], double y[15], double& gn_out) const {
        for (int i = 0; i < 10; ++i) y[i] = W0[i];
        for (int i = 10; i < 15; ++i) y[i] = 0.0;
        double g1[15], g2[15], g3[15], g4[15], tmp[15], dt = 0.05;
        for (int step = 0; step < 20000; ++step) {
            loss_and_grad(y, g1);
            double gn = 0; for (int i = 0; i < 15; ++i) gn += g1[i]*g1[i]; gn = std::sqrt(gn);
            if (gn < 1e-7) { gn_out = gn; return; }
            double h = std::min(dt, std::min(1.0, 0.05/gn));
            for (int i = 0; i < 15; ++i) tmp[i] = y[i] - 0.5*h*g1[i]; loss_and_grad(tmp, g2);
            for (int i = 0; i < 15; ++i) tmp[i] = y[i] - 0.5*h*g2[i]; loss_and_grad(tmp, g3);
            for (int i = 0; i < 15; ++i) tmp[i] = y[i] - h*g3[i]; loss_and_grad(tmp, g4);
            for (int i = 0; i < 15; ++i) y[i] -= (h/6.0)*(g1[i]+2*g2[i]+2*g3[i]+g4[i]);
            dt = std::min(h*1.1, 1.0);
        }
        loss_and_grad(y, g1);
        double gn = 0; for (int i = 0; i < 15; ++i) gn += g1[i]*g1[i]; gn_out = std::sqrt(gn);
    }
};

// --- Part 3: (m=k=2) privileged-basis autoencoder ---
static constexpr int NQ3 = 20;
static double Q3X[NQ3];
using Vec12 = std::array<double, 12>;

static inline void eval3_pt(const Vec12& th, double x0, double x1, double wt, double& loss, Vec12& g) {
    double u0 = th[0]*x0 + th[1]*x1 + th[4], u1 = th[2]*x0 + th[3]*x1 + th[5];
    double h0 = u0 > 0 ? u0 : 0, h1 = u1 > 0 ? u1 : 0;
    double z0 = th[6]*h0 + th[7]*h1 + th[10], z1 = th[8]*h0 + th[9]*h1 + th[11];
    double y0 = z0 > 0 ? z0 : 0, y1 = z1 > 0 ? z1 : 0;
    double r0 = y0 - x0, r1 = y1 - x1;
    loss += wt*(r0*r0 + r1*r1);
    double dz0 = z0 > 0 ? 2*wt*r0 : 0, dz1 = z1 > 0 ? 2*wt*r1 : 0;
    g[10] += dz0; g[11] += dz1;
    g[6] += dz0*h0; g[7] += dz0*h1; g[8] += dz1*h0; g[9] += dz1*h1;
    double dh0 = dz0*th[6] + dz1*th[8], dh1 = dz0*th[7] + dz1*th[9];
    if (u0 > 0) { g[0] += dh0*x0; g[1] += dh0*x1; g[4] += dh0; }
    if (u1 > 0) { g[2] += dh1*x0; g[3] += dh1*x1; g[5] += dh1; }
}

static inline double loss3(const Vec12& th, double S, Vec12& g) {
    g.fill(0.0); double loss = 0.0, q = 1.0 - S;
    eval3_pt(th, 0, 0, S*S, loss, g);
    for (int i = 0; i < NQ3; ++i) {
        eval3_pt(th, Q3X[i], 0, S*q/NQ3, loss, g);
        eval3_pt(th, 0, Q3X[i], S*q/NQ3, loss, g);
    }
    for (int i = 0; i < NQ3; ++i)
        for (int j = 0; j < NQ3; ++j)
            eval3_pt(th, Q3X[i], Q3X[j], q*q/(NQ3*NQ3), loss, g);
    return loss;
}

static inline bool in_farkas_frozen(const Vec12& th) {
    if (!(th[6] < 0 && th[7] < 0 && th[8] < 0 && th[9] < 0)) return false;
    // W rows: (w00,w01) = (th[0],th[1]), (w10,w11) = (th[2],th[3])
    double a0 = th[0], b0 = th[1], a1 = th[2], b1 = th[3];
    if ((a0 > 0 && b0 > 0) || (a1 > 0 && b1 > 0)) return true;
    // Extra cone: one in Q4 (a>0, b<0), one in Q2 (a<0, b>0), and det > 0 (angle < pi)
    if (a0 > 0 && b0 < 0 && a1 < 0 && b1 > 0 && (a0*b1 - b0*a1 > 0)) return true;
    if (a1 > 0 && b1 < 0 && a0 < 0 && b0 > 0 && (a1*b0 - b1*a0 > 0)) return true;
    return false;
}

int main() {
    // Part 2 finite sample: (5,2), S=0.90, sigma=0.50, N=200
    std::mt19937_64 rng(2026);
    std::normal_distribution<double> N01(0.0, 1.0);
    const int N2 = 200;
    std::vector<std::array<double, 10>> Z2(N2);
    for (int i = 0; i < N2; ++i) for (int j = 0; j < 10; ++j) Z2[i][j] = 0.5 * N01(rng);

    printf("=== Part 2 illustration: (m=5,n=2), S=0.90, sigma=0.50, c=0.85 (N=%d) ===\n", N2);
    for (double lam : {0.0, 0.002, 0.004, 0.008, 0.015, 0.020, 0.030}) {
        Toy52 mod{0.90, lam};
        int le85 = 0, nc = 0; double smu = 0;
        #pragma omp parallel for reduction(+:le85,nc,smu)
        for (int i = 0; i < N2; ++i) {
            double y[15], gn = 0;
            mod.integrate(Z2[i].data(), y, gn);
            if (gn > 1e-4) { nc++; continue; }
            double mu = mod.coherence(y);
            smu += mu;
            if (mu <= 0.85) le85++;
        }
        printf("  lam=%6.4f: P(mu<=0.85)=%6.4f (%3d/%d)  mean_mu=%.4f  nc=%d\n",
               lam, double(le85)/N2, le85, N2, smu/std::max(1, N2-nc), nc);
        fflush(stdout);
    }

    // Part 3 finite sample: m=k=2, S=0.50, sigma=0.50, N=800
    for (int i = 0; i < NQ3; ++i) Q3X[i] = (i + 0.5) / NQ3;
    const int N3 = 800;
    int c_zero = 0, c_farkas = 0, c_other_frz = 0, c_partial = 0;
    std::vector<double> M_zero;
    #pragma omp parallel for reduction(+:c_zero,c_farkas,c_other_frz,c_partial)
    for (int s = 0; s < N3; ++s) {
        std::mt19937_64 lr(5000 + s);
        std::normal_distribution<double> ln(0.0, 0.5);
        Vec12 th = {};
        for (int i = 0; i < 4; ++i) th[i] = ln(lr);
        for (int i = 6; i < 10; ++i) th[i] = ln(lr);
        bool fk = in_farkas_frozen(th);
        Vec12 th0 = th, g1, g2, g3, g4, tmp;
        for (int step = 0; step < 6000; ++step) {
            loss3(th, 0.5, g1);
            double gn = 0; for (double v : g1) gn += v*v; gn = std::sqrt(gn);
            if (gn < 1e-7) break;
            double h = std::min(0.025, 0.05/gn);
            for (int i = 0; i < 12; ++i) tmp[i] = th[i] - 0.5*h*g1[i]; loss3(tmp, 0.5, g2);
            for (int i = 0; i < 12; ++i) tmp[i] = th[i] - 0.5*h*g2[i]; loss3(tmp, 0.5, g3);
            for (int i = 0; i < 12; ++i) tmp[i] = th[i] - h*g3[i]; loss3(tmp, 0.5, g4);
            for (int i = 0; i < 12; ++i) th[i] -= (h/6.0)*(g1[i]+2*g2[i]+2*g3[i]+g4[i]);
        }
        double Lf = loss3(th, 0.5, g1);
        double dist = 0; for (int i = 0; i < 12; ++i) dist += (th[i]-th0[i])*(th[i]-th0[i]);
        dist = std::sqrt(dist);
        double m0 = std::max(th[0]*th[0], th[1]*th[1]) / std::max(1e-12, th[0]*th[0]+th[1]*th[1]);
        double m1 = std::max(th[2]*th[2], th[3]*th[3]) / std::max(1e-12, th[2]*th[2]+th[3]*th[3]);
        double M = std::min(m0, m1);
        if (fk) c_farkas++;
        else if (dist < 1e-5) c_other_frz++;
        else if (Lf < 1e-5) {
            c_zero++;
            #pragma omp critical
            M_zero.push_back(M);
        } else c_partial++;
    }
    std::sort(M_zero.begin(), M_zero.end());
    int nz = M_zero.size();
    printf("\n=== Part 3 illustration (m=k=2, S=0.50, sigma=0.50, N=%d) ===\n", N3);
    printf("  farkas_frozen=%d (%.4f, exact=0.03125), other_frozen=%d (%.4f), zero_loss=%d (%.4f), partial=%d (%.4f)\n",
           c_farkas, double(c_farkas)/N3, c_other_frz, double(c_other_frz)/N3,
           c_zero, double(c_zero)/N3, c_partial, double(c_partial)/N3);
    if (nz > 0) {
        printf("  zero_loss M quantiles: min=%.4f q10=%.4f q25=%.4f med=%.4f q75=%.4f q90=%.4f max=%.4f\n",
               M_zero[0], M_zero[nz/10], M_zero[nz/4], M_zero[nz/2], M_zero[3*nz/4], M_zero[9*nz/10], M_zero.back());
    }
    return 0;
}
