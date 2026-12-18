// C implementation of the coin-line dynamics (same semantics as coin.py).
// Built automatically by cwrap.py: gcc -O3 -march=native -shared -fPIC -o libcoin.so coinc.c -lm
#include <math.h>
#include <string.h>
#include <stdlib.h>

#define MAXL 16
#define MAXM 4096

static int gL, gH;
static double gwt[MAXL + 1];

// returns ret; fills g[p*(L+1)+c] with d ret / d f(p,c) if g != NULL
static double ret_grad(const double *f, double *g) {
  int L = gL, H = gH, n = L + 1;
  double q[MAXL + 1], V[2 * MAXL + 1][MAXL + 1], mu[MAXL + 1], nw[MAXL + 1];
  double ret = 0;
  if (g) memset(g, 0, sizeof(double) * n * n);
  for (int c = 1; c <= L; c++) {
    if (gwt[c] == 0) continue;
    for (int p = 0; p <= L; p++) q[p] = 1.0 / (1.0 + exp(-f[p * n + c]));
    for (int p = 0; p <= L; p++) V[0][p] = (p == c);
    for (int k = 1; k <= H; k++)
      for (int p = 0; p <= L; p++) {
        if (p == c) { V[k][p] = 1; continue; }
        int r = p + 1 > L ? L : p + 1, l = p - 1 < 0 ? 0 : p - 1;
        V[k][p] = q[p] * V[k - 1][r] + (1 - q[p]) * V[k - 1][l];
      }
    double s = 0;
    for (int p = 0; p <= L; p++) s += V[H][p];
    ret += gwt[c] * s;
    if (!g) continue;
    for (int p = 0; p <= L; p++) mu[p] = (p != c);
    for (int t = 0; t < H; t++) {
      double *Vn = V[H - t - 1];
      for (int p = 0; p <= L; p++) nw[p] = 0;
      for (int p = 0; p <= L; p++) {
        if (p == c || mu[p] == 0) continue;
        int r = p + 1 > L ? L : p + 1, l = p - 1 < 0 ? 0 : p - 1;
        g[p * n + c] += mu[p] * q[p] * (1 - q[p]) * (Vn[r] - Vn[l]);
        nw[r] += mu[p] * q[p];
        nw[l] += mu[p] * (1 - q[p]);
      }
      nw[c] = 0;
      memcpy(mu, nw, sizeof(double) * n);
    }
    for (int p = 0; p <= L; p++) g[p * n + c] *= gwt[c];
  }
  return ret;
}

void setup(int L, double e) {
  gL = L; gH = 2 * L;
  for (int c = 0; c <= L; c++) {
    double w = (c == L ? 1 - e : 0) + (c > 0 ? e / L : 0);
    gwt[c] = w / (L + 1);
  }
}

double ret_only(const double *f) { return ret_grad(f, NULL); }
double ret_and_grad(const double *f, double *g) { return ret_grad(f, g); }

static void logits(int m, const double *W, double *pre, double *f) {
  int L = gL, n = L + 1;
  for (int s = 0; s < n * n; s++) f[s] = 0;
  for (int j = 0; j < m; j++) {
    const double *w = W + 4 * j;
    for (int p = 0; p <= L; p++)
      for (int c = 0; c <= L; c++) {
        double u = w[1] + w[2] * p + w[3] * c;
        pre[j * n * n + p * n + c] = u;
        if (u > 0) f[p * n + c] += w[0] * u;
      }
  }
}

// Simulate one trajectory.  W (m*4) updated in place.  deltas sorted descending is NOT required.
// tau[d] = first k with ret >= 1 - delta[d] (or -1); probe[d] = probe logit then.
// stop early once every delta is hit or the network is train-dead (frozen forever).
// returns number of steps actually taken; *Fout = final failure; *minF = min failure seen.
long simulate(int m, double eta, double *W, long steps, int nd, const double *deltas,
              long *tau, double *probe, double *Fout, double *minF, int *dead) {
  int L = gL, n = L + 1;
  static double pre[MAXM * (MAXL + 1) * (MAXL + 1)];
  double f[(MAXL + 1) * (MAXL + 1)], g[(MAXL + 1) * (MAXL + 1)];
  int pi = (L + 1) / 2, pc = 0;
  for (int d = 0; d < nd; d++) { tau[d] = -1; probe[d] = NAN; }
  *minF = INFINITY; *dead = 0;
  long k;
  double F = 0;
  for (k = 0;; k++) {
    logits(m, W, pre, f);
    double r = ret_grad(f, g);
    F = 1 - r;
    if (F < *minF) *minF = F;
    int all = 1;
    for (int d = 0; d < nd; d++) {
      if (tau[d] < 0 && 1 - deltas[d] <= r) { tau[d] = k; probe[d] = f[pi * n + pc]; }
      if (tau[d] < 0) all = 0;
    }
    if (all || k == steps) break;
    // dead check: every unit closed on every training state with nonzero gradient weight
    int live = 0;
    for (int j = 0; j < m && !live; j++)
      for (int p = 0; p <= L && !live; p++)
        for (int c = 1; c <= L; c++)
          if (p != c && gwt[c] > 0 && pre[j * n * n + p * n + c] > 0) { live = 1; break; }
    if (!live) { *dead = 1; break; }
    for (int j = 0; j < m; j++) {
      double *w = W + 4 * j, da = 0, g0 = 0, g1 = 0, g2 = 0;
      for (int p = 0; p <= L; p++)
        for (int c = 1; c <= L; c++) {
          double u = pre[j * n * n + p * n + c], gg = g[p * n + c];
          if (u > 0) { da += gg * u; g0 += gg; g1 += gg * p; g2 += gg * c; }
        }
      double a = w[0];
      w[0] += eta * da;
      w[1] += eta * a * g0;
      w[2] += eta * a * g1;
      w[3] += eta * a * g2;
    }
  }
  *Fout = F;
  return k;
}

void simulate_batch(int N, int m, double eta, double *W, long steps, int nd, const double *deltas,
                    long *tau, double *probe, double *Fout, double *minF, int *dead, long *ksteps) {
  for (int i = 0; i < N; i++)
    ksteps[i] = simulate(m, eta, W + (long)i * m * 4, steps, nd, deltas, tau + (long)i * nd,
                         probe + (long)i * nd, Fout + i, minF + i, dead + i);
}

// Trace: run exactly `steps` steps (no early stop except all-dead), record W and F at checkpoints
// (sorted ascending), count readout sign flips per unit and the last step each unit had a live gate.
void trace(int m, double eta, double *W, long steps, int ncp, const long *cps, double *Wcp, double *Fcp,
           long *flips, long *lastlive, double *probecp) {
  int L = gL, n = L + 1;
  static double pre[MAXM * (MAXL + 1) * (MAXL + 1)];
  double f[(MAXL + 1) * (MAXL + 1)], g[(MAXL + 1) * (MAXL + 1)];
  int pi = (L + 1) / 2;
  for (int j = 0; j < m; j++) { flips[j] = 0; lastlive[j] = -1; }
  int ci = 0;
  for (long k = 0; k <= steps; k++) {
    logits(m, W, pre, f);
    double r = ret_grad(f, g);
    while (ci < ncp && cps[ci] == k) {
      memcpy(Wcp + (long)ci * m * 4, W, sizeof(double) * m * 4);
      Fcp[ci] = 1 - r; probecp[ci] = f[pi * n]; ci++;
    }
    if (k == steps) break;
    for (int j = 0; j < m; j++) {
      double *w = W + 4 * j, da = 0, g0 = 0, g1 = 0, g2 = 0; int live = 0;
      for (int p = 0; p <= L; p++)
        for (int c = 1; c <= L; c++) {
          double u = pre[j * n * n + p * n + c], gg = g[p * n + c];
          if (u > 0 && p != c && gwt[c] > 0) live = 1;
          if (u > 0) { da += gg * u; g0 += gg; g1 += gg * p; g2 += gg * c; }
        }
      if (live) lastlive[j] = k;
      double a = w[0];
      w[0] += eta * da; w[1] += eta * a * g0; w[2] += eta * a * g1; w[3] += eta * a * g2;
      if ((a > 0 && w[0] <= 0) || (a < 0 && w[0] >= 0)) flips[j]++;
    }
  }
}
