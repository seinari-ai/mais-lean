/*
 * High-precision float64 full-batch Adam and RK4 gradient-flow engine
 * for the MAIS-O61 finite-group representation selection pilot.
 *
 * Implements exact cross-entropy + L2 weight decay over the full
 * multiplication table of C5 or S3, with quadratic (x^2) or ReLU
 * (ReLU'(0) = 0) activation, tracking both strict and clamped
 * relative-change stopping criteria in parallel across runs.
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>

#define MAX_G 6
#define MAX_M 16
#define MAX_D (3 * MAX_M * MAX_G)

static inline double eval_loss_and_grad(
    const double *theta,
    double *grad,
    int G,
    int m,
    int act_type, /* 0 = quadratic, 1 = relu */
    double wd,
    const int *table
) {
    const double *u = theta;
    const double *v = theta + m * G;
    const double *w = theta + 2 * m * G;

    double *gu = grad;
    double *gv = grad + m * G;
    double *gw = grad + 2 * m * G;
    int D = 3 * m * G;

    for (int idx = 0; idx < D; ++idx) {
        grad[idx] = 0.0;
    }

    double pre[MAX_M];
    double hid[MAX_M];
    double logits[MAX_G];
    double probs[MAX_G];
    double ce_sum = 0.0;
    double inv_G2 = 1.0 / (double)(G * G);

    for (int a = 0; a < G; ++a) {
        for (int b = 0; b < G; ++b) {
            int target = table[a * G + b];
            for (int i = 0; i < m; ++i) {
                double p = u[i * G + a] + v[i * G + b];
                pre[i] = p;
                if (act_type == 0) {
                    hid[i] = p * p;
                } else {
                    hid[i] = (p > 0.0) ? p : 0.0;
                }
            }

            double max_l = -1e300;
            for (int c = 0; c < G; ++c) {
                double s = 0.0;
                for (int i = 0; i < m; ++i) {
                    s += hid[i] * w[i * G + c];
                }
                logits[c] = s;
                if (s > max_l) max_l = s;
            }

            double sum_exp = 0.0;
            for (int c = 0; c < G; ++c) {
                double e = exp(logits[c] - max_l);
                probs[c] = e;
                sum_exp += e;
            }
            ce_sum += (log(sum_exp) + max_l - logits[target]);

            double inv_sum = 1.0 / sum_exp;
            for (int c = 0; c < G; ++c) {
                double res = (probs[c] * inv_sum - (c == target ? 1.0 : 0.0)) * inv_G2;
                probs[c] = res;
            }

            for (int i = 0; i < m; ++i) {
                double h = hid[i];
                double gh = 0.0;
                const double *wi = w + i * G;
                double *gwi = gw + i * G;
                for (int c = 0; c < G; ++c) {
                    double r = probs[c];
                    gwi[c] += h * r;
                    gh += r * wi[c];
                }
                double dact;
                if (act_type == 0) {
                    dact = 2.0 * pre[i];
                } else {
                    dact = (pre[i] > 0.0) ? 1.0 : 0.0;
                }
                double gz = gh * dact;
                gu[i * G + a] += gz;
                gv[i * G + b] += gz;
            }
        }
    }

    double sq_norm = 0.0;
    for (int idx = 0; idx < D; ++idx) {
        double t = theta[idx];
        sq_norm += t * t;
        grad[idx] += 2.0 * wd * t;
    }

    return ce_sum * inv_G2 + wd * sq_norm;
}

static inline double eval_loss_only(
    const double *theta,
    int G,
    int m,
    int act_type,
    double wd,
    const int *table
) {
    const double *u = theta;
    const double *v = theta + m * G;
    const double *w = theta + 2 * m * G;
    int D = 3 * m * G;

    double hid[MAX_M];
    double logits[MAX_G];
    double ce_sum = 0.0;

    for (int a = 0; a < G; ++a) {
        for (int b = 0; b < G; ++b) {
            int target = table[a * G + b];
            for (int i = 0; i < m; ++i) {
                double p = u[i * G + a] + v[i * G + b];
                hid[i] = (act_type == 0) ? (p * p) : ((p > 0.0) ? p : 0.0);
            }
            double max_l = -1e300;
            for (int c = 0; c < G; ++c) {
                double s = 0.0;
                for (int i = 0; i < m; ++i) {
                    s += hid[i] * w[i * G + c];
                }
                logits[c] = s;
                if (s > max_l) max_l = s;
            }
            double sum_exp = 0.0;
            for (int c = 0; c < G; ++c) {
                sum_exp += exp(logits[c] - max_l);
            }
            ce_sum += (log(sum_exp) + max_l - logits[target]);
        }
    }

    double sq_norm = 0.0;
    for (int idx = 0; idx < D; ++idx) {
        sq_norm += theta[idx] * theta[idx];
    }
    return ce_sum / (double)(G * G) + wd * sq_norm;
}

/*
 * Batch Adam runner.
 * For each run r in 0..n_runs-1:
 *   init_theta[r*D .. (r+1)*D-1] is copied and trained for up to max_steps.
 *   Records BOTH strict relative stopping and clamped relative stopping.
 *   out_theta_strict  holds the checkpoint at strict stopping (or max_steps).
 *   out_theta_clamped holds the checkpoint at clamped stopping (or max_steps).
 *   out_stop_strict[r], out_stop_clamped[r] hold stopping step (0 if nonconvergent).
 *   out_final_gnorm_strict[r], out_final_loss_strict[r] hold final ||grad||_2 and loss.
 *   If force_full_steps != 0, does not early-exit (used for exact replay at a fixed step).
 */
void run_adam_batch(
    int n_runs,
    int G,
    int m,
    int act_type,
    const double *wds,
    const int *table,
    const double *init_theta,
    int max_steps,
    double lr,
    double beta1,
    double beta2,
    double eps,
    double rel_tol,
    int stable_req,
    int force_full_steps,
    double *out_theta_strict,
    double *out_theta_clamped,
    int32_t *out_stop_strict,
    int32_t *out_stop_clamped,
    double *out_final_loss_strict,
    double *out_final_gnorm_strict,
    double *out_last_rel_loss_strict,
    double *out_last_rel_param_strict
) {
    int D = 3 * m * G;

    #pragma omp parallel for schedule(dynamic, 4)
    for (int r = 0; r < n_runs; ++r) {
        double theta[MAX_D];
        double m1[MAX_D];
        double m2[MAX_D];
        double grad[MAX_D];
        double updated[MAX_D];

        memcpy(theta, init_theta + (size_t)r * D, (size_t)D * sizeof(double));
        memset(m1, 0, (size_t)D * sizeof(double));
        memset(m2, 0, (size_t)D * sizeof(double));

        double wd = wds[r];
        int stable_strict = 0;
        int stable_clamped = 0;
        int stop_strict = 0;
        int stop_clamped = 0;

        double b1_pow = 1.0;
        double b2_pow = 1.0;
        double last_rl = 0.0;
        double last_rp = 0.0;

        for (int step = 1; step <= max_steps; ++step) {
            double loss = eval_loss_and_grad(theta, grad, G, m, act_type, wd, table);

            b1_pow *= beta1;
            b2_pow *= beta2;
            double inv_b1 = 1.0 / (1.0 - b1_pow);
            double inv_b2 = 1.0 / (1.0 - b2_pow);

            double diff_sq = 0.0;
            double prev_sq = 0.0;
            for (int idx = 0; idx < D; ++idx) {
                double g = grad[idx];
                double f = beta1 * m1[idx] + (1.0 - beta1) * g;
                double s = beta2 * m2[idx] + (1.0 - beta2) * g * g;
                m1[idx] = f;
                m2[idx] = s;
                double m_hat = f * inv_b1;
                double v_hat = s * inv_b2;
                double delta = lr * m_hat / (sqrt(v_hat) + eps);
                double prev = theta[idx];
                double nxt = prev - delta;
                updated[idx] = nxt;
                diff_sq += delta * delta;
                prev_sq += prev * prev;
            }

            double new_loss = eval_loss_only(updated, G, m, act_type, wd, table);
            double dloss = fabs(new_loss - loss);
            double dparam = sqrt(diff_sq);
            double pnorm = sqrt(prev_sq);
            double aloss = fabs(loss);

            double rl_strict = (aloss > 0.0) ? (dloss / aloss) : ((dloss == 0.0) ? 0.0 : 1e300);
            double rp_strict = (pnorm > 0.0) ? (dparam / pnorm) : ((dparam == 0.0) ? 0.0 : 1e300);

            double rl_clamped = dloss / (aloss > 1.0 ? aloss : 1.0);
            double rp_clamped = dparam / (pnorm > 1.0 ? pnorm : 1.0);

            memcpy(theta, updated, (size_t)D * sizeof(double));
            last_rl = rl_strict;
            last_rp = rp_strict;

            if (!force_full_steps) {
                if (stop_clamped == 0) {
                    if (rl_clamped < rel_tol && rp_clamped < rel_tol) {
                        stable_clamped++;
                        if (stable_clamped >= stable_req) {
                            stop_clamped = step;
                            memcpy(out_theta_clamped + (size_t)r * D, theta, (size_t)D * sizeof(double));
                        }
                    } else {
                        stable_clamped = 0;
                    }
                }
                if (stop_strict == 0) {
                    if (rl_strict < rel_tol && rp_strict < rel_tol) {
                        stable_strict++;
                        if (stable_strict >= stable_req) {
                            stop_strict = step;
                            memcpy(out_theta_strict + (size_t)r * D, theta, (size_t)D * sizeof(double));
                        }
                    } else {
                        stable_strict = 0;
                    }
                }
                if (stop_strict > 0 && stop_clamped > 0) {
                    break;
                }
            }
        }

        if (stop_strict == 0) {
            memcpy(out_theta_strict + (size_t)r * D, theta, (size_t)D * sizeof(double));
        }
        if (stop_clamped == 0) {
            memcpy(out_theta_clamped + (size_t)r * D, theta, (size_t)D * sizeof(double));
        }

        double fl = eval_loss_and_grad(out_theta_strict + (size_t)r * D, grad, G, m, act_type, wd, table);
        double gsq = 0.0;
        for (int idx = 0; idx < D; ++idx) gsq += grad[idx] * grad[idx];

        out_stop_strict[r] = stop_strict;
        out_stop_clamped[r] = stop_clamped;
        out_final_loss_strict[r] = fl;
        out_final_gnorm_strict[r] = sqrt(gsq);
        out_last_rel_loss_strict[r] = last_rl;
        out_last_rel_param_strict[r] = last_rp;
    }
}

/*
 * Batch adaptive-step RK4 gradient flow runner (d theta / dt = -grad L_wd(theta)).
 * Used to compare discrete Adam against continuous-time gradient flow on C5 width 2.
 */
void run_gf_rk4_batch(
    int n_runs,
    int G,
    int m,
    int act_type,
    const double *wds,
    const int *table,
    const double *init_theta,
    double t_max,
    double dt_init,
    int max_steps,
    double *out_theta,
    double *out_final_t,
    double *out_final_loss
) {
    int D = 3 * m * G;

    #pragma omp parallel for schedule(dynamic, 4)
    for (int r = 0; r < n_runs; ++r) {
        double y[MAX_D], k1[MAX_D], k2[MAX_D], k3[MAX_D], k4[MAX_D], tmp[MAX_D];
        memcpy(y, init_theta + (size_t)r * D, (size_t)D * sizeof(double));
        double wd = wds[r];
        double t = 0.0;
        double dt = dt_init;

        for (int step = 0; step < max_steps && t < t_max; ++step) {
            if (t + dt > t_max) dt = t_max - t;
            double l0 = eval_loss_and_grad(y, k1, G, m, act_type, wd, table);

            double gnorm = 0.0;
            for (int i = 0; i < D; ++i) gnorm += k1[i] * k1[i];
            gnorm = sqrt(gnorm);
            if (gnorm < 1e-12) break;

            /* Cap per-step displacement for RK4 stability */
            double step_dt = dt;
            if (step_dt * gnorm > 0.05) step_dt = 0.05 / gnorm;

            for (int i = 0; i < D; ++i) tmp[i] = y[i] - 0.5 * step_dt * k1[i];
            eval_loss_and_grad(tmp, k2, G, m, act_type, wd, table);

            for (int i = 0; i < D; ++i) tmp[i] = y[i] - 0.5 * step_dt * k2[i];
            eval_loss_and_grad(tmp, k3, G, m, act_type, wd, table);

            for (int i = 0; i < D; ++i) tmp[i] = y[i] - step_dt * k3[i];
            eval_loss_and_grad(tmp, k4, G, m, act_type, wd, table);

            for (int i = 0; i < D; ++i) {
                tmp[i] = y[i] - (step_dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
            }
            double l1 = eval_loss_only(tmp, G, m, act_type, wd, table);
            if (isfinite(l1) && l1 <= l0 + 1e-12) {
                memcpy(y, tmp, (size_t)D * sizeof(double));
                t += step_dt;
                if (step_dt == dt && dt < 1.0) dt *= 1.05;
            } else {
                dt = step_dt * 0.5;
                if (dt < 1e-10) break;
            }
        }

        memcpy(out_theta + (size_t)r * D, y, (size_t)D * sizeof(double));
        out_final_t[r] = t;
        out_final_loss[r] = eval_loss_only(y, G, m, act_type, wd, table);
    }
}

void eval_loss_grad_single(
    const double *theta,
    double *grad,
    int G,
    int m,
    int act_type,
    double wd,
    const int *table,
    double *out_loss
) {
    *out_loss = eval_loss_and_grad(theta, grad, G, m, act_type, wd, table);
}
