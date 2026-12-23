#!/usr/bin/env python3
"""
Numerical verification suite for MAIS-O75:
Entropic selection between two flat strata on the torus, L(x,y) = sin^2(x) sin^4(y).

Checks:
  1. Part (a): 2D Q1-FEM solution of L_eps u = -1 confirming
     E_{(0,pi/2)}[tau_H] = cos^2(rho)/(2*eps) + O(1) (O(eps) relative error, b = 1),
     plus exit-side probability and Laplace transform check.
  2. Part (b): 2D Q1-FEM generalized eigenvalue solve confirming
     lambda_1(-L_eps) / ((16*sqrt(2)/Gamma(1/4)^3) * eps^(5/4)) -> 1 (a = 5/4, sharp constant),
     lambda_2(-L_eps) / eps -> 1/2 (metastable spectral gap separation),
     and Mellin-Barnes partition function Z_eps = C0*eps^(1/4) + C1*eps^(3/4) + O(eps^(5/4)).
  3. Part (c): Milstein Monte Carlo of the exact time-changed decoupled SDEs across all regimes:
     (i)   Named start (pi/4, pi/2) -> Var((X_inf^(2) - pi/2)/sqrt(eps)) = 3/4;
     (ii)  Interior V-basin (u0=0.5, v0=0.2) -> Sigma_V^2 = 5.371929;
     (iii) Interior H-basin (u0=0.4, v0=0.5) -> Sigma_H^2 = 0.421426;
     (iv)  Macroscopic separatrix crossover u0^2 - v0 = c*sqrt(eps) -> Gaussian P(V)
           and O(eps^(1/4)) crossing-distance law (sqrt(2(-Delta)_+), 2*sqrt(Delta_+));
     (v)   Parabolic corner window u0 = alpha*eps^(1/4), v0 = beta*eps^(1/2)
           -> P(V) = Phi(2(alpha^2-beta)) - Phi(-2(alpha^2+beta)),
           and cell center (pi/2, pi/2) -> H-selection with P(V) ~ sqrt(2/pi)*eps^(1/2)
           and (X_inf^(1) - pi/2)/eps^(1/4) -> Z1 / sqrt(|Z2|).
"""

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
from scipy.special import gamma, erf
from math import log, sqrt, pi, cos, sin


def Phi(x: float) -> float:
    return 0.5 * (1.0 + erf(x / sqrt(2.0)))


def solve_part_a_exit_time(eps: float, rho: float = 0.6, Nx: int = 160, Ny: int = 120) -> float:
    ux = np.linspace(0.0, 1.0, Nx + 1)
    x_nodes = (pi / 2.0) * (ux ** 3)
    y_nodes = np.linspace(rho, pi / 2.0, Ny + 1)
    hx = np.diff(x_nodes)
    hy = np.diff(y_nodes)
    n_x = Nx + 1
    n_y = Ny
    pts = [0.5 * (1.0 - 1.0 / sqrt(3.0)), 0.5 * (1.0 + 1.0 / sqrt(3.0))]
    X0 = x_nodes[:-1, None]
    HX = hx[:, None]
    Y0 = y_nodes[None, :-1]
    HY = hy[None, :]
    K_loc = np.zeros((Nx, Ny, 4, 4))
    f_loc = np.zeros((Nx, Ny, 4))
    for xi in pts:
        for eta in pts:
            X = X0 + xi * HX
            Y = Y0 + eta * HY
            arg = (np.sin(X) ** 2) * (np.sin(Y) ** 4) / eps
            W = np.where(arg < 60.0, np.exp(-np.minimum(arg, 60.0)), 0.0) * (0.25 * HX * HY)
            Ns = [(1.0 - xi) * (1.0 - eta), xi * (1.0 - eta), (1.0 - xi) * eta, xi * eta]
            dNx = [-(1.0 - eta) / HX, (1.0 - eta) / HX, -eta / HX, eta / HX]
            dNy = [-(1.0 - xi) / HY, -xi / HY, (1.0 - xi) / HY, xi / HY]
            for a in range(4):
                f_loc[:, :, a] += W * Ns[a]
                for b in range(4):
                    K_loc[:, :, a, b] += eps * W * (dNx[a] * dNx[b] + dNy[a] * dNy[b])
    I, J = np.meshgrid(np.arange(Nx), np.arange(Ny), indexing="ij")
    node_ids = [
        I * n_y + (J - 1),
        (I + 1) * n_y + (J - 1),
        I * n_y + J,
        (I + 1) * n_y + J,
    ]
    valid = [J > 0, J > 0, np.ones((Nx, Ny), dtype=bool), np.ones((Nx, Ny), dtype=bool)]
    rows, cols, kvals = [], [], []
    N = n_x * n_y
    rhs = np.zeros(N)
    for a in range(4):
        ma = valid[a] & (f_loc[:, :, a] > 0)
        np.add.at(rhs, node_ids[a][ma], f_loc[:, :, a][ma])
        for b in range(4):
            mask = valid[a] & valid[b] & (np.abs(K_loc[:, :, a, b]) > 0)
            rows.append(node_ids[a][mask])
            cols.append(node_ids[b][mask])
            kvals.append(K_loc[:, :, a, b][mask])
    K = sp.coo_matrix((np.concatenate(kvals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, N)).tocsc()
    active = K.diagonal() > 1e-35
    u = np.zeros(N)
    u[active] = spla.spsolve(K[active][:, active], rhs[active])
    return float(u[Ny - 1])


def solve_part_b_eigenvalue(eps: float, bc_y_top: str = "D", bc_x_right: str = "N", Nx: int = 150, Ny: int = 150):
    ux = np.linspace(0.0, 1.0, Nx + 1)
    uy = np.linspace(0.0, 1.0, Ny + 1)
    x_nodes = (pi / 2.0) * (ux ** 3)
    y_nodes = (pi / 2.0) * (uy ** 3)
    hx = np.diff(x_nodes)
    hy = np.diff(y_nodes)
    n_x = Nx if bc_x_right == "D" else Nx + 1
    n_y = Ny if bc_y_top == "D" else Ny + 1
    pts = [0.5 * (1.0 - 1.0 / sqrt(3.0)), 0.5 * (1.0 + 1.0 / sqrt(3.0))]
    X0 = x_nodes[:-1, None]
    HX = hx[:, None]
    Y0 = y_nodes[None, :-1]
    HY = hy[None, :]
    K_loc = np.zeros((Nx, Ny, 4, 4))
    M_loc = np.zeros((Nx, Ny, 4, 4))
    for xi in pts:
        for eta in pts:
            X = X0 + xi * HX
            Y = Y0 + eta * HY
            arg = (np.sin(X) ** 2) * (np.sin(Y) ** 4) / eps
            W = np.where(arg < 60.0, np.exp(-np.minimum(arg, 60.0)), 0.0) * (0.25 * HX * HY)
            Ns = [(1.0 - xi) * (1.0 - eta), xi * (1.0 - eta), (1.0 - xi) * eta, xi * eta]
            dNx = [-(1.0 - eta) / HX, (1.0 - eta) / HX, -eta / HX, eta / HX]
            dNy = [-(1.0 - xi) / HY, -xi / HY, (1.0 - xi) / HY, xi / HY]
            for a in range(4):
                for b in range(4):
                    M_loc[:, :, a, b] += W * (Ns[a] * Ns[b])
                    K_loc[:, :, a, b] += eps * W * (dNx[a] * dNx[b] + dNy[a] * dNy[b])
    I, J = np.meshgrid(np.arange(Nx), np.arange(Ny), indexing="ij")
    node_ids = [
        I * n_y + J,
        (I + 1) * n_y + J,
        I * n_y + (J + 1),
        (I + 1) * n_y + (J + 1),
    ]
    valid = [
        np.ones((Nx, Ny), dtype=bool),
        (I + 1) < n_x,
        (J + 1) < n_y,
        ((I + 1) < n_x) & ((J + 1) < n_y),
    ]
    rows, cols, kvals, mvals = [], [], [], []
    for a in range(4):
        for b in range(4):
            mask = valid[a] & valid[b] & (M_loc[:, :, a, b] > 0)
            rows.append(node_ids[a][mask])
            cols.append(node_ids[b][mask])
            kvals.append(K_loc[:, :, a, b][mask])
            mvals.append(M_loc[:, :, a, b][mask])
    N = n_x * n_y
    K = sp.coo_matrix((np.concatenate(kvals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, N)).tocsc()
    M = sp.coo_matrix((np.concatenate(mvals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, N)).tocsc()
    active = M.diagonal() > 1e-30
    vals, _ = spla.eigsh(K[active][:, active], k=2, M=M[active][:, active], sigma=0.0, which="LM")
    return np.sort(vals)


def sim_decoupled_milstein(u0: float, v0: float, eps: float, n_paths: int = 40000, dt: float = 5e-4, seed: int = 12345):
    rng = np.random.default_rng(seed)
    u = np.full(n_paths, u0, dtype=np.float64)
    v = np.full(n_paths, v0, dtype=np.float64)
    alive = np.ones(n_paths, dtype=bool)
    hit_V = np.zeros(n_paths, dtype=bool)
    u_end = np.zeros(n_paths)
    v_end = np.zeros(n_paths)
    sq = sqrt(eps * dt)
    drift_u = (1.0 - 0.5 * eps) * dt
    drift_v = (2.0 - 0.5 * eps) * dt
    step = 0
    while np.any(alive):
        idx = np.where(alive)[0]
        m = len(idx)
        uu = u[idx]
        vv = v[idx]
        dW1 = rng.standard_normal(m)
        dW2 = rng.standard_normal(m)
        su = np.sqrt(np.maximum(0.0, 1.0 - uu * uu))
        sv = np.sqrt(np.maximum(0.0, 1.0 - vv * vv))
        un = uu + drift_u * uu - sq * su * dW1 - 0.5 * eps * dt * uu * (dW1 * dW1 - 1.0)
        vn = vv + drift_v * vv - sq * sv * dW2 - 0.5 * eps * dt * vv * (dW2 * dW2 - 1.0)
        u_hit = np.abs(un) >= 1.0
        v_hit = np.abs(vn) >= 1.0
        done = u_hit | v_hit
        if np.any(done):
            d_idx = idx[done]
            uh = u_hit[done]
            vh = v_hit[done]
            both = uh & vh
            is_V = uh.copy()
            if np.any(both):
                fu = (1.0 - np.abs(uu[done][both])) / np.maximum(1e-15, np.abs(un[done][both]) - np.abs(uu[done][both]))
                fv = (1.0 - np.abs(vv[done][both])) / np.maximum(1e-15, np.abs(vn[done][both]) - np.abs(vv[done][both]))
                is_V[both] = fu <= fv
            hit_V[d_idx] = is_V
            u_end[d_idx] = np.clip(un[done], -1.0, 1.0)
            v_end[d_idx] = np.clip(vn[done], -1.0, 1.0)
            alive[d_idx] = False
        u[idx[~done]] = un[~done]
        v[idx[~done]] = vn[~done]
        step += 1
        if step > 100000:
            raise RuntimeError("Exceeded max steps in Milstein simulation")
    return hit_V, u_end, v_end


def main():
    print("=== 1. PART (a): Exit Time E_{(0,pi/2)}[tau_H] (rho = 0.6) ===")
    rho = 0.6
    lead = cos(rho) ** 2 / 2.0
    for eps in [1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 1e-5]:
        val = solve_part_a_exit_time(eps, rho=rho)
        diff = val - lead / eps
        print(f"  eps={eps:8.1e}: E[tau_H]={val:11.4f}, cos^2(rho)/(2*eps)={lead/eps:11.4f}, diff={diff:+.4f}, rel={val*eps/lead - 1:+.5e}")

    print("\n=== 2. PART (b): Sharp Spectral Gap & Partition Function ===")
    C_star = 16.0 * sqrt(2.0) / (gamma(0.25) ** 3)
    C0 = sqrt(2.0) * (gamma(0.25) ** 3) / sqrt(pi)
    C1 = -4.0 * sqrt(pi) * (gamma(0.75) ** 2) / gamma(0.25)
    print(f"  Exact C_* = 16*sqrt(2)/Gamma(1/4)^3 = {C_star:.8f}")
    print(f"  Exact Z_eps leading C0 = {C0:.8f}, subleading C1 = {C1:.8f}, C1/C0 = {C1/C0:.8f}")
    for eps in [1e-3, 1e-4, 1e-5, 1e-6]:
        v1 = solve_part_b_eigenvalue(eps, bc_y_top="D", bc_x_right="N")
        v2 = solve_part_b_eigenvalue(eps, bc_y_top="N", bc_x_right="D")
        print(f"  eps={eps:.0e}: lam1/(C_* eps^(5/4))={v1[0]/(C_star * eps**1.25):.6f}, odd-x lam2/eps={v2[0]/eps:.6f} (pred 0.500000)")

    M_quad = 2000
    th = (np.arange(M_quad) + 0.5) * (pi / (2.0 * M_quad))
    s2 = np.sin(th) ** 2
    s4 = np.sin(th) ** 4
    for eps in [1e-2, 1e-3, 1e-4]:
        Z_num = 16.0 * (pi / (2.0 * M_quad)) ** 2 * np.exp(-np.outer(s2, s4) / eps).sum()
        sub = (Z_num / (C0 * eps ** 0.25) - 1.0) / sqrt(eps)
        print(f"  Z_eps quad eps={eps:.0e}: Z={Z_num:.8f}, (Z/(C0 eps^(1/4)) - 1)/sqrt(eps) = {sub:.6f} (pred {C1/C0:.6f})")

    print("\n=== 3. PART (c): Uniform Degenerate-Noise Hitting Laws ===")
    eps = 1e-4
    # (i) Named start (pi/4, pi/2)
    hit_V, ue, ve = sim_decoupled_milstein(1.0 / sqrt(2.0), 0.0, eps, n_paths=40000, dt=5e-4, seed=101)
    y_end = np.arccos(ve)
    print(f"  (i)   Named start (pi/4, pi/2): P(V)={hit_V.mean():.5f}, Var((y-pi/2)/sqrt(eps))={np.var((y_end - pi/2)/sqrt(eps)):.4f} (pred 0.7500)")

    # (ii) Interior V-basin
    hit_V, ue, ve = sim_decoupled_milstein(0.5, 0.2, eps, n_paths=40000, dt=5e-4, seed=102)
    v_star = 0.2 / 0.25
    pred_V = (1.0 - 0.5 ** 4) / (4.0 * 0.5 ** 4) + 2.0 * v_star ** 2 * (1.0 - 0.25) / 0.25 + 5.0 * v_star ** 2 * log(0.5)
    print(f"  (ii)  Interior V (0.5, 0.2):    P(V)={hit_V.mean():.5f}, Var((v-v*)/sqrt(eps))={np.var((ve - v_star)/sqrt(eps)):.4f} (pred {pred_V:.4f})")

    # (iii) Interior H-basin
    hit_V, ue, ve = sim_decoupled_milstein(0.4, 0.5, eps, n_paths=40000, dt=5e-4, seed=103)
    u_star = 0.4 / sqrt(0.5)
    pred_H = (1.0 - 0.5) / (2.0 * 0.5) + u_star ** 2 * (1.0 - 0.25) / (16.0 * 0.25) + (5.0 / 8.0) * u_star ** 2 * log(0.5)
    print(f"  (iii) Interior H (0.4, 0.5):    P(H)={(~hit_V).mean():.5f}, Var((u-u*)/sqrt(eps))={np.var((ue - u_star)/sqrt(eps)):.4f} (pred {pred_H:.4f})")

    # (iv) Macroscopic separatrix crossover + eps^(1/4) corner-distance law
    u0_s, vs_s = 0.6, 0.36
    tau1_sq = (1.0 - u0_s ** 2) / (2.0 * u0_s ** 2) + log(u0_s)
    tau2_sq = (1.0 - vs_s ** 2) / (16.0 * vs_s ** 2) + (1.0 / 8.0) * log(vs_s)
    sigma_tau = sqrt(tau1_sq + tau2_sq)
    denom = 2.0 * vs_s * sigma_tau
    for idx_c, c in enumerate([-1.0, 0.0, 0.5, 1.0]):
        v0 = vs_s - c * sqrt(eps)
        hit_V, ue, ve = sim_decoupled_milstein(u0_s, v0, eps, n_paths=40000, dt=4e-4, seed=200 + idx_c)
        print(f"  (iv)  Separatrix c={c:+.1f}:        P(V)={hit_V.mean():.4f} (pred {Phi(c / denom):.4f})")
        if c == 0.0:
            # Check eps^(1/4) corner-distance conditional means on V (2*sqrt(Delta_+)) and H (sqrt(2*(-Delta)_+))
            # For Z ~ N(0, sigma_tau^2), E[sqrt(|Z|) | Z > 0] = sqrt(sigma_tau) * 2^(1/4) * Gamma(3/4) / sqrt(pi)
            mean_sqrt_halfnorm = sqrt(sigma_tau) * (2.0 ** 0.25) * gamma(0.75) / sqrt(pi)
            y_on_V = np.arccos(ve[hit_V]) / (eps ** 0.25)
            x_on_H = np.arccos(ue[~hit_V]) / (eps ** 0.25)
            print(f"        Corner scale at c=0: E[y_inf/eps^(1/4)|V]={y_on_V.mean():.4f} (pred {2.0*mean_sqrt_halfnorm:.4f}), "
                  f"E[x_inf/eps^(1/4)|H]={x_on_H.mean():.4f} (pred {sqrt(2.0)*mean_sqrt_halfnorm:.4f}), "
                  f"ratio={y_on_V.mean()/x_on_H.mean():.4f} (pred sqrt(2)={sqrt(2.0):.4f})")

    # (v) Parabolic corner window & cell center
    rng_ref = np.random.default_rng(999)
    Z1 = rng_ref.standard_normal(400000)
    Z2 = rng_ref.standard_normal(400000)
    ref_center = np.abs(Z1) / np.sqrt(np.abs(Z2))
    for idx_p, (alpha, beta) in enumerate([(0.0, 0.0), (0.5, 0.0), (0.8, 0.3), (1.0, 0.5), (0.5, -0.2)]):
        u0 = alpha * (eps ** 0.25)
        v0 = beta * (eps ** 0.5)
        hit_V, ue, ve = sim_decoupled_milstein(u0, v0, eps, n_paths=40000, dt=8e-4, seed=300 + idx_p)
        pred = Phi(2.0 * (alpha ** 2 - beta)) - Phi(-2.0 * (alpha ** 2 + beta))
        print(f"  (v)   Corner (a={alpha:.1f}, b={beta:+.1f}):   P(V)={hit_V.mean():.4f} (pred {pred:.4f})")
        if alpha == 0.0 and beta == 0.0:
            x_sc = np.abs(np.arccos(ue[~hit_V]) - pi / 2.0) / (eps ** 0.25)
            qs = [0.25, 0.5, 0.75, 0.9]
            print(f"        Cell center P(V)={hit_V.mean():.5f} (pred sqrt(2/pi)*eps^(1/2)={sqrt(2.0/pi)*sqrt(eps):.5f})")
            print(f"        Quantiles |X1-pi/2|/eps^(1/4): {np.round(np.quantile(x_sc, qs), 4)} vs |Z1|/sqrt(|Z2|): {np.round(np.quantile(ref_center, qs), 4)}")


if __name__ == "__main__":
    main()
