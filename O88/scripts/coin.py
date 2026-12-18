"""Reference simulator of the MAIS-O88 coin-line model (the definitions formalised in MAIS/O88/CoinSign.lean).

Net m : Fin m x Fin 4 -> R.  Coordinate (j,0) is the readout a_j, (j,1..3) the hidden weights on
input (1, p, c).  logit f(p,c) = sum_j a_j * max(0, w_j1 + w_j2 p + w_j3 c).
hit: absorbing walk on {0..L}, right w.p. sigmoid(f(p,c)) (capped at L), left otherwise (floored at 0),
H = 2L moves.  ret = (1/(L+1)) sum_{p,c} wt(c) hit_H(p,c), wt(c) = [c=L](1-e) + [c>0] e/L.
step: exact gradient ascent with the ReLU derivative 0 at 0.  Probe: f((L+1)//2, 0).

Everything is vectorised over a batch of initialisations (axis 0).  float64 throughout.
"""
import numpy as np


class Coin:
    def __init__(self, L, e):
        self.L, self.e = L, float(e)
        P = np.arange(L + 1)
        self.pp, self.cc = np.meshgrid(P, P, indexing="ij")  # [p, c]
        wt = np.where(P == L, 1 - self.e, 0.0) + np.where(P > 0, self.e / L, 0.0)
        self.wt = wt / (L + 1)  # weight of (start p, coin c) is wt[c] (start uniform)
        self.X = np.stack([np.ones_like(self.pp), self.pp, self.cc], -1).astype(float)  # [p,c,3]
        self.H = 2 * L
        self.right = np.minimum(P + 1, L)
        self.left = np.maximum(P - 1, 0)
        self.absorb = (self.pp == self.cc)
        self.probe = ((L + 1) // 2, 0)

    # ---------- network ----------
    def pre(self, W):
        # W: [N, m, 4] ; returns [N, m, p, c]
        return (W[:, :, 1, None, None] + W[:, :, 2, None, None] * self.pp
                + W[:, :, 3, None, None] * self.cc)

    def logits(self, W):
        pre = self.pre(W)
        return np.einsum("nm,nmpc->npc", W[:, :, 0], np.maximum(pre, 0.0)), pre

    # ---------- return and its logit gradient ----------
    def ret_grad(self, f, need_grad=True):
        """f: [N, p, c].  Returns ret [N] and d ret / d f [N, p, c]."""
        L, H = self.L, self.H
        q = 1.0 / (1.0 + np.exp(-f))
        notabs = ~self.absorb
        # value functions V_k(p,c) = hit_k(p,c)
        V = np.empty((H + 1,) + f.shape)
        V[0] = self.absorb.astype(float)
        for k in range(1, H + 1):
            Vk = q * V[k - 1][:, self.right, :] + (1 - q) * V[k - 1][:, self.left, :]
            V[k] = np.where(self.absorb, 1.0, Vk)
        ret = np.einsum("npc,c->n", V[H], self.wt)
        if not need_grad:
            return ret, None
        # occupancy of non-absorbed mass; start mass 1 at every p (weights applied at the end)
        mu = np.broadcast_to(notabs.astype(float), f.shape).copy()
        g = np.zeros_like(f)
        qq = q * (1 - q)
        for t in range(H):
            Vn = V[H - t - 1]
            adv = Vn[:, self.right, :] - Vn[:, self.left, :]
            g += mu * qq * adv
            # propagate
            new = np.zeros_like(mu)
            mr = mu * q
            ml = mu * (1 - q)
            for p in range(L + 1):
                new[:, self.right[p], :] += mr[:, p, :]
                new[:, self.left[p], :] += ml[:, p, :]
            new[:, self.absorb] = 0.0
            mu = new
        g *= self.wt[None, None, :]
        return ret, g

    def step(self, W, eta, f=None, pre=None, g=None):
        if f is None:
            f, pre = self.logits(W)
        if g is None:
            _, g = self.ret_grad(f)
        relu = np.maximum(pre, 0.0)
        act = (pre > 0).astype(float)
        da = np.einsum("npc,nmpc->nm", g, relu)
        gx = np.einsum("npc,nmpc,pci->nmi", g, act, self.X)  # sum_x g_x 1[pre>0] x
        Wn = W.copy()
        Wn[:, :, 0] += eta * da
        Wn[:, :, 1:] += eta * W[:, :, 0, None] * gx
        return Wn

    def fair_failure(self):
        r, _ = self.ret_grad(np.zeros((1, self.L + 1, self.L + 1)), need_grad=False)
        return 1 - r[0]

