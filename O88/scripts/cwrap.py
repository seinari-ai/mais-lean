import ctypes, numpy as np, os, subprocess
_here = os.path.dirname(os.path.abspath(__file__))
_so = os.path.join(_here, "libcoin.so")
if not os.path.exists(_so):  # build the C implementation on first use (needs gcc)
    subprocess.check_call(["gcc", "-O3", "-march=native", "-shared", "-fPIC", "-o", _so,
                           os.path.join(_here, "coinc.c"), "-lm"])
_lib = ctypes.CDLL(_so)
D = ctypes.POINTER(ctypes.c_double); Lp = ctypes.POINTER(ctypes.c_long); Ip = ctypes.POINTER(ctypes.c_int)
_lib.setup.argtypes = [ctypes.c_int, ctypes.c_double]
_lib.ret_and_grad.argtypes = [D, D]; _lib.ret_and_grad.restype = ctypes.c_double
_lib.simulate_batch.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_double, D, ctypes.c_long, ctypes.c_int, D, Lp, D, D, D, Ip, Lp]
def p(a, t=D): return a.ctypes.data_as(t)
def ret_grad(L, e, f):
    _lib.setup(L, e); f = np.ascontiguousarray(f, float); g = np.zeros_like(f)
    r = _lib.ret_and_grad(p(f), p(g)); return r, g
def simulate(L, e, m, eta, W0, steps, deltas):
    _lib.setup(L, float(e))
    W = np.ascontiguousarray(W0, float).copy(); N = W.shape[0]
    deltas = np.ascontiguousarray(deltas, float); nd = len(deltas)
    tau = np.zeros((N, nd), np.int64); probe = np.zeros((N, nd)); F = np.zeros(N); minF = np.zeros(N)
    dead = np.zeros(N, np.int32); ks = np.zeros(N, np.int64)
    _lib.simulate_batch(N, m, float(eta), p(W), steps, nd, p(deltas), p(tau, Lp), p(probe), p(F), p(minF), p(dead, Ip), p(ks, Lp))
    return dict(W=W, tau=tau, probe=probe, F=F, minF=minF, dead=dead.astype(bool), steps=ks)
_lib.trace.argtypes = [ctypes.c_int, ctypes.c_double, D, ctypes.c_long, ctypes.c_int, Lp, D, D, Lp, Lp, D]
def trace(L, e, m, eta, W0, steps, cps):
    _lib.setup(L, float(e)); W = np.ascontiguousarray(W0, float).copy().reshape(m, 4)
    cps = np.ascontiguousarray(sorted(cps), np.int64); nc = len(cps)
    Wcp = np.zeros((nc, m, 4)); Fcp = np.zeros(nc); pr = np.zeros(nc)
    fl = np.zeros(m, np.int64); ll = np.zeros(m, np.int64)
    _lib.trace(m, float(eta), p(W), steps, nc, p(cps, Lp), p(Wcp), p(Fcp), p(fl, Lp), p(ll, Lp), p(pr))
    return dict(W=W, Wcp=Wcp, F=Fcp, probe=pr, flips=fl, lastlive=ll, cps=cps)
