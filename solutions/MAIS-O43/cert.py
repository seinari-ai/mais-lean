# *Prepared by Seinari's AI-assisted research group (Talya and Sara).*
from pathlib import Path
import hashlib
import json
import math
from collections import Counter
from fractions import Fraction
import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O: certificate checks use assertions.")

base = Path(__file__).parent


def s(*k):
    return np.random.default_rng(np.random.SeedSequence(20260805, spawn_key=k))


Q = 10**32
Hscale = 10**12


def normal_rows(A):
    def normalize(row):
        den = max(v.as_integer_ratio()[1] for v in row)
        n = [a * (den // b) for a, b in map(float.as_integer_ratio, row.tolist())]
        sq = sum(i * i for i in n)
        return [(1 if i >= 0 else -1) * math.isqrt((i * Q) ** 2 // sq) for i in n]

    return np.array([normalize(r) for r in A], dtype=object)


raw = s(0).standard_normal((64, 256))
P = normal_rows(raw.T)
pairs = s(1).permutation(256).reshape(-1, 2)
manifest = json.loads(Path("data/seed_and_dataset_manifest.json").read_text())
phi = np.load("samples/phi.npy")
assert manifest["master_seed"] == 20260805
assert np.array_equal(pairs.ravel(), np.load("samples/permutation.npy"))
assert np.max(abs(phi.T - (P / Q).astype(float))) < 1e-14
for key, a in [("phi", phi), ("permutation", pairs.ravel())]:
    assert hashlib.sha256(a).hexdigest() == manifest[key + "_sha256"]
assert len(manifest["datasets"]) == 11
for g, d in enumerate(manifest["datasets"]):
    assert d["gamma_tenths"] == g and d["q_nested"] == 128 * g // 10
    for kind, n in [("train", 262144), ("eval", 65536)]:
        digest = hashlib.sha256()
        count = 0
        for path in d[kind + "_files"]:
            a = np.load(path, mmap_mode="r")
            assert a.dtype == np.dtype("<f8") and a.shape == (len(a), 64)
            count += len(a)
            digest.update(a)
        assert count == n and digest.hexdigest() == d[kind + "_sha256"]
print("Samples: 22 matrices, Phi and permutation verified.", flush=True)

# A reconstruction witness for the true dictionary. Floating point proposes T,b;
# the following integer tests bound the errors, independently of how they were found.
t = np.linalg.pinv(phi)
b = np.ones(256)
for _ in range(20):
    v = np.maximum(1, b)
    b = v - t @ (phi @ v)
scale = 10**6
T = np.rint(scale * t).astype("int64").astype(object)
b = np.rint(scale * b).astype("int64").astype(object)
assert (
    abs(T).sum(1).max() * 10 < 24 * scale
    and b.min() * 10 > 8 * scale
    and b.max() < 6 * scale
)
assert (
    abs(P.T @ T - np.eye(64, dtype=object) * Q * scale).sum(1).max() * 10000 < Q * scale
)
assert abs(P.T @ b).max() * 10000 < Q * scale
print("True dictionary: right inverse and positive null vector certified.", flush=True)

# Exact dyadic screen. Integer sums of products below 2^53 are exact in binary64.
R = 2**26
F = np.asarray(P * R // Q, dtype=np.float64) / R
corr = F @ F.T
np.fill_diagonal(corr, 0)
assert abs(corr).max() < 0.5499
C = json.loads(Path("data/canonical_fullbatch_cells.json").read_text())
assert len(C) == len({(c["gamma_tenths"], c["M"], c["lam_idx"]) for c in C}) == 165
wit = json.loads((base / "witness.json").read_text())
seen = set()
stats = []
candidates = set()
totals = Counter()
gap = 1.0
min_det = 1.0
for c in C:
    name = c["checkpoint"]
    m = c["M"]
    g = c["gamma_tenths"]
    li = c["lam_idx"]
    lam = c["lam"]
    assert (
        m in (128, 256, 512)
        and 0 <= g < 11
        and 0 <= li < 5
        and lam == [1e-4, 3e-4, 1e-3, 3e-3, 1e-2][li]
    )
    assert name == f"M{m}_g{g}_l{li}_step200000.npz"
    with np.load("checkpoints/" + name) as ck:
        assert (
            int(ck["step"]) == c["step"] == 200000
            and ck["seeds"].tolist() == c["init_seeds"]
        )
        assert (
            float(ck["lam"]) == lam
            and int(ck["M"]) == m
            and float(ck["gamma"]) == g / 10
        )
        for key in ("train_sha256", "eval_sha256"):
            assert str(ck[key]) == c[key] == manifest["datasets"][g][key]
        D = ck["D"].astype(float)
    assert D.shape == (20, m, 64) and len(c["runs"]) == 20
    mi = (128, 256, 512).index(m)
    assert c["batch_size"] == 262144
    for k, r in enumerate(c["runs"]):
        a, b = map(
            int,
            np.random.SeedSequence(
                20260805, spawn_key=(4, g, li, mi, k)
            ).generate_state(2),
        )
        assert ((a << 31) ^ b) == r["init_seed"] == c["init_seeds"][k]
    rng = s(5, g, li, mi)
    for label in ["recovery", "merge_enc", "merge_fista", "split_enc", "split_fista"]:
        key = "full_recovery" if label == "recovery" else "has_" + label
        values = np.array([r[key] for r in c["runs"]], float)
        mean = values.mean()
        bounds = [mean, mean]
        if np.ptp(values):
            bounds = np.percentile(
                values[rng.integers(20, size=(10000, 20))].mean(1), [2.5, 97.5]
            )
        assert np.allclose(c[label + "_ci"], [mean, *bounds], atol=1e-14, rtol=0)
    U = np.rint(D.reshape(-1, 64) * R) / R
    assert abs((U * U).sum(1) - 1).max() < 6e-7
    dots = U @ F.T
    gap = min(gap, abs(dots - 0.95).min())
    assert gap > 2e-6
    hits = (dots >= 0.95).reshape(20, m, 256)
    assert hits.sum(2).max() <= 1
    for k, r in enumerate(c["runs"]):
        n = hits[k].sum(0)
        split = np.flatnonzero(n >= 2)
        assert np.mean(n > 0) == r["matched_frac"] < 1 and not r["full_recovery"]
        for key in ["enc", "fista"]:
            assert r["num_splits_" + key] == len(split) and r[
                "has_split_" + key
            ] == bool(len(split))
            assert r["num_merges_" + key] == 0 and not r["has_merge_" + key]
        totals["different_live_counts"] += r["live_enc"] != r["live_fista"]
        totals["split_runs"] += bool(len(split))
        totals["split_features"] += len(split)
        for f in split:
            for j in np.flatnonzero(hits[k, :, f]):
                candidates.add((name, k, int(f), int(j)))
    # Relax the positive cone to its plane. A merge needs one dot above .47.
    # Quantize once more so all terms of the determinant are exact dyadics.
    row, first = np.where((dots >= 0.4) & (dots <= 0.90001))
    if len(row):

        def coarse(x):
            return np.rint(x * 65536) / 65536

        a = coarse(dots[row, first, None])
        q = coarse(dots[row])
        cc = coarse(corr[first])
        det = 1 - a * a - q * q - cc * cc + 2 * a * q * cc
        det[dots[row] > 0.90001] = 1
        det[np.arange(len(first)), first] = 1
        min_det = min(min_det, det.min())
        assert min_det > 0.01
assert len(candidates) == len(wit) == 221 and candidates == {tuple(w[:4]) for w in wit}
assert totals == dict(different_live_counts=1562, split_runs=104, split_features=110)
print(
    "3300 fits, zero recoveries and merges:",
    dict(totals),
    "gap",
    gap,
    "min determinant",
    min_det,
    flush=True,
)
references = json.loads(
    Path("data/extended_and_reference_fullbatch_cells.json").read_text()
)
assert (
    len(references) == 8 and sum(c["checkpoint"] is not None for c in references) == 5
)
for c in references:
    if c["checkpoint"] is None:
        continue
    with np.load("checkpoints/" + c["checkpoint"]) as ck:
        assert int(ck["step"]) == c["step"]
        assert (
            int(ck["M"]) == c["M"]
            and float(ck["gamma"]) == c["gamma"]
            and float(ck["lam"]) == c["lam"]
        )
        assert ck["seeds"].tolist() == [r["init_seed"] for r in c["runs"]]
print(
    "825 canonical event intervals and five reference checkpoint labels verified.",
    flush=True,
)
targets = {w[0] for w in wit}
for g in range(11):
    r = s(3, g)
    B = r.random((65536, 256)) < 1 / 32
    i, j = pairs[: 128 * g // 10].T
    B[:, j] &= B[:, i]
    X = B * r.uniform(1, 2, (65536, 256))
    for c in C:
        if c["gamma_tenths"] != g or c["checkpoint"] not in targets:
            continue
        DD = np.load("checkpoints/" + c["checkpoint"])["D"].astype(float)
        for name, ki, f, j, t, ix in wit:
            if name != c["checkpoint"]:
                continue
            assert (
                0 <= t < len(B)
                and all(0 <= a < c["M"] for a in ix)
                and j in ix
                and len(ix) == len(set(ix)) <= 64
                and (name, ki, j) not in seen
            )
            seen.add((name, ki, j))
            assert (X[t, B[t]] > 1).all() and (X[t, B[t]] < 2).all()
            A = normal_rows(DD[ki])
            U = A[ix]
            l = len(U)
            lam = int(Fraction(str(c["lam"])) * Q)
            assert A[j] @ P[f] > 95 * Q * Q // 100 + 200 * Q
            Y = (
                np.array(
                    [int(Fraction(float(x)) * Q) for x in X[t, B[t]]], dtype=object
                )
                @ P[B[t]]
            )
            G = U @ U.T
            h = U @ Y - lam * Q**2
            G0 = (G / Q**2).astype(float)
            H = np.linalg.inv(G0)
            Hq = np.array(
                [[int(round(z * Hscale)) for z in row] for row in H], dtype=object
            )
            # bound Gram inverse by 2e8 via an approximate left inverse
            hn = abs(Hq).sum(1).max()
            err = abs(Hq @ G - np.eye(l, dtype=object) * (Hscale * Q**2)).sum(1).max()
            assert hn < 10**8 * Hscale and 4 * err < Hscale * Q**2
            z = np.array(
                [int(x * Q) for x in np.linalg.solve(G0, (h / Q**3).astype(float))],
                dtype=object,
            )
            for _ in range(3):
                z += Hq @ (h - G @ z) // (Hscale * Q**2)
            yres = Y - z @ U
            grad = A @ yres - lam * Q**2
            act = abs(grad[ix]).max()
            grad[ix] = -(Q**3)
            inact = -grad.max()
            assert (
                act * 10**22 < Q**3
                and inact * 10**8 > Q**3
                and z.min() * 10**5 > Q
                and z.sum() < 40 * Q
            )
            stats.append(
                [
                    hn / Hscale,
                    err / (Hscale * Q**2),
                    act / Q**3,
                    inact / Q**3,
                    z.min() / Q,
                    z.sum() / Q,
                ]
            )
assert len(seen) == len(stats) == len(candidates)
print(
    "KKT witnesses: 221/221. Min and max [H norm, inverse defect, residual, slack, coefficient, mass]:",
    np.min(stats, 0),
    np.max(stats, 0),
)
