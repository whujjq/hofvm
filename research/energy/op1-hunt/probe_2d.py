#!/usr/bin/env python3
"""
OP-1 hunt, 2D probes on periodic structured quad meshes.

OP-1 premises enforced by construction:
  * unknowns = cell averages only,
  * linear scheme,
  * exactly locally conservative with single-valued face flux
        (Au)_K = sum_{f in dK} eps_{Kf} F_f,   F_f = sum_L c_{f,L} ubar_L,
    so every face flux is shared (F_{K,f} = -F_{L,f}) automatically,
  * bounded stencil: each face flux uses a fixed w x w block of cells.

Tests, for each (mesh, exactness level, stencil) case:
  F  flux-level P2 exactness:  F_f(ubar_p) = -|f| grad p(mid_f) . n_f
  R  residual-level P2 exactness: (A ubar_p)_K = |K| (-Lap p)
  S  symmetry of A
  and, when F+S (or R+S) is feasible, whether A can be SPD (on mean-zero,
  since a conservative operator on a periodic grid has constants in its kernel).

Cases: cartesian control (classical TPFA solves it), and smooth periodically
perturbed (non-orthogonal) meshes -- the decisive test.

Run:  ~/miniconda3/envs/py312/bin/python probe_2d.py
"""
import numpy as np
from scipy.linalg import null_space
from scipy.optimize import minimize

rng = np.random.default_rng(20260614)
FAIL = []


def check(name, cond, detail=""):
    tag = "PASS" if cond else "FAIL"
    if not cond:
        FAIL.append(name)
    print(f"  [{tag}] {name}  {detail}")


MONS = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]


def mon(a, b, x, y):
    return (x ** a) * (y ** b)


def mon_grad(a, b, x, y):
    dx = a * x ** (a - 1) * y ** b if a > 0 else 0.0
    dy = b * x ** a * y ** (b - 1) if b > 0 else 0.0
    return np.array([dx, dy])


def mon_lap(a, b):
    return (a * (a - 1) if a >= 2 else 0.0) + (b * (b - 1) if b >= 2 else 0.0)


def cross2(u, v):
    return u[0] * v[1] - u[1] * v[0]


def tri_rule(f, P0, P1, P2):
    """exact integral of degree<=2 f over triangle (3-point edge-midpoint rule)"""
    area = 0.5 * abs(cross2(P1 - P0, P2 - P0))
    mids = [(P0 + P1) / 2, (P1 + P2) / 2, (P2 + P0) / 2]
    return area / 3.0 * sum(f(*m) for m in mids)


class Mesh:
    """periodic N x N quad mesh, unrolled coordinates, optional perturbation"""

    def __init__(self, N, amp=0.0, phase=0.0):
        self.N = N
        h = 1.0 / N
        px = np.zeros((N, N)); py = np.zeros((N, N))
        if amp > 0:
            for m in range(N):
                for n in range(N):
                    px[m, n] = amp * np.sin(2 * np.pi * (m + phase) / N) * np.cos(2 * np.pi * n / N)
                    py[m, n] = amp * np.cos(2 * np.pi * m / N) * np.sin(2 * np.pi * (n + 0.5 * phase) / N)
        self.h = h
        self.px, self.py = px, py

    def node_at(self, m, n):
        """node coordinates at UNROLLED indices (any integers); perturbation is periodic"""
        N = self.N
        return np.array([(m + self.px[m % N, n % N]) * self.h,
                         (n + self.py[m % N, n % N]) * self.h])

    def centers_of(self, m, n):
        v0, v1 = self.node_at(m, n), self.node_at(m + 1, n)
        v2, v3 = self.node_at(m + 1, n + 1), self.node_at(m, n + 1)
        return (v0 + v1 + v2 + v3) / 4

    def area_of(self, m, n):
        v0, v1 = self.node_at(m, n), self.node_at(m + 1, n)
        v2, v3 = self.node_at(m + 1, n + 1), self.node_at(m, n + 1)
        return 0.5 * abs(cross2(v1 - v0, v2 - v0)) + 0.5 * abs(cross2(v2 - v0, v3 - v0))

    def cell_avg(self, m, n, a, b):
        """exact average of x^a y^b over cell (m,n) at UNROLLED indices (any integers)"""
        v0, v1 = self.node_at(m, n), self.node_at(m + 1, n)
        v2, v3 = self.node_at(m + 1, n + 1), self.node_at(m, n + 1)
        f = lambda x, y: mon(a, b, x, y)
        area = 0.5 * abs(cross2(v1 - v0, v2 - v0)) + 0.5 * abs(cross2(v2 - v0, v3 - v0))
        return (tri_rule(f, v0, v1, v2) + tri_rule(f, v0, v2, v3)) / area

    def faces(self):
        """list of dicts: owner, neigh cell (m,n), midpoint, normal (owner->neigh), length"""
        N, out = self.N, []
        for m in range(N):
            for n in range(N):
                # vertical face: owner (m,n), neigh (m+1,n) [wrapped id, unrolled image]
                p0, p1 = self.node_at(m + 1, n), self.node_at(m + 1, n + 1)
                out.append(self._mkface((m, n), ((m + 1) % N, n), (m + 1, n), p0, p1))
                # horizontal face: owner (m,n), neigh (m,n+1)
                p0, p1 = self.node_at(m, n + 1), self.node_at(m + 1, n + 1)
                out.append(self._mkface((m, n), (m, (n + 1) % N), (m, n + 1), p0, p1))
        return out

    def _mkface(self, owner, neigh, neigh_unrolled, p0, p1):
        t = p1 - p0
        nvec = np.array([t[1], -t[0]])
        nvec /= np.linalg.norm(nvec)
        mid = (p0 + p1) / 2
        d = self.centers_of(*neigh_unrolled) - self.centers_of(*owner)
        if nvec @ d < 0:
            nvec = -nvec
        return dict(owner=owner, neigh=neigh, mid=mid, n=nvec,
                    length=np.linalg.norm(t), p0=p0, p1=p1)


def cid(m, n, N):
    return (m % N) * N + (n % N)


def build_case(mesh, stencil, level):
    """level: 'flux' or 'resid'.  Returns C, d, faces, var layout."""
    N = mesh.N
    faces = mesh.faces()
    w = stencil // 2
    slots = [(di, dj) for di in range(-w, w + 1) for dj in range(-w, w + 1)]
    nvar = len(faces) * len(slots)
    rows, rhs = [], []

    if level == "flux":
        for fi, f in enumerate(faces):
            for (a, b) in MONS:
                row = np.zeros(nvar)
                for si, (di, dj) in enumerate(slots):
                    mm = f["owner"][0] + di              # UNROLLED image index
                    nn = f["owner"][1] + dj
                    row[fi * len(slots) + si] = mesh.cell_avg(mm, nn, a, b)
                exact = -f["length"] * (mon_grad(a, b, *f["mid"]) @ f["n"])
                rows.append(row); rhs.append(exact)
    else:  # residual level; non-seam cells only (1..N-2) so that every face of
        # the cell uses one consistent polynomial image on the torus cover
        for m in range(1, N - 1):
            for n in range(1, N - 1):
                K = cid(m, n, N)
                for (a, b) in MONS:
                    row = np.zeros(nvar)
                    for fi, f in enumerate(faces):
                        eps = 0.0
                        if f["owner"] == (m, n):
                            eps = 1.0
                        if f["neigh"] == (m, n):
                            eps = -1.0
                        if eps == 0.0:
                            continue
                        for si, (di, dj) in enumerate(slots):
                            mm = f["owner"][0] + di
                            nn = f["owner"][1] + dj
                            row[fi * len(slots) + si] += eps * mesh.cell_avg(mm, nn, a, b)
                    rows.append(row)
                    rhs.append(mesh.area_of(m, n) * (-mon_lap(a, b)))
    C_ex = np.array(rows); d_ex = np.array(rhs)

    # operator basis: A_basis[v][K, L]
    ncell = N * N
    A_basis = np.zeros((nvar, ncell, ncell))
    for fi, f in enumerate(faces):
        K = cid(*f["owner"], N); Lb = cid(*f["neigh"], N)
        for si, (di, dj) in enumerate(slots):
            mm = f["owner"][0] + di
            nn = f["owner"][1] + dj
            Ls = cid(mm, nn, N)                          # wrapped id for the operator
            A_basis[fi * len(slots) + si, K, Ls] += 1.0
            A_basis[fi * len(slots) + si, Lb, Ls] += -1.0

    pairs = [(K, L) for K in range(ncell) for L in range(K + 1, ncell)]
    C_sym = np.zeros((len(pairs), nvar))
    for pi, (K, L) in enumerate(pairs):
        C_sym[pi] = A_basis[:, K, L] - A_basis[:, L, K]

    C = np.vstack([C_ex, C_sym])
    d = np.concatenate([d_ex, np.zeros(len(pairs))])
    return C, d, faces, slots, A_basis, pairs


def try_spd(A_basis, x0, NS, ncell, C_full, d_full, nstart=5, seed=0):
    """maximize logdet of Q^T A(x) Q over x = x0 + NS t  (A SPD on mean-zero)."""
    if NS.shape[1] == 0:
        A = np.einsum('v,vij->ij', x0, A_basis)
        Q = null_space(np.ones((1, ncell)))
        B = Q.T @ A @ Q
        return np.linalg.eigvalsh(B).min(), x0
    Q = null_space(np.ones((1, ncell)))
    A0 = np.einsum('v,vij->ij', x0, A_basis)
    B0 = Q.T @ A0 @ Q
    k = NS.shape[1]
    Br = np.zeros((k, ncell - 1, ncell - 1))
    for r in range(k):
        Ar = np.einsum('v,vij->ij', NS[:, r], A_basis)
        Br[r] = Q.T @ Ar @ Q

    def fg(t):
        B = B0 + np.tensordot(t, Br, axes=1)
        s, V = np.linalg.eigh(B)
        if s.min() <= 1e-12:
            return 1e6 - 1e3 * s.min(), np.zeros_like(t)
        Binv = (V * (1.0 / s)) @ V.T
        f = -np.sum(np.log(s))
        g = -np.einsum('ij,rij->r', Binv, Br)
        return f, g

    best = (-np.inf, x0)
    r2 = np.random.default_rng(seed)
    Brm = Br.reshape(-1, ncell - 1, ncell - 1)

    def lmin_of(t):
        B = B0 + np.tensordot(t, Br, axes=1)
        return np.linalg.eigh(B)

    for trial in range(nstart):
        t = np.zeros(k) if trial == 0 else r2.normal(scale=0.5, size=k)
        step = 0.05
        for it in range(3000):
            s, V = lmin_of(t)
            v = V[:, 0]
            g = np.einsum('i,rij,j->r', v, Brm, v)
            t = np.clip(t + step * g, -1e4, 1e4)
            step *= 0.9995
        s, V = lmin_of(t)
        if s.min() <= 1e-9:
            continue
        res = minimize(lambda z: fg(z), t, jac=True, method="L-BFGS-B",
                       bounds=[(-1e4, 1e4)] * k,
                       options=dict(maxiter=300, gtol=1e-10, ftol=1e-14))
        B = B0 + np.tensordot(res.x, Br, axes=1)
        lm = np.linalg.eigvalsh(B).min()
        if lm > best[0]:
            best = (lm, x0 + NS @ res.x)
    if best[0] > -np.inf:   # exact re-projection onto {Cx = d}
        xcorr = best[1] - np.linalg.pinv(C_full) @ (C_full @ best[1] - d_full)
        A = np.einsum('v,vij->ij', xcorr, A_basis)
        best = (np.linalg.eigvalsh(Q.T @ A @ Q).min(), xcorr)
    return best


def verify(mesh, A, faces, slots, level, x):
    """verify reproduction on random quadratics using UNROLLED image values
    (the local stencil picture; consistent with the constraint construction)."""
    N = mesh.N
    worst = 0.0
    for _ in range(5):
        co = rng.normal(size=6)
        Fvals = []
        for fi, f in enumerate(faces):
            Fv = 0.0
            for si, (di, dj) in enumerate(slots):
                mm = f["owner"][0] + di
                nn = f["owner"][1] + dj
                ub = sum(co[i] * mesh.cell_avg(mm, nn, a, b)
                         for i, (a, b) in enumerate(MONS))
                Fv += x[fi * len(slots) + si] * ub
            exact = sum(co[i] * (-f["length"] * (mon_grad(a, b, *f["mid"]) @ f["n"]))
                        for i, (a, b) in enumerate(MONS))
            Fvals.append(Fv)
            if level == "flux":
                worst = max(worst, abs(Fv - exact))
        if level != "flux":
            for m in range(1, N - 1):
                for n in range(1, N - 1):
                    tot = 0.0
                    for fi, f in enumerate(faces):
                        if f["owner"] == (m, n):
                            tot += Fvals[fi]
                        if f["neigh"] == (m, n):
                            tot -= Fvals[fi]
                    exact = mesh.area_of(m, n) * sum(
                        co[i] * (-mon_lap(a, b)) for i, (a, b) in enumerate(MONS))
                    worst = max(worst, abs(tot - exact))
    return worst


print("=" * 72)
print("2D periodic quad-mesh feasibility:  P2 exactness + symmetry")
print("=" * 72)

CASES = [
    ("cartesian   N=4", dict(N=4, amp=0.0), 3, "flux"),
    ("perturbed .15 N=4", dict(N=4, amp=0.15, phase=1), 3, "flux"),
    ("perturbed .15 N=5", dict(N=5, amp=0.15, phase=1), 3, "flux"),
    ("perturbed .15 N=4", dict(N=4, amp=0.15, phase=1), 5, "flux"),
    ("perturbed .15 N=5", dict(N=5, amp=0.15, phase=1), 5, "flux"),
    ("cartesian   N=4", dict(N=4, amp=0.0), 5, "resid"),
    ("perturbed .15 N=4", dict(N=4, amp=0.15, phase=1), 5, "resid"),
    ("perturbed .15 N=5", dict(N=5, amp=0.15, phase=1), 5, "resid"),
]

summary = []
for name, meshkw, stencil, level in CASES:
    mesh = Mesh(**meshkw)
    C, d, faces, slots, A_basis, pairs = build_case(mesh, stencil, level)
    x, res, rank, sv = np.linalg.lstsq(C, d, rcond=None)
    resid = np.max(np.abs(C @ x - d)) if len(d) else 0.0
    feasible = resid < 1e-8
    nvar = C.shape[1]
    tag = f"{name} stencil={stencil}x{stencil} level={level}: vars={nvar} eqs={C.shape[0]} rank={rank}"
    print(f"\n--- {tag}")
    print(f"    max |Cx-d| = {resid:.3e}   ->  {'FEASIBLE' if feasible else 'INFEASIBLE'}")
    if not feasible:
        bad = np.argsort(-np.abs(C @ x - d))[:5]
        kind = ["exact" if i < len(d) - len(pairs) else "symmetry" for i in bad]
        print(f"    worst rows: {[(int(i), kind[j], float((C@x-d)[i])) for j, i in enumerate(bad)]}")
        summary.append((name, stencil, level, resid, None))
        continue
    ncell = mesh.N ** 2
    NS = null_space(C)
    lm, xs = try_spd(A_basis, x, NS, ncell, C, d)
    A = np.einsum('v,vij->ij', xs, A_basis)
    sym_err = np.max(np.abs(A - A.T))
    rep = verify(mesh, A, faces, slots, level, xs)
    Q = null_space(np.ones((1, ncell)))
    lm_chk = np.linalg.eigvalsh(Q.T @ A @ Q).min()
    check(f"{name} s={stencil} {level}: feasible, symmetric (err {sym_err:.1e}), "
          f"reproduction err {rep:.1e}", feasible and sym_err < 1e-8 and rep < 1e-7)
    print(f"    SPD search: lambda_min(mean-zero) = {lm:.4e}  "
          f"({'PD point FOUND' if lm > 1e-6 else 'no PD point found'})")
    summary.append((name, stencil, level, resid, lm))

print()
print("=" * 72)
print("SUMMARY (max|Cx-d| , lambda_min on mean-zero)")
for row in summary:
    print(f"  {row[0]:22s} s={row[1]} {row[2]:6s}  resid={row[3]:.2e}  lambda_min={row[4]}")
print()
print("2D VERDICT:", "ALL CHECKS PASSED" if not FAIL else f"FAILURES: {FAIL}")
print("=" * 72)
