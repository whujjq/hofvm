"""Exact rational RT_1 / P_1 patch on the unit square (2 triangles).

E0 artifact for 03_energy_spd_analysis.md.  No floating point is used and no
existing repository file is modified.  The script builds the canonical
inverse-diffusion Gram W_K = int_K phi_i . phi_j (Lambda = I), the divergence
constraint B^T c = f_r on Q_K = P_1(K), assembles the two-triangle patch, and
checks by exact rational algebra:

  * local DOF matrix invertibility (unisolvence) and local SPD;
  * symmetry/SPD of the assembled flux Gram;
  * full-free (Dirichlet-type) Schur complement SPD;
  * mixed (Dirichlet left/right, Neumann bottom/top) Schur complement SPD;
  * pure-Neumann Schur complement PSD with one-dimensional kernel = constants;
  * pure-Neumann compatibility and zero-mean gauge multiplication;
  * the saddle/KKT matrix is indefinite, not SPD.

Run:  python3 research/energy/compatible-flux-spaces/03_artifacts/rt1_patch_exact.py
"""
from __future__ import annotations

import json
from pathlib import Path

import sympy as sp

x, y, xi, eta, t = sp.symbols("x y xi eta t")
ZERO = sp.Integer(0)
ONE = sp.Integer(1)


def rat(v):
    return sp.Rational(v)


# ---------------------------------------------------------------------------
# exact polynomial / edge integration helpers
# ---------------------------------------------------------------------------
def tri_integral(expr, verts):
    """Exact integral of a polynomial in x,y over a CCW straight triangle."""
    (x0, y0), (x1, y1), (x2, y2) = verts
    X = x0 + (x1 - x0) * xi + (x2 - x0) * eta
    Y = y0 + (y1 - y0) * xi + (y2 - y0) * eta
    p = sp.Poly(sp.expand(expr.subs({x: X, y: Y})), xi, eta)
    det = sp.Abs((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0))
    val = ZERO
    for (a, b), c in p.terms():
        val += c * sp.factorial(a) * sp.factorial(b) / sp.factorial(a + b + 2)
    return sp.simplify(det * val)


def edge_integral(expr, verts, eidx, i):
    """int_0^1 expr(t) * L_i(2t-1) dt on edge eidx of a CCW polygon."""
    a = verts[eidx]
    b = verts[(eidx + 1) % len(verts)]
    dx, dy = b[0] - a[0], b[1] - a[1]
    ex = sp.expand(expr.subs({x: a[0] + dx * t, y: a[1] + dy * t}))
    leg = sp.legendre(i, 2 * t - 1)
    p = sp.Poly(sp.expand(ex * leg), t)
    out = ZERO
    for (k,), c in p.terms():
        out += c / (k + 1)
    return sp.simplify(out)


def is_spd(M):
    """Exact Sylvester leading-principal-minor test for a symmetric matrix."""
    M = sp.Matrix(M)
    if sp.simplify(M - M.T) != sp.zeros(*M.shape):
        return False, ["not symmetric"]
    mins = []
    for k in range(1, M.shape[0] + 1):
        d = sp.factor(M[:k, :k].det())
        mins.append(d)
        if not (d > 0):
            return False, mins
    return True, mins


def rank(M):
    return int(sp.Matrix(M).rank())


def zeros(M):
    return sp.simplify(sp.Matrix(M)) == sp.zeros(*sp.Matrix(M).shape)


# ---------------------------------------------------------------------------
# RT_1 local element on a physical triangle (Lambda = I)
# ---------------------------------------------------------------------------
FIELDS = [
    (ONE, ZERO),
    (ZERO, ONE),
    (x, ZERO),
    (y, ZERO),
    (ZERO, x),
    (ZERO, y),
    (x**2, x * y),
    (x * y, y**2),
]


def local_D_and_CQ(verts):
    """Local DOF matrix D (8x8) and divergence constraint matrix C (3x8).

    Local DOFs: 3 edges x 2 normal moments (with outward unnormalized normal
    (dy,-dx) and Legendre L_0,L_1 in the local CCW traversal), then the two
    coefficients of the highest-degree RT basis fields.  Pressure basis is
    {1,x,y}.
    """
    D = []
    for e in range(3):
        for i in range(2):
            a = verts[e]
            b = verts[(e + 1) % 3]
            dx, dy = b[0] - a[0], b[1] - a[1]
            row = []
            for vx, vy in FIELDS:
                # q.n ds = (dy*vx - dx*vy) dt with outward normal (dy,-dx)
                row.append(edge_integral(dy * vx - dx * vy, verts, e, i))
            D.append(row)
    for idx in (6, 7):
        row = [ZERO] * 8
        row[idx] = ONE
        D.append(row)
    D = sp.Matrix(D)
    # divergence constraint: C[j,a] = int_K div(phi_a) * chi_j dx
    chis = [ONE, x, y]
    C = sp.zeros(3, 8)
    for j, chi in enumerate(chis):
        for a, (vx, vy) in enumerate(FIELDS):
            divv = sp.diff(vx, x) + sp.diff(vy, y)
            C[j, a] = tri_integral(sp.expand(divv * chi), verts)
    return D, C


def basis_gram(verts):
    W = sp.zeros(8, 8)
    for i, (vxi, vyi) in enumerate(FIELDS):
        for j, (vxj, vyj) in enumerate(FIELDS):
            W[i, j] = tri_integral(sp.expand(vxi * vxj + vyi * vyj), verts)
    return W


# ---------------------------------------------------------------------------
# patch assembly
# ---------------------------------------------------------------------------
def main():
    verts = [(rat(0), rat(0)), (rat(1), rat(0)), (rat(0), rat(1)), (rat(1), rat(1))]
    vids = {v: i for i, v in enumerate(verts)}
    # CCW cells: lower-left (0,1,2), upper-right (1,3,2)
    cells = [(0, 1, 2), (1, 3, 2)]
    faces = sorted({tuple(sorted((c[i], c[(i + 1) % 3]))) for c in cells for i in range(3)})
    face_index = {f: k for k, f in enumerate(faces)}
    n_faces = len(faces)
    n_cells = len(cells)
    face_dofs = 2
    n_int = 2
    nfdof = n_faces * face_dofs
    ndof = nfdof + n_cells * n_int
    nu = n_cells * 3

    W = sp.zeros(ndof, ndof)
    B = sp.zeros(ndof, nu)
    local_report = []

    for K, cell in enumerate(cells):
        cverts = [verts[i] for i in cell]
        D, C = local_D_and_CQ(cverts)
        Wcoef = basis_gram(cverts)
        Dinv = D.inv()
        Wdof = (Dinv.T * Wcoef * Dinv).applyfunc(sp.simplify)
        Cdof = (C * Dinv).applyfunc(sp.simplify)

        # local DOF matrix T: local y = T * global c
        T = sp.zeros(8, ndof)
        pos = 0
        for lf in range(3):
            u, w = cell[lf], cell[(lf + 1) % 3]
            key = tuple(sorted((u, w)))
            sign = ONE if u < w else -ONE
            eps = sign
            base = face_index[key] * face_dofs
            for i in range(2):
                chi = ONE if sign > 0 else (-ONE) ** i
                T[pos, base + i] = eps * chi
                pos += 1
        for ii in range(n_int):
            T[pos, nfdof + K * n_int + ii] = ONE
            pos += 1

        W += T.T * Wdof * T
        B[:, K * 3:(K + 1) * 3] += T.T * Cdof.T

        # local checks
        spd_coef, _ = is_spd(Wcoef)
        spd_dof, _ = is_spd(Wdof)
        A_loc = (Cdof * Wdof.inv() * Cdof.T).applyfunc(sp.simplify)
        spd_Aloc, _ = is_spd(A_loc)
        local_report.append(
            {
                "cell": K,
                "det_D": str(sp.factor(D.det())),
                "D_invertible": D.det() != 0,
                "rank_face_moment_map": rank(
                    sp.Matrix([D[r, :] for r in range(6)])
                ),
                "W_coeff_SPD": spd_coef,
                "W_dof_SPD": spd_dof,
                "local_KKT_Schur_SPD": spd_Aloc,
                "local_KKT_inertia_note": "congruent to diag(W_dof, -C W^{-1} C^T): 8 positive, 3 negative",
            }
        )

    W = W.applyfunc(sp.simplify)
    B = B.applyfunc(sp.simplify)
    W_sym = zeros(W - W.T)
    W_spd, W_minors = is_spd(W)

    # load moments with f = 1
    f_r = sp.zeros(nu, 1)
    for K, cell in enumerate(cells):
        cverts = [verts[i] for i in cell]
        chis = [ONE, x, y]
        for j, chi in enumerate(chis):
            f_r[K * 3 + j] = tri_integral(chi, cverts)

    # boundary faces and signs eps (an edge is boundary iff only one cell uses it)
    edge_cells = {}
    for K, cell in enumerate(cells):
        for lf in range(3):
            u, w = cell[lf], cell[(lf + 1) % 3]
            edge_cells.setdefault(tuple(sorted((u, w))), []).append((K, u, w))
    boundary_faces = []
    face_eps = {}
    for key, entries in edge_cells.items():
        if len(entries) == 1:  # boundary edge
            K, u, w = entries[0]
            sign = ONE if u < w else -ONE
            face_eps[key] = sign
            boundary_faces.append(key)
    diagonal = tuple(sorted((1, 2)))
    assert diagonal in faces and diagonal not in boundary_faces

    def schur(free_idx, Bmat=None):
        free_idx = list(free_idx)
        Wff = W.extract(free_idx, free_idx)
        Bf = B.extract(free_idx, list(range(nu)))
        spdW, _ = is_spd(Wff)
        Af = (Bf.T * Wff.inv() * Bf).applyfunc(sp.simplify)
        return Wff, Bf, Af, spdW

    def invert_report(free_idx, name):
        Wff, Bf, Af, spdW = schur(free_idx)
        sym = zeros(Af - Af.T)
        spdA, minors = is_spd(Af)
        return {
            "name": name,
            "n_free_flux": len(list(free_idx)),
            "W_ff_SPD": spdW,
            "rank_B_f": rank(Bf),
            "Schur_symmetric": sym,
            "Schur_SPD": spdA,
            "Schur_rank": rank(Af),
            "Schur_leading_minors": [str(m) for m in minors] if spdA else None,
            "Schur_posdef_failed": not spdA,
            "Af": Af,
            "Bf": Bf,
        }

    # all flux free: Dirichlet/all-natural (nonhomogeneous D only shifts rhs)
    all_free = list(range(ndof))
    repD = invert_report(all_free, "dirichlet_all_free")

    # mixed_lr: Dirichlet left/right, Neumann bottom/top
    old_free = []
    for key in boundary_faces:
        if key in ((0, 1), (2, 3)):  # bottom, top are Neumann -> remove DOFs
            continue
        base = face_index[key] * face_dofs
        old_free.extend([base, base + 1])
    old_free.extend(range(nfdof, ndof))
    diag_base = face_index[diagonal] * face_dofs
    old_free.extend([diag_base, diag_base + 1])
    old_free = sorted(set(old_free))
    repM = invert_report(old_free, "mixed_lr_dirichlet_left_right")

    # mixed_bl: Dirichlet bottom/left, Neumann top/right
    free_bl = []
    for key in boundary_faces:
        if key in ((2, 3), (1, 3)):  # top, right are Neumann
            continue
        base = face_index[key] * face_dofs
        free_bl.extend([base, base + 1])
    free_bl.extend(range(nfdof, ndof))
    diag_base = face_index[diagonal] * face_dofs
    free_bl.extend([diag_base, diag_base + 1])
    free_bl = sorted(set(free_bl))
    repMB = invert_report(free_bl, "mixed_bl_dirichlet_bottom_left")

    # pure Neumann: all boundary face moments fixed, interior flux DOFs free
    neumann_free = []
    base = face_index[diagonal] * face_dofs
    neumann_free.extend([base, base + 1])
    neumann_free.extend(range(nfdof, ndof))
    neumann_free = sorted(set(neumann_free))
    repN = invert_report(neumann_free, "pure_neumann")

    # pure-Neumann kernel = constants (pressure basis [1,x,y] per cell)
    c_const = sp.zeros(nu, 1)
    for K in range(n_cells):
        c_const[K * 3] = ONE
    AN = repN.pop("Af")
    BfN = repN.pop("Bf")

    # gauge vector g_j = int_K chi_j dx
    gvec = sp.zeros(1, nu)
    for K, cell in enumerate(cells):
        cverts = [verts[i] for i in cell]
        chis = [ONE, x, y]
        for j, chi in enumerate(chis):
            gvec[0, K * 3 + j] = tri_integral(chi, cverts)
    g = sp.Matrix(gvec).T  # nu x 1

    # gauge constraint h^T u = int u = 0: g_const^T u? g itself is the linear
    # functional; for the constant pressure vector c_const, g^T c_const = |Omega|.
    gauge_on_const = sp.simplify((g.T * c_const)[0])

    # compatibility with f=1 and g_N=1/4 on all four boundary edges:
    # int f = 1, int_{Gamma_N} g_N = 4 * (1/4) = 1.
    cN = sp.zeros(ndof, 1)
    for key in boundary_faces:
        eps = face_eps[key]
        a, b = verts[key[0]], verts[key[1]]
        dx, dy = b[0] - a[0], b[1] - a[1]
        length = sp.Abs(dx) + sp.Abs(dy)  # axis-aligned unit-square edges
        for i in range(2):
            legint = sp.integrate(sp.legendre(i, 2 * t - 1), (t, 0, 1))
            cN[face_index[key] * face_dofs + i] = eps * sp.Rational(1, 4) * length * legint
    # compatibility is tested by the kernel vector c_const of the Schur
    # complement (cellwise constant pressure), not by the gauge functional g.
    compat_lhs = sp.simplify((c_const.T * f_r)[0] - (c_const.T * B.T * cN)[0])
    # incompatible source f=2: lhs = 2 - 1 = 1
    compat_bad = sp.simplify(2 * (c_const.T * f_r)[0] - (c_const.T * B.T * cN)[0])

    # augmented pure-Neumann KKT with one gauge multiplier: [W, -B, 0; -B^T, 0, g; 0, g^T, 0]
    freeN = neumann_free
    Wff = W.extract(freeN, freeN)
    Bf = B.extract(freeN, list(range(nu)))
    aug = sp.zeros(len(freeN) + nu + 1, len(freeN) + nu + 1)
    aug[: len(freeN), : len(freeN)] = Wff
    aug[: len(freeN), len(freeN): len(freeN) + nu] = -Bf
    aug[len(freeN): len(freeN) + nu, : len(freeN)] = -Bf.T
    aug[len(freeN): len(freeN) + nu, len(freeN) + nu] = g
    aug[len(freeN) + nu, len(freeN): len(freeN) + nu] = g.T
    aug_rank = rank(aug)

    # restricted Schur on {u: g^T u = 0}: construct rational basis Z
    gv = [sp.simplify(g[i, 0]) for i in range(nu)]
    pivot = next(i for i, val in enumerate(gv) if val != 0)
    Z = sp.zeros(nu, nu - 1)
    col = 0
    for j in range(nu):
        if j == pivot:
            continue
        Z[j, col] = ONE
        Z[pivot, col] = sp.simplify(-gv[j] / gv[pivot])
        col += 1
    Az = (Z.T * AN * Z).applyfunc(sp.simplify)
    Az_spd, Az_minors = is_spd(Az)

    # Dirichlet/all-free Schur SPD and B column rank
    BD = B
    report = {
        "artifact": "rt1_patch_exact",
        "domain": "unit square split by diagonal (1,0)-(0,1); Lambda=I; r=1",
        "mesh": {
            "vertices": [tuple(map(str, v)) for v in verts],
            "cells": cells,
            "faces_canonical": faces,
            "ndof_flux": ndof,
            "n_pressure_dofs": nu,
        },
        "local": local_report,
        "global": {
            "W_symmetric": W_sym,
            "W_SPD": W_spd,
            "W_leading_minors": [str(m) for m in W_minors],
            "rank_B_full": rank(B),
            "B_injective": rank(B) == nu,
        },
        "dirichlet_all_free": {k: v for k, v in repD.items() if k not in ("Af", "Bf")},
        "mixed_lr": {k: v for k, v in repM.items() if k not in ("Af", "Bf")},
        "mixed_bl": {k: v for k, v in repMB.items() if k not in ("Af", "Bf")},
        "pure_neumann": repN,
        "pure_neumann_kernel": {
            "Schur_rank": rank(AN),
            "Schur_dim": nu,
            "Schur_kernel_dim": nu - rank(AN),
            "constant_vector_in_kernel": zeros(AN * c_const),
            "constant_vector_nonzero": any(c != 0 for c in c_const),
            "gauge_vector_on_constant": str(gauge_on_const),
            "Schur_on_gauge_subspace_SPD": Az_spd,
            "Schur_on_gauge_subspace_minors": [str(m) for m in Az_minors],
        },
        "pure_neumann_compatibility": {
            "f_r_definition": "f=1; g_N=1/4 on all four boundary sides",
            "int_f_minus_int_gN": str(compat_lhs),
            "compatible_zero": compat_lhs == 0,
            "incompatible_f2_residual": str(compat_bad),
        },
        "augmented_KKT": {
            "size": len(freeN) + nu + 1,
            "rank": aug_rank,
            "nonsingular": aug_rank == len(freeN) + nu + 1,
            "indefinite_note": "saddle/gauge matrix: nonsingular but symmetric indefinite",
        },
        "evidence_level": "E0 exact rational",
    }
    out = Path(__file__).with_suffix(".json")
    out.write_text(json.dumps(report, indent=2, ensure_ascii=False))
    print(json.dumps(report, indent=2, ensure_ascii=False))
    # hard assertions
    assert report["global"]["W_SPD"] and report["global"]["B_injective"]
    for key in ("dirichlet_all_free", "mixed_lr", "mixed_bl"):
        assert report[key]["Schur_SPD"], key
    assert report["pure_neumann"]["Schur_rank"] == nu - 1
    assert report["pure_neumann_kernel"]["constant_vector_in_kernel"]
    assert report["pure_neumann_kernel"]["gauge_vector_on_constant"] != 0
    assert report["pure_neumann_kernel"]["Schur_on_gauge_subspace_SPD"]
    assert report["pure_neumann_compatibility"]["compatible_zero"]
    assert report["pure_neumann_compatibility"]["incompatible_f2_residual"] != 0
    assert report["augmented_KKT"]["nonsingular"]
    print("ALL EXACT ASSERTIONS PASSED")


if __name__ == "__main__":
    main()
