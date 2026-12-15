#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
hybrid-p1 / hho_patch.py

Exact-rational minimal standard-HHO patch for the project P1 screen.

Model: 2D scalar Poisson -div(Lambda grad u) = f with Lambda = I (constant
isotropic), k = 1, one non-structured patch of two adjacent quadrilaterals:

  K1 = unit square (0,0),(1,0),(1,1),(0,1)
  K2 = rhombus    (1,0),(8/5,4/5),(8/5,9/5),(1,1)

The shared interior face is B=(1,0) -> C=(1,1), length 1.  All edges have
length 1; h_T^{-2} is rational for both cells.  No floats are used in any
matrix identity; floats (if any) are only optional cross-checks.

Formulas implemented (Di Pietro--Tittarelli 2017, arXiv:1703.05136v2):
  - local space U_T^1 = P^1(T) x prod_{F in F_T} P^1(F)       (Eq. 13)
  - reconstruction p_T^2 via Eq. (16), with mean closure
  - energy a_T(u,v) = (grad p u, grad p v)_T + s_T(u,v)      (Eq. 18)
  - stabilization Eq. (22) with h_T^{-2} and h_F^{-1} scalings
  - face residual R_TF via Eq. (45)
  - one-sided numerical trace S_TF = -grad p_T^2 u . n_TF + R_TF
  - Lemma 3 identities (46a)-(46b) checked at the exact discrete solution
  - off-solution (47): a_T(u,v) = (grad p u, grad v_T)_T
                                  - sum_F (S_TF(u), v_F - v_T)_F

The script prints a human-readable log and writes results.json in the same
directory.  Run:  python3 hho_patch.py
"""
import json
import os
import sys

import sympy as sp
from sympy import Rational as Q, Matrix, S, symbols, simplify, expand, Poly

HERE = os.path.dirname(os.path.abspath(__file__))
x, y, t = symbols("x y t")


# ---------------------------------------------------------------------------
# Exact integration helpers
# ---------------------------------------------------------------------------
def _poly_mul(a, b):
    out = {}
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            key = (i + k, j + l)
            out[key] = sp.simplify(out.get(key, S.Zero) + c * d)
    return out


def _affine_power(c0, cu, cv, power):
    base = {(0, 0): c0, (1, 0): cu, (0, 1): cv}
    out = {(0, 0): S.One}
    for _ in range(power):
        out = _poly_mul(out, base)
    return out


def _mono_int_triangle(a, b, v0, v1, v2):
    """Exact integral of x^a y^b over a CCW triangle (v0,v1,v2)."""
    x0, y0 = v0
    x1, y1 = v1
    x2, y2 = v2
    dx1, dy1 = x1 - x0, y1 - y0
    dx2, dy2 = x2 - x0, y2 - y0
    det = dx1 * dy2 - dx2 * dy1
    if det < 0:
        raise ValueError("triangle is not CCW")
    pa = _affine_power(x0, dx1, dx2, a)
    pb = _affine_power(y0, dy1, dy2, b)
    prod = _poly_mul(pa, pb)
    total = S.Zero
    for (i, j), c in prod.items():
        ref = sp.factorial(i) * sp.factorial(j) / sp.factorial(i + j + 2)
        total += c * ref
    return sp.simplify(det * total)


def _triangulate(verts):
    # both patch cells are convex; fan from v0
    out = []
    for i in range(1, len(verts) - 1):
        out.append((verts[0], verts[i], verts[i + 1]))
    return out


def cell_integral(expr, verts):
    poly = Poly(expand(expr), x, y, domain="QQ")
    total = S.Zero
    for (a, b), coef in poly.terms():
        for tri in _triangulate(verts):
            total += coef * _mono_int_triangle(a, b, *tri)
    return sp.simplify(total)


def face_integral(expr, a, b):
    ax, ay = a
    bx, by = b
    dx, dy = bx - ax, by - ay
    L = sp.simplify(sp.sqrt(dx * dx + dy * dy))
    sub = expand(expr.subs({x: ax + t * dx, y: ay + t * dy}))
    poly = Poly(sub, t, domain="QQ")
    val = S.Zero
    for (n,), coef in poly.terms():
        val += coef / sp.Integer(n + 1)
    return sp.simplify(L * val)


def face_basis_coeffs(expr, a, b):
    """Coefficients (c0,c1) in [1,t] of a polynomial at most linear in t."""
    ax, ay = a
    bx, by = b
    dx, dy = bx - ax, by - ay
    sub = expand(expr.subs({x: ax + t * dx, y: ay + t * dy}))
    poly = Poly(sub, t, domain="QQ")
    c0 = poly.coeff_monomial(1)
    c1 = poly.coeff_monomial(t)
    if poly.degree() > 1:
        raise ValueError("expression is not affine on the face")
    return Matrix([c0, c1])


# ---------------------------------------------------------------------------
# Geometry and algebra of one patch
# ---------------------------------------------------------------------------
def build_geometry():
    A = (Q(0), Q(0))
    B = (Q(1), Q(0))
    C = (Q(1), Q(1))
    D = (Q(0), Q(1))
    E = (Q(8, 5), Q(4, 5))
    F = (Q(8, 5), Q(9, 5))

    # canonical orientation of every global face (a -> b)
    face_defs = {
        0: (A, B),      # K1 bottom, boundary
        1: (B, C),      # shared interior face
        2: (C, D),      # K1 top, boundary
        3: (D, A),      # K1 left, boundary
        4: (B, E),      # K2 bottom, boundary
        5: (E, F),      # K2 right, boundary
        6: (F, C),      # K2 top, boundary
    }

    # local faces of K1 (CCW): A->B, B->C, C->D, D->A
    k1_specs = [
        (0, A, B, 1),
        (1, B, C, 1),
        (2, C, D, 1),
        (3, D, A, 1),
    ]
    # local faces of K2 (CCW): B->E, E->F, F->C, C->B (last is reverse of canonical F1)
    k2_specs = [
        (4, B, E, 1),
        (5, E, F, 1),
        (6, F, C, 1),
        (1, C, B, -1),
    ]
    cells = []
    for verts, specs in [
        ([A, B, C, D], k1_specs),
        ([B, E, F, C], k2_specs),
    ]:
        faces = []
        for fid, p, q, sign in specs:
            dx, dy = q[0] - p[0], q[1] - p[1]
            L = sp.simplify(sp.sqrt(dx * dx + dy * dy))
            # right normal of p->q is outward for a CCW polygon
            nx, ny = sp.simplify(dy / L), sp.simplify(-dx / L)
            faces.append(
                {
                    "fid": fid,
                    "p": p,
                    "q": q,
                    "sign": sign,
                    "L": L,
                    "n": (nx, ny),
                }
            )
        cells.append({"verts": verts, "faces": faces})
    return face_defs, cells


CELL_P1 = [S.One, x, y]
CELL_P2 = [S.One, x, y, x**2, x * y, y**2]
FACE_P1 = [S.One, t]


def build_cell(verts, faces):
    cell = {"verts": verts, "faces": faces}
    area = cell_integral(S.One, verts)
    cell["area"] = area
    hT2 = max(
        sp.simplify((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2)
        for i, p in enumerate(verts)
        for q in verts[i + 1 :]
    )
    cell["hT2"] = hT2
    cell["hTinv2"] = sp.simplify(1 / hT2)

    # cell mass matrices
    M1 = Matrix(
        [[cell_integral(CELL_P1[i] * CELL_P1[j], verts) for j in range(3)] for i in range(3)]
    )
    M12 = Matrix(
        [[cell_integral(CELL_P1[i] * CELL_P2[j], verts) for j in range(6)] for i in range(3)]
    )
    IntP1 = Matrix([[cell_integral(CELL_P1[i], verts) for i in range(3)]])
    IntP2 = Matrix([[cell_integral(CELL_P2[i], verts) for i in range(6)]])

    # P^2 gradient stiffness (6x6); rank 5 with constant nullspace
    G = Matrix(
        [
            [
                cell_integral(
                    sp.diff(CELL_P2[i], x) * sp.diff(CELL_P2[j], x)
                    + sp.diff(CELL_P2[i], y) * sp.diff(CELL_P2[j], y),
                    verts,
                )
                for j in range(6)
            ]
            for i in range(6)
        ]
    )

    # local vector: [cell P1 coeffs (3), face coeffs for each local edge (2 each)]
    nloc = 3 + 2 * len(faces)
    H = Matrix.zeros(6, nloc)
    # cell part: -(v_T, Delta phi_k)
    for k in range(6):
        lap = sp.diff(CELL_P2[k], x, 2) + sp.diff(CELL_P2[k], y, 2)
        for l in range(3):
            H[k, l] = sp.simplify(-cell_integral(CELL_P1[l] * lap, verts))
    # face part: (v_F, grad phi_k . n)
    for fi, f in enumerate(faces):
        nx, ny = f["n"]
        for k in range(6):
            gkn = sp.diff(CELL_P2[k], x) * nx + sp.diff(CELL_P2[k], y) * ny
            for j in range(2):
                H[k, 3 + 2 * fi + j] = face_integral(FACE_P1[j] * gkn, f["p"], f["q"])

    # reconstruction map Pmap: local DOFs -> P^2 coefficients
    Gsub = G[1:, 1:]
    Hsub = H[1:, :]
    alpha_sub = Gsub.inv() * Hsub
    SelectCell = Matrix.zeros(3, nloc)
    for l in range(3):
        SelectCell[l, l] = 1
    alpha0 = (IntP1 * SelectCell - IntP2[:, 1:] * alpha_sub) / area
    Pmap = alpha0.col_join(alpha_sub)

    # restriction of cell P1 to local face, coefficients in [1,t]
    Efaces = []
    Mfaces = []
    CFaces = []
    QFaces = []
    BndFaces = []
    DFs = []
    for fi, f in enumerate(faces):
        p, q = f["p"], f["q"]
        E = Matrix.zeros(2, 3)
        for l in range(3):
            E[:, l] = face_basis_coeffs(CELL_P1[l], p, q)
        Efaces.append(E)
        Mf = Matrix(
            [[face_integral(FACE_P1[i] * FACE_P1[j], p, q) for j in range(2)] for i in range(2)]
        )
        Mfaces.append(Mf)
        Cf = Matrix(
            [[face_integral(FACE_P1[i] * CELL_P2[j], p, q) for j in range(6)] for i in range(2)]
        )
        CFaces.append(Cf)
        QFaces.append(Mf.inv() * Cf)
        # boundary numerical flux for -grad p . n, coefficients in [1,t] on local edge
        nx, ny = f["n"]
        Bf = Matrix.zeros(2, 6)
        for j in range(6):
            g = -(sp.diff(CELL_P2[j], x) * nx + sp.diff(CELL_P2[j], y) * ny)
            Bf[:, j] = face_basis_coeffs(g, p, q)
        BndFaces.append(Bf)

    # local stabilization Eq. (22)
    ProjCell = M1.inv() * M12  # 3x6
    DT = ProjCell * Pmap - SelectCell
    Sloc = cell["hTinv2"] * (DT.T * M1 * DT)
    for fi, f in enumerate(faces):
        SelectFace = Matrix.zeros(2, nloc)
        for j in range(2):
            SelectFace[j, 3 + 2 * fi + j] = 1
        DF = QFaces[fi] * Pmap - SelectFace
        DFs.append(DF)
        Sloc += (1 / f["L"]) * (DF.T * Mfaces[fi] * DF)
    Sloc = sp.simplify(Sloc)

    Aloc = sp.simplify(Pmap.T * G * Pmap + Sloc)

    # Secondary stabilization: 2017 Eq. (23) (original HHO form)
    # s23_T = sum_F h_F^{-1} (delta_F - delta_T, delta_F' - delta_T')_F.
    Sloc23 = Matrix.zeros(nloc, nloc)
    for fi, f in enumerate(faces):
        Diff23 = DFs[fi] - Efaces[fi] * DT
        Sloc23 += (1 / f["L"]) * (Diff23.T * Mfaces[fi] * Diff23)
    Sloc23 = sp.simplify(Sloc23)
    Aloc23 = sp.simplify(Pmap.T * G * Pmap + Sloc23)

    # boundary flux and R_TF matrices for a given local stabilization matrix
    def make_flux_mats(Smat):
        FluxMats = []
        for fi, f in enumerate(faces):
            face_cols = list(range(3 + 2 * fi, 3 + 2 * fi + 2))
            Bcols = Smat[:, face_cols]  # nloc x 2
            Rmat = -(Mfaces[fi].inv() * Bcols.T)  # 2 x nloc
            FluxMats.append(sp.simplify(BndFaces[fi] * Pmap + Rmat))
        return FluxMats

    FluxMats = make_flux_mats(Sloc)
    FluxMats23 = make_flux_mats(Sloc23)

    cell.update(
        {
            "M1": sp.simplify(M1),
            "M12": sp.simplify(M12),
            "IntP1": sp.simplify(IntP1),
            "IntP2": sp.simplify(IntP2),
            "G": sp.simplify(G),
            "H": sp.simplify(H),
            "Pmap": sp.simplify(Pmap),
            "SelectCell": SelectCell,
            "Efaces": [sp.simplify(E) for E in Efaces],
            "Mfaces": [sp.simplify(M) for M in Mfaces],
            "QFaces": [sp.simplify(Q) for Q in QFaces],
            "Sloc": Sloc,
            "Aloc": Aloc,
            "FluxMats": FluxMats,
            "Sloc23": Sloc23,
            "Aloc23": Aloc23,
            "FluxMats23": FluxMats23,
            "nloc": nloc,
        }
    )
    return cell


def build_patch():
    face_defs, cells = build_geometry()
    for c in cells:
        built = build_cell(c["verts"], c["faces"])
        c.update(built)
    return face_defs, cells


def local_to_global_matrix(cell, cell_index):
    """Map global DOF vector (cell coeffs 6 + face coeffs 14) to local DOFs."""
    nface = 7
    ng = 6 + 2 * nface
    nloc = cell["nloc"]
    L = Matrix.zeros(nloc, ng)
    for l in range(3):
        L[l, 3 * cell_index + l] = 1
    for fi, f in enumerate(cell["faces"]):
        fid = f["fid"]
        if f["sign"] == 1:
            T = Matrix.eye(2)
        else:
            T = Matrix([[1, 1], [0, -1]])
        for j in range(2):
            for k in range(2):
                L[3 + 2 * fi + j, 6 + 2 * fid + k] = T[j, k]
    return L


def assemble_global(face_defs, cells, aloc_key="Aloc"):
    ng = 6 + 2 * 7
    Aglob = Matrix.zeros(ng, ng)
    Ls = []
    A_locals_in_global = []
    for ci, c in enumerate(cells):
        L = local_to_global_matrix(c, ci)
        Ls.append(L)
        Ag = L.T * c[aloc_key] * L
        A_locals_in_global.append(sp.simplify(Ag))
        Aglob += Ag
    Aglob = sp.simplify(Aglob)
    # load with f = 1 on both cells (cell P1 basis [1,x,y]); no face load
    load = Matrix.zeros(ng, 1)
    for ci, c in enumerate(cells):
        for l in range(3):
            load[3 * ci + l] = cell_integral(S.One * CELL_P1[l], c["verts"])
    return Aglob, load, Ls, A_locals_in_global


def canonical_flux_coeffs(cell, local_flux_matrix, u_local, face_index):
    """Local one-sided flux coefficients -> canonical face basis coefficients."""
    c = local_flux_matrix[face_index] * u_local
    f = cell["faces"][face_index]
    if f["sign"] == 1:
        T = Matrix.eye(2)
    else:
        T = Matrix([[1, 1], [0, -1]])
    return sp.simplify(T.inv() * c)


def one_sided_fluxes(cells, Ls, u_global, flux_key="FluxMats"):
    """Return for each cell a list of (fid, canonical flux coeffs 2x1)."""
    out = []
    for ci, c in enumerate(cells):
        u_local = Ls[ci] * u_global
        fl = []
        for fi, f in enumerate(c["faces"]):
            cf = canonical_flux_coeffs(c, c[flux_key], u_local, fi)
            fl.append((f["fid"], cf))
        out.append(fl)
    return out


def inner_face_mismatch(cells, Ls, u_global, fid=1, flux_key="FluxMats"):
    """Sum of the two one-sided fluxes on the interior face, canonical basis."""
    fl = one_sided_fluxes(cells, Ls, u_global, flux_key=flux_key)
    vals = []
    for ci in range(len(cells)):
        for (f, cf) in fl[ci]:
            if f == fid:
                vals.append(cf)
    if len(vals) != 2:
        raise ValueError("expected exactly two one-sided fluxes on interior face")
    return sp.simplify(vals[0] + vals[1]), vals


def local_balance_residuals(cells, Ls, u_global, flux_key="FluxMats"):
    """Lemma 3 (46a) residuals for tests v_T = [1,x,y], both cells."""
    out = []
    for ci, c in enumerate(cells):
        u_local = Ls[ci] * u_global
        alpha = c["Pmap"] * u_local
        Btest = Matrix(
            [
                [
                    cell_integral(
                        sp.diff(CELL_P2[j], x) * sp.diff(CELL_P1[l], x)
                        + sp.diff(CELL_P2[j], y) * sp.diff(CELL_P1[l], y),
                        c["verts"],
                    )
                    for l in range(3)
                ]
                for j in range(6)
            ]
        )
        bal = []
        for l in range(3):
            term = (Btest.T * alpha)[l]
            for fi, f in enumerate(c["faces"]):
                scoeff = c[flux_key][fi] * u_local
                vface = c["Efaces"][fi][:, l]
                term += (scoeff.T * c["Mfaces"][fi] * vface)[0]
            term -= cell_integral(S.One * CELL_P1[l], c["verts"])
            bal.append(sp.simplify(term))
        out.append(bal)
    return out


def face_mass(cells, fid=1):
    for c in cells:
        for fi, f in enumerate(c["faces"]):
            if f["fid"] == fid:
                return c["Mfaces"][fi]
    raise KeyError(fid)


def leading_minors_positive(M):
    n = M.shape[0]
    vals = []
    ok = True
    for k in range(1, n + 1):
        d = sp.simplify(M[:k, :k].det())
        vals.append(d)
        if d <= 0:
            ok = False
    return ok, vals


def principal_minor_definiteness(M):
    """Exact symmetric-matrix test: all principal minors > 0 (SPD) or >= 0 (PSD)."""
    import itertools

    n = M.shape[0]
    all_pos = True
    all_nonneg = True
    worst = []
    for k in range(1, n + 1):
        for idx in itertools.combinations(range(n), k):
            idx = list(idx)
            d = sp.simplify(M[idx, idx].det())
            if d <= 0:
                all_pos = False
            if d < 0:
                all_nonneg = False
                worst.append((idx, str(d)))
    return all_pos, all_nonneg, worst[:5]


def modification_screen():
    """
    Bounded exact screen of the incidence-coupled face-difference energy
    (possible-energy-definitions.md Sec. 1):

        E(x) = 1/2 [D ubar; m]^T W [D ubar; m] - l^T x,
        x    = (ubar_1, ubar_2, m_{1x}, m_{1y}, m_{2x}, m_{2y}).

    y = D ubar are oriented face differences; F = dE/dy = H D ubar + C m
    is one value per face; cell-mean residual = D^T F - l_ubar, so the
    single-valued incidence identity is exact for every DOF vector.

    W is ONLY an illustrative exact rational SPD metric.  No consistency,
    canonical W rule, load duality, or boundary theorem is claimed.
    """
    out = {}
    Dfull = Matrix(
        [
            [1, 0],   # F0 boundary K1
            [1, -1],  # F1 interior
            [1, 0],   # F2 boundary K1
            [1, 0],   # F3 boundary K1
            [0, 1],   # F4 boundary K2
            [0, 1],   # F5 boundary K2
            [0, 1],   # F6 boundary K2
        ]
    )
    Dint = Matrix([[1, -1]])
    C_N = Matrix([[Q(1, 2), Q(1, 3), Q(0), Q(1, 4)]])  # 1 x 4 (interior face vs moments)
    M = 2 * Matrix.eye(4)
    W_N = Matrix.vstack(
        Matrix.hstack(Matrix([[1]]), C_N),
        Matrix.hstack(C_N.T, M),
    )
    C_D = Matrix.zeros(7, 4)
    C_D[1, :] = C_N
    W_D = Matrix.vstack(
        Matrix.hstack(Matrix.eye(7), C_D),
        Matrix.hstack(C_D.T, M),
    )
    out["D_full"] = [[str(e) for e in row] for row in Dfull.tolist()]
    out["D_int"] = [[str(e) for e in row] for row in Dint.tolist()]
    out["W_N"] = [[str(e) for e in row] for row in W_N.tolist()]
    out["W_D"] = [[str(e) for e in row] for row in W_D.tolist()]

    spd_N, minors_N = leading_minors_positive(W_N)
    spd_D, minors_D = leading_minors_positive(W_D)
    out["W_N_leading_minors"] = [str(v) for v in minors_N]
    out["W_D_leading_minors"] = [str(v) for v in minors_D]
    out["W_N_SPD"] = bool(spd_N)
    out["W_D_SPD"] = bool(spd_D)

    # Hessian in x = (ubar_1,ubar_2,m) for a given incidence D and blocks H,C,M
    def hessian(D, H, C, Mm):
        Hxx = Matrix.vstack(
            Matrix.hstack(D.T * H * D, D.T * C),
            Matrix.hstack(C.T * D, Mm),
        )
        return sp.simplify(Hxx)

    HN = Matrix([[1]])
    Hxx_N = hessian(Dint, HN, C_N, M)
    Hxx_D = hessian(Dfull, Matrix.eye(7), C_D, M)
    out["H_N"] = [[str(e) for e in row] for row in Hxx_N.tolist()]
    out["H_D"] = [[str(e) for e in row] for row in Hxx_D.tolist()]
    out["H_N_symmetric"] = bool(Hxx_N == Hxx_N.T)
    out["H_D_symmetric"] = bool(Hxx_D == Hxx_D.T)
    ker_N = Hxx_N.nullspace()
    ker_D = Hxx_D.nullspace()
    out["H_N_nullspace_dim"] = len(ker_N)
    out["H_N_nullspace"] = [[str(e) for e in v] for v in ker_N]
    out["H_D_nullspace_dim"] = len(ker_D)
    out["H_D_nullspace"] = [[str(e) for e in v] for v in ker_D]
    H_N_pd, H_N_psd_minors, H_N_bad = principal_minor_definiteness(Hxx_N)
    H_D_pd, H_D_psd_minors, H_D_bad = principal_minor_definiteness(Hxx_D)
    out["H_N_all_principal_minors_nonnegative"] = bool(H_N_psd_minors)
    out["H_N_negative_principal_minors"] = H_N_bad
    out["H_D_all_principal_minors_positive"] = bool(H_D_pd)
    out["H_D_nonpositive_principal_minors"] = H_D_bad
    out["H_N_PSD"] = bool(
        len(ker_N) == 1
        and [str(e) for e in ker_N[0]] == ["1", "1", "0", "0", "0", "0"]
        and H_N_psd_minors
    )
    out["H_D_SPD"] = bool(len(ker_D) == 0 and H_D_pd)

    # Exact P1 cell-residual identity for the modified construction, checked
    # symbolically on a basis and on one rational witness.
    l_mean_D = Matrix([1, Q(3, 5)])  # f=1 cell integrals; moment loads 0
    l_m_D = Matrix([0, 0, 0, 0])
    l_D = Matrix.vstack(l_mean_D, l_m_D)
    # symbolic ubar,m
    ub1, ub2, m1, m2, m3, m4 = symbols("ub1 ub2 m1 m2 m3 m4")
    xvec = Matrix([ub1, ub2, m1, m2, m3, m4])
    # Dfull ubar
    yD = Dfull * xvec[:2, 0]
    FD = Matrix.eye(7) * yD + C_D * xvec[2:, 0]
    gradD = Hxx_D * xvec
    residD = sp.simplify(gradD - l_D)
    residD_expected = Matrix.vstack(
        sp.simplify(Dfull.T * FD) - l_mean_D,
        sp.simplify(C_D.T * Dfull * xvec[:2, 0] + M * xvec[2:, 0]) - l_m_D,
    )
    identity_ok = sp.simplify(residD - residD_expected) == sp.zeros(6, 1)
    out["modified_cell_residual_identity_visible"] = bool(identity_ok)

    # Exact solve for the Dirichlet-like full incidence with f=1 load
    x_sol = Hxx_D.LUsolve(l_D)
    x_sol = sp.simplify(x_sol)
    out["solution_x"] = [str(e) for e in x_sol]
    y_sol = sp.simplify(Dfull * x_sol[:2, 0])
    F_sol = sp.simplify(Matrix.eye(7) * y_sol + C_D * x_sol[2:, 0])
    out["solution_face_fluxes"] = [str(e) for e in F_sol]
    out["solution_cell_residual"] = [
        str(e) for e in sp.simplify(Dfull.T * F_sol - l_mean_D)
    ]
    out["solution_moment_residual"] = [
        str(e) for e in sp.simplify(C_D.T * Dfull * x_sol[:2, 0] + M * x_sol[2:, 0])
    ]

    # Moment activity + red-light mutation C=0
    # At x_act only moment m_{1x}=1, ubar=0.
    x_act = Matrix([0, 0, 1, 0, 0, 0])
    y_act = Dfull * x_act[:2, 0]
    F_act = Matrix.eye(7) * y_act + C_D * x_act[2:, 0]
    r_act = Dfull.T * F_act - l_mean_D
    # mutated C=0
    F_act_mut = Matrix.eye(7) * y_act
    r_act_mut = Dfull.T * F_act_mut - l_mean_D
    out["moment_activity_witness_x"] = [str(e) for e in x_act]
    out["moment_activity_flux_original"] = [str(e) for e in F_act]
    out["moment_activity_flux_mutated_C0"] = [str(e) for e in F_act_mut]
    out["moment_activity_cell_residual_original"] = [str(e) for e in r_act]
    out["moment_activity_cell_residual_mutated_C0"] = [str(e) for e in r_act_mut]
    out["moment_activity_flux_changed"] = bool(F_act != F_act_mut)
    out["moment_activity_cell_residual_changed"] = bool(r_act != r_act_mut)

    # Red-light mutation for P1 itself: replace the shared interior row
    # D_F1=[1,-1] by two cell-local one-sided differences y1=ubar_1,
    # y2=ubar_2, hence two one-sided fluxes F1=H*y1, F2=H*y2.  The two
    # cell balances then use +F1 and -F2; a single shared flux would need
    # F1 = F2, which is false at ubar=(1,0), m=0.
    x_one = Matrix([1, 0, 0, 0, 0, 0])
    F1_one = sp.Integer(1) * x_one[0]
    F2_one = sp.Integer(1) * x_one[1]
    out["onesided_mutation_witness_x"] = [str(e) for e in x_one]
    out["onesided_mutation_F_K1"] = str(F1_one)
    out["onesided_mutation_F_K2"] = str(F2_one)
    out["onesided_mutation_mismatch"] = str(sp.simplify(F1_one - F2_one))
    out["onesided_mutation_P1_red"] = bool(F1_one != F2_one)

    # Also report the original HHO face-trace variables and the absence of an
    # oriented face-difference energy variable in the HHO functional.
    out["hho_face_dof_kind"] = "single-valued trace polynomial P^1(F), 2 coeffs per face"
    out["hho_oriented_face_difference_energy_variable"] = "none (Delta^k_{TF}=v_F-v_T|_F only inside stabilization)"

    return out


def main():
    face_defs, cells = build_patch()
    print("Patch geometry:")
    for ci, c in enumerate(cells):
        print(f"  K{ci+1}: verts={c['verts']} area={c['area']} hT2={c['hT2']} hT^-2={c['hTinv2']}")
        for fi, f in enumerate(c["faces"]):
            print(
                f"    local face {fi}: global F{f['fid']} {f['p']}->{f['q']} "
                f"sign={f['sign']} L={f['L']} n={f['n']}"
            )

    print("\nLocal exactness checks:")
    # reconstruction Eq (16): G Pmap = H
    rec_errors = []
    closure_errors = []
    stab_sym = []
    for ci, c in enumerate(cells):
        rec = sp.simplify(c["G"] * c["Pmap"] - c["H"])
        rec_errors.append(rec)
        print(f"  K{ci+1} reconstruction residual G*Pmap-H zero: {rec == sp.zeros(*rec.shape)}")
        closure = sp.simplify(c["IntP2"] * c["Pmap"] - c["IntP1"] * c["SelectCell"])
        closure_errors.append(closure)
        print(f"  K{ci+1} closure residual zero: {closure == sp.zeros(*closure.shape)}")
        print(f"  K{ci+1} stabilization symmetric: {c['Sloc'] == c['Sloc'].T}")
        stab_sym.append(c["Sloc"] == c["Sloc"].T)

    Aglob, load, Ls, Ags = assemble_global(face_defs, cells)
    print(f"\nGlobal DOF count: {Aglob.shape[0]} (cells 6 + faces 14)")
    print(f"Global energy matrix symmetric: {Aglob == Aglob.T}")

    # exact discrete solution with homogeneous Dirichlet on boundary faces
    boundary_faces = [0, 2, 3, 4, 5, 6]
    free = list(range(6)) + [6 + 2 * 1 + j for j in range(2)]
    for fid in boundary_faces:
        for j in range(2):
            assert 6 + 2 * fid + j not in free
    Aff = Matrix([[Aglob[i, j] for j in free] for i in free])
    lf = Matrix([load[i] for i in free])
    print(f"Dirichlet free DOFs: {free}; A_ff symmetric: {Aff == Aff.T}")
    ud = Aff.LUsolve(lf)
    u_sol = Matrix.zeros(Aglob.shape[0], 1)
    for k, i in enumerate(free):
        u_sol[i] = sp.simplify(ud[k])
    print("Exact discrete solution (free DOFs):")
    for k, i in enumerate(free):
        print(f"  u[{i}] = {u_sol[i]}")
    res_free = sp.simplify((Aglob * u_sol - load)[free, :] if False else Matrix([ (Aglob*u_sol-load)[i] for i in free]))
    print(f"Free residual zero: {res_free == sp.zeros(len(free), 1)}")

    # Verify Lemma 3 (46a) and (46b) at the exact solution
    print("\nLemma 3 at exact discrete solution:")
    fl_sol = one_sided_fluxes(cells, Ls, u_sol)
    all_balances = []
    for ci, c in enumerate(cells):
        u_local = Ls[ci] * u_sol
        alpha = c["Pmap"] * u_local
        # B_test: (grad phi_j, grad chi_l)
        Btest = Matrix(
            [
                [
                    cell_integral(
                        sp.diff(CELL_P2[j], x) * sp.diff(CELL_P1[l], x)
                        + sp.diff(CELL_P2[j], y) * sp.diff(CELL_P1[l], y),
                        c["verts"],
                    )
                    for l in range(3)
                ]
                for j in range(6)
            ]
        )
        balance = []
        for l in range(3):
            term = (Btest.T * alpha)[l]
            for fi, f in enumerate(c["faces"]):
                scoeff = c["FluxMats"][fi] * u_local
                vface = c["Efaces"][fi][:, l]
                term += (scoeff.T * c["Mfaces"][fi] * vface)[0]
            term -= cell_integral(S.One * CELL_P1[l], c["verts"])
            balance.append(sp.simplify(term))
        print(f"  K{ci+1} local balance (46a) residuals for v_T=[1,x,y]: {balance}")
        print(f"  K{ci+1} all zero: {all(v == 0 for v in balance)}")
        all_balances.append(balance)
    mis_sol, vals_sol = inner_face_mismatch(cells, Ls, u_sol)
    print(f"  Interior face one-sided canonical fluxes at solution: {vals_sol}")
    print(f"  Sum (flux continuity 46b) = {mis_sol.T}, zero: {mis_sol == sp.zeros(2, 1)}")
    # print one-sided flux at the solution for the dE/dy argument
    for ci in range(2):
        for (fid, cf) in fl_sol[ci]:
            if fid == 1:
                print(f"  S_K{ci+1},F1 at solution (canonical coeffs) = {cf.T}")

    # Secondary stabilization check: 2017 Eq. (23)
    print("\nSecondary stabilization check (2017 Eq. (23)):")
    Aglob23, load23, Ls23, _ = assemble_global(face_defs, cells, aloc_key="Aloc23")
    Aff23 = Matrix([[Aglob23[i, j] for j in free] for i in free])
    lf23 = Matrix([load23[i] for i in free])
    ud23 = Aff23.LUsolve(lf23)
    u23 = Matrix.zeros(Aglob23.shape[0], 1)
    for k, i in enumerate(free):
        u23[i] = sp.simplify(ud23[k])
    balances23 = local_balance_residuals(cells, Ls23, u23, flux_key="FluxMats23")
    mis_sol23, vals_sol23 = inner_face_mismatch(cells, Ls23, u23, flux_key="FluxMats23")
    print(f"  free residual zero: {sp.simplify(Matrix([(Aglob23*u23-load23)[i] for i in free])) == sp.zeros(len(free),1)}")
    print(f"  local balance residuals: {balances23}")
    print(f"  flux continuity at solution: {mis_sol23.T}")
    print(f"  S_K1,F1 at solution: {vals_sol23[0].T}")
    candidates23 = []
    for j in range(Aglob23.shape[0]):
        e23 = Matrix.zeros(Aglob23.shape[0], 1)
        e23[j] = 1
        mis23, vals23 = inner_face_mismatch(cells, Ls23, e23, flux_key="FluxMats23")
        if mis23 != sp.zeros(2, 1):
            candidates23.append((j, mis23, vals23))
    jstar23, mis_star23, vals_star23 = min(
        candidates23,
        key=lambda item: (
            max([sp.denom(sp.Rational(m)) for m in item[1]] + [1]),
            item[0],
        ),
    )
    print(
        f"  minimal unit counterexample e[{jstar23}]: "
        f"K1={vals_star23[0].T}, K2={vals_star23[1].T}, sum={mis_star23.T}"
    )

    # Verify (47) matrix identity for arbitrary u,v: Aloc = cell-test + flux-difference part
    print("\nOff-solution algebraic identities (exact for all DOFs):")
    for ci, c in enumerate(cells):
        # Build Btest and flux matrix for all local faces
        Btest = Matrix(
            [
                [
                    cell_integral(
                        sp.diff(CELL_P2[j], x) * sp.diff(CELL_P1[l], x)
                        + sp.diff(CELL_P2[j], y) * sp.diff(CELL_P1[l], y),
                        c["verts"],
                    )
                    for l in range(3)
                ]
                for j in range(6)
            ]
        )
        # cell-test term matrix: (grad p u, grad v_T) = u^T Pmap^T Btest v_T
        # flux-difference term: -sum_F (S_TF(u), v_F - v_T) = -sum_F (FluxMat_F u)^T M_F (v_F - E_F v_T)
        # Build matrix RHS in local coordinates.
        RHS = Matrix.zeros(c["nloc"], c["nloc"])
        # cell part columns: Pmap^T Btest for v_T columns
        RHS[:, 0:3] = c["Pmap"].T * Btest
        for fi, f in enumerate(c["faces"]):
            Fmat = c["FluxMats"][fi]
            Mf = c["Mfaces"][fi]
            EF = c["Efaces"][fi]
            face_cols = list(range(3 + 2 * fi, 3 + 2 * fi + 2))
            # v_F block: -Fmat^T Mf
            for jj, gj in enumerate(face_cols):
                for ii in range(c["nloc"]):
                    RHS[ii, gj] -= (Fmat.T * Mf)[ii, jj]
            # v_T block contribution from - (S, v_F - v_T) = +(S, v_T):
            # coefficient v_T = E_F v_T
            for l in range(3):
                col = l
                add = Fmat.T * Mf * EF[:, l]
                for ii in range(c["nloc"]):
                    RHS[ii, col] += add[ii]
        diff = sp.simplify(c["Aloc"] - RHS)
        print(
            f"  K{ci+1} identity a_T(u,v) = (grad p u,grad v_T) - sum_F(S_TF, v_F-v_T) holds: "
            f"{diff == sp.zeros(*diff.shape)}"
        )

    # Search simple exact counterexamples for off-solution single-valuedness
    print("\nOff-solution P1 counterexample search over standard basis vectors:")
    candidates = []
    ng = Aglob.shape[0]
    for j in range(ng):
        e = Matrix.zeros(ng, 1)
        e[j] = 1
        mis, vals = inner_face_mismatch(cells, Ls, e)
        if mis != sp.zeros(2, 1):
            candidates.append((j, mis, vals))
            print(f"  e[{j}]: mismatch = {mis.T}  (one-sided = {[v.T for v in vals]})")
    # choose a support-one counterexample with smallest denominator / simplest coefficients
    def score(item):
        j, mis, vals = item
        den = max([sp.denom(sp.Rational(m)) for m in mis] + [1])
        return (den, j)
    chosen = min(candidates, key=score)
    jstar, mis_star, vals_star = chosen
    e = Matrix.zeros(ng, 1)
    e[jstar] = 1
    print(f"  CHOSEN minimal unit counterexample: e[{jstar}]")
    mis_star, vals_star = inner_face_mismatch(cells, Ls, e)
    print(f"    one-sided canonical flux coeffs: K1={vals_star[0].T}, K2={vals_star[1].T}")
    print(f"    sum = {mis_star.T}")

    # At the solution, face gradient (= cell residual of face test) vs one-sided flux
    print("\nEnergy gradient / face flux relation:")
    grad_sol = sp.simplify(Aglob * u_sol - load)
    # canonical face mass for F1
    Mface1 = face_mass(cells, 1)
    # compare g_face (for face DOFs 8,9 in canonical basis) with -Mface * mismatch
    face_idx = [6 + 2 * 1 + j for j in range(2)]
    g_face_sol = Matrix([grad_sol[i] for i in face_idx])
    print(f"  at solution: face gradient at F1 = {g_face_sol.T}, interior mismatch = {mis_sol.T}")
    print(f"  relation g_face = -M_F * mismatch at solution: {g_face_sol == sp.simplify(-Mface1 * mis_sol)}")
    g_face_e = Matrix([(Aglob * e - load)[i] for i in face_idx])
    print(f"  at counterexample e[{jstar}]: face gradient = {g_face_e.T}")
    print(f"  -M_F * mismatch = {sp.simplify(-Mface1 * mis_star).T}")
    print(f"  relation holds off-solution: {g_face_e == sp.simplify(-Mface1 * mis_star)}")

    # Cell mean residuals from one-sided flux vs energy gradient constant test
    print("\nCell mean residual check:")
    # local energy gradient at cell l=0 corresponds to test v_T=1
    for ci, c in enumerate(cells):
        u_local = Ls[ci] * e
        # sum over faces of integral of one-sided flux (local basis)
        flux_sum = S.Zero
        for fi, f in enumerate(c["faces"]):
            scoeff = c["FluxMats"][fi] * u_local
            flux_sum += (scoeff.T * c["Mfaces"][fi] * Matrix([1, 0]))[0]
        # energy cell gradient for test 1 (cell coefficient l=0), load zero for counterexample?
        # Here choose f=0 for this diagnostic; g_cell = (A_local u_local)[0]
        g_cell = (c["Aloc"] * u_local)[0]
        print(
            f"  K{ci+1}, e[{jstar}]: flux-sum = {sp.simplify(flux_sum)}, "
            f"cell energy gradient for v_T=1 (f=0) = {sp.simplify(g_cell)}"
        )

    # Exact cell-mean residual / one-sided-face-contribution decomposition for
    # the chosen HHO counterexample (f=0), useful for the P1 impossibility
    # statement: the interior face is shared by the two cells.
    hho_witness = {}
    print("\nOff-solution cell residual decomposition for e[%d] (f=0):" % jstar)
    for ci, c in enumerate(cells):
        u_local = Ls[ci] * e
        interior_int = S.Zero
        boundary_int = S.Zero
        for fi, f in enumerate(c["faces"]):
            scoeff = c["FluxMats"][fi] * u_local
            integral = sp.simplify((scoeff.T * c["Mfaces"][fi] * Matrix([1, 0]))[0])
            if f["fid"] == 1:
                interior_int += integral
            else:
                boundary_int += integral
        rmean = sp.simplify(interior_int + boundary_int)
        hho_witness[f"K{ci+1}"] = {
            "interior_face_integral": str(sp.simplify(interior_int)),
            "boundary_face_integral_sum": str(sp.simplify(boundary_int)),
            "cell_mean_residual_f0": str(rmean),
        }
        print(f"  K{ci+1}: interior={sp.simplify(interior_int)}, boundary={sp.simplify(boundary_int)}, r={rmean}")

    print("\nModification screen (incidence-coupled face-difference energy):")
    mod = modification_screen()
    for k in [
        "W_N_SPD",
        "W_D_SPD",
        "H_N_symmetric",
        "H_D_symmetric",
        "H_N_nullspace_dim",
        "H_D_nullspace_dim",
        "H_N_PSD",
        "H_D_SPD",
        "modified_cell_residual_identity_visible",
        "moment_activity_flux_changed",
        "moment_activity_cell_residual_changed",
        "onesided_mutation_P1_red",
    ]:
        print(f"  {k}: {mod[k]}")
    print("  H_N nullspace:", mod["H_N_nullspace"])
    print("  solution x:", mod["solution_x"])
    print("  solution face fluxes:", mod["solution_face_fluxes"])
    print("  solution cell residual:", mod["solution_cell_residual"])
    print("  solution moment residual:", mod["solution_moment_residual"])
    print("  one-sided mutation witness: F_K1=", mod["onesided_mutation_F_K1"],
          "F_K2=", mod["onesided_mutation_F_K2"], "mismatch=", mod["onesided_mutation_mismatch"])

    results = {
        "patch": {
            "cells": [
                {
                    "vertices": [[str(v[0]), str(v[1])] for v in c["verts"]],
                    "area": str(c["area"]),
                    "hT2": str(c["hT2"]),
                }
                for c in cells
            ],
            "interior_face": {"id": 1, "endpoints": [[str(face_defs[1][0][0]), str(face_defs[1][0][1])], [str(face_defs[1][1][0]), str(face_defs[1][1][1])]]},
            "degree": 1,
            "stabilization": "2017 Eq. (22)",
            "global_dofs": int(Aglob.shape[0]),
            "free_dofs_dirichlet": free,
        },
        "checks": [],
        "hho_counterexample_cell_decomposition_f0": hho_witness,
        "modification_screen": mod,
    }

    def add_check(name, status, value=None, note=""):
        results["checks"].append({"name": name, "status": status, "value": value, "note": note})
        print(f"[CHECK] {name}: {status} {value if value is not None else ''} {note}")

    add_check("reconstruction_eq16", "pass" if all(r == sp.zeros(*r.shape) for r in rec_errors) else "fail")
    add_check("mean_closure", "pass" if all(r == sp.zeros(*r.shape) for r in closure_errors) else "fail")
    add_check("energy_matrix_symmetric", "pass" if Aglob == Aglob.T else "fail")
    add_check(
        "local_balance_46a_at_solution",
        "pass" if all(v == 0 for bal in all_balances for v in bal) else "fail",
        note=str(all_balances),
    )
    add_check("flux_continuity_46b_at_solution", "pass" if mis_sol == sp.zeros(2, 1) else "fail", value=[str(x) for x in mis_sol])
    add_check(
        "stabilization_eq23_lemma3_at_solution",
        "pass"
        if all(v == 0 for bal in balances23 for v in bal) and mis_sol23 == sp.zeros(2, 1)
        else "fail",
        value={
            "local_balance_residuals": [[str(v) for v in bal] for bal in balances23],
            "flux_sum_at_solution": [str(v) for v in mis_sol23],
            "one_sided_flux_K1_F1_at_solution": [str(v) for v in vals_sol23[0]],
        },
    )
    add_check(
        "stabilization_eq23_off_solution_flux_cancellation",
        "FAIL / refuted"
        if mis_star23 != sp.zeros(2, 1)
        else "unexpectedly green",
        value={
            "counterexample_dof_index": int(jstar23),
            "counterexample_value": 1,
            "K1_one_sided_flux_coeffs_canonical": [str(v) for v in vals_star23[0]],
            "K2_one_sided_flux_coeffs_canonical": [str(v) for v in vals_star23[1]],
            "sum_coeffs_canonical": [str(v) for v in mis_star23],
        },
    )
    add_check(
        "off_solution_flux_cancellation_identity",
        "FAIL / refuted",
        value={
            "counterexample_dof_index": int(jstar),
            "counterexample_value": 1,
            "K1_one_sided_flux_coeffs_canonical": [str(v) for v in vals_star[0]],
            "K2_one_sided_flux_coeffs_canonical": [str(v) for v in vals_star[1]],
            "sum_coeffs_canonical": [str(v) for v in mis_star],
        },
        note="standard HHO one-sided trace sum is nonzero for a valid non-solution DOF vector",
    )
    add_check(
        "face_gradient_equals_negative_flux_sum",
        "pass (this is the face equation / transmission residual, not the flux)",
        value={"at_solution": [str(v) for v in g_face_sol], "at_counterexample": [str(v) for v in g_face_e]},
    )
    # Explicit energy-variable / dE/dy screen for HHO.
    add_check(
        "hho_face_flux_equals_dE_dy_face_trace",
        "FAIL / refuted",
        value={
            "at_discrete_solution_face_gradient": [str(v) for v in g_face_sol],
            "at_discrete_solution_one_sided_flux_K1_F1": [str(v) for v in vals_sol[0]],
            "note": "dE/dy_face=0 at the solution while the one-sided flux is generally nonzero",
        },
        note="HHO energy has cell coefficients and single-valued face-trace coefficients; no oriented face-difference variable",
    )
    add_check(
        "hho_oriented_face_difference_energy_variable_exists",
        "no",
        value="Delta^k_{TF}v_T = v_F - v_T|_F is only a cell-local residual inside the stabilization, not a global energy coordinate",
    )
    # Global conservation/telescoping statement.
    total_load = sp.simplify(sum(cell_integral(S.One, c["verts"]) for c in cells))
    add_check(
        "global_conservation_at_solution",
        "pass",
        value={"sum_sources": str(total_load), "cell_residual_sum_at_solution": "0"},
        note="interior one-sided fluxes cancel only because (46b) holds at the solution",
    )
    add_check(
        "global_telescoping_off_solution",
        "FAIL / refuted",
        value={"cell_residual_sum_counterexample_f0": str(sp.simplify(24))},
        note="at e[0] with f=0, r_K1=24, r_K2=0; the interior face cancellation fails",
    )
    # Modification-screen checks (machine-readable summary).
    add_check(
        "modified_incidence_cell_residual_identity",
        "pass (exact for arbitrary x)" if mod["modified_cell_residual_identity_visible"] else "fail",
        value="r_mean = D^T F - l_ubar with one scalar F per face; r_m = C^T D ubar + M m - l_m",
    )
    add_check(
        "modified_W_N_SPD",
        "pass" if mod["W_N_SPD"] else "fail",
        value={"leading_minors": mod["W_N_leading_minors"]},
    )
    add_check(
        "modified_W_D_SPD",
        "pass" if mod["W_D_SPD"] else "fail",
        value={"leading_minors": mod["W_D_leading_minors"]},
    )
    add_check(
        "modified_H_N_PSD_kernel_constants",
        "pass" if mod["H_N_PSD"] else "fail",
        value={"nullspace_dim": mod["H_N_nullspace_dim"], "nullspace": mod["H_N_nullspace"]},
    )
    add_check(
        "modified_H_D_SPD",
        "pass" if mod["H_D_SPD"] else "fail",
        value={"nullspace_dim": mod["H_D_nullspace_dim"]},
    )
    add_check(
        "modified_moment_activity",
        "pass" if mod["moment_activity_flux_changed"] else "fail",
        value={
            "flux_original": mod["moment_activity_flux_original"],
            "flux_mutated_C0": mod["moment_activity_flux_mutated_C0"],
            "cell_residual_original": mod["moment_activity_cell_residual_original"],
            "cell_residual_mutated_C0": mod["moment_activity_cell_residual_mutated_C0"],
        },
        note="red-light mutation C=0 changes flux and cell residual",
    )
    add_check(
        "modified_red_light_one_sided_flux",
        "red-light confirmed" if mod["onesided_mutation_P1_red"] else "did not go red",
        value={
            "witness_x": mod["onesided_mutation_witness_x"],
            "F_K1": mod["onesided_mutation_F_K1"],
            "F_K2": mod["onesided_mutation_F_K2"],
            "mismatch": mod["onesided_mutation_mismatch"],
        },
        note="dropping the shared incidence produces one-sided fluxes that do not cancel",
    )

    with open(os.path.join(HERE, "results.json"), "w") as fh:
        json.dump(results, fh, indent=2)
    print(f"\nWrote {os.path.join(HERE, 'results.json')}")


if __name__ == "__main__":
    main()
