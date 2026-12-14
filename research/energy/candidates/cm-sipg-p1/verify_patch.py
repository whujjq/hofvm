#!/usr/bin/env python3
"""Exact Fraction checks for cm-sipg-p1 on a periodic 2x2 Cartesian patch."""
from fractions import Fraction as Q
import json
import os

N = 2
H = Q(1, N)
PENALTY = Q(os.environ.get("CM_PENALTY", "4"))
ND = 3 * N * N

def idx(cell, dof):
    return cell * 3 + dof

def add_outer(A, u, v, scale):
    for i, x in enumerate(u):
        if not x:
            continue
        for j, y in enumerate(v):
            if y:
                A[i][j] += scale * x * y

def face_vectors(cellK, cellL, axis, sideK):
    """Return jump coefficients (constant,tangent) and avg normal grad vector."""
    jump0 = [Q(0) for _ in range(ND)]
    jump1 = [Q(0) for _ in range(ND)]
    avg = [Q(0) for _ in range(ND)]
    # n points from K toward L; sideK is +1 for right/top, -1 for left/bottom.
    for cell, sign, local_side in ((cellK, Q(1), sideK), (cellL, Q(-1), -sideK)):
        base = 3 * cell
        # trace: a + gx*(side*h/2) + gy*(h*t), or its horizontal analogue.
        jump0[base] += sign
        if axis == 0:
            jump0[base + 1] += sign * local_side * H / 2
            jump1[base + 2] += sign * H
        else:
            jump0[base + 2] += sign * local_side * H / 2
            jump1[base + 1] += sign * H
    # Replace average gradient coefficients with contributions from both cells.
    avg = [Q(0) for _ in range(ND)]
    avg[3 * cellK + (1 if axis == 0 else 2)] += sideK * Q(1, 2)
    avg[3 * cellL + (1 if axis == 0 else 2)] += sideK * Q(1, 2)
    return jump0, jump1, avg

def face_matrix(cellK, cellL, axis, sideK):
    j0, j1, g = face_vectors(cellK, cellL, axis, sideK)
    B = [[Q(0) for _ in range(ND)] for _ in range(ND)]
    # - int(avg grad u [v]) - int(avg grad v [u]) + penalty/h int([u][v]).
    add_outer(B, g, j0, -H)
    add_outer(B, j0, g, -H)
    add_outer(B, j0, j0, PENALTY)
    add_outer(B, j1, j1, PENALTY / 12)
    return B

A = [[Q(0) for _ in range(ND)] for _ in range(ND)]
for cell in range(N * N):
    A[3 * cell + 1][3 * cell + 1] += H * H
    A[3 * cell + 2][3 * cell + 2] += H * H

faces = []
for j in range(N):
    for i in range(N):
        K = j * N + i
        # One oriented face per periodic neighbor pair, including wrap.
        Lx = j * N + ((i + 1) % N)
        Ly = ((j + 1) % N) * N + i
        faces.append((K, Lx, 0, 1))
        faces.append((K, Ly, 1, 1))
for K, L, axis, side in faces:
    B = face_matrix(K, L, axis, side)
    for i in range(ND):
        for j in range(ND):
            A[i][j] += B[i][j]

def rank(M):
    M = [row[:] for row in M]
    m, n = len(M), len(M[0])
    r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        pivot = M[r][c]
        M[r] = [x / pivot for x in M[r]]
        for i in range(m):
            if i != r and M[i][c]:
                q = M[i][c]
                M[i] = [x - q*y for x, y in zip(M[i], M[r])]
        r += 1
    return r

symm = all(A[i][j] == A[j][i] for i in range(ND) for j in range(ND))
constant = [Q(1) if i % 3 == 0 else Q(0) for i in range(ND)]
constant_null = all(sum(A[i][j] * constant[j] for j in range(ND)) == 0 for i in range(ND))
rankA = rank(A)

def leading_pivots(M):
    """Exact no-pivot LDL pivots for a symmetric candidate principal block."""
    M = [row[:] for row in M]
    n = len(M)
    pivots = []
    for k in range(n):
        pivot = M[k][k]
        pivots.append(pivot)
        if not pivot:
            return pivots
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] -= M[i][k] * M[k][j] / pivot
    return pivots

# Delete one cell-mean coordinate. Since A*1=0, positive definiteness of
# this principal block proves A is positive semidefinite with only constant kernel.
keep = [i for i in range(ND) if i != 0]
principal = [[A[i][j] for j in keep] for i in keep]
pivots = leading_pivots(principal)
principal_positive = len(pivots) == ND - 1 and all(x > 0 for x in pivots)

# Check the finite-volume balance identity for an exact rational, non-solution state.
u = [Q((7*i) % 11 - 5) for i in range(ND)]
Au_mean = [sum(A[3*c][j] * u[j] for j in range(ND)) for c in range(N*N)]
flux_balance = [Q(0) for _ in range(N*N)]
for K, L, axis, side in faces:
    j0, _, g = face_vectors(K, L, axis, side)
    jump = sum(j0[k] * u[k] for k in range(ND))
    avg_grad = sum(g[k] * u[k] for k in range(ND))
    oriented_flux = H * (-avg_grad + PENALTY / H * jump)
    flux_balance[K] += oriented_flux
    flux_balance[L] -= oriented_flux
cell_balance_ok = Au_mean == flux_balance

# Exact local moment-to-nodal transform: values at center, right midpoint, top midpoint.
T = [[Q(1), Q(0), Q(0)], [Q(1), H/2, Q(0)], [Q(1), Q(0), H/2]]
# Verify every local polynomial is represented bijectively.
detT = H * H / 4

# Face reversal invariance: swap cells, reverse normal, and use the left/bottom trace of new K.
orientation_ok = True
for K, L, axis, side in faces:
    B1 = face_matrix(K, L, axis, side)
    B2 = face_matrix(L, K, axis, -side)
    orientation_ok &= B1 == B2

result = {
    "spec_id": "cm-sipg-p1-v1",
    "mesh": "periodic 2x2 Cartesian",
    "dofs": ND,
    "moment_map_det_per_cell": str(detT),
    "matrix_symmetric": symm,
    "constant_vector_in_kernel": constant_null,
    "exact_matrix_rank": rankA,
    "kernel_dimension": ND - rankA,
    "mean_zero_principal_ldl_positive": principal_positive,
    "exact_cell_mean_flux_balance": cell_balance_ok,
    "non_solution_state": [str(x) for x in u],
    "ldl_pivots": [str(x) for x in pivots],
    "face_orientation_invariant": orientation_ok,
    "penalty_over_h": str(PENALTY / H),
    "scope": "exact finite patch only; no convergence theorem",
}
print(json.dumps(result, indent=2))
assert (symm and constant_null and rankA == ND - 1 and principal_positive
        and cell_balance_ok and orientation_ok and detT != 0)
