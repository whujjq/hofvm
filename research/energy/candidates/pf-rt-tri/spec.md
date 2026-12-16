# pf-rt-tri v1 — parameter-free mixed RT/FVE on affine triangular meshes

> `spec_id`: `pf-rt-tri-v1`; version: 1; date: 2026-12-16.
> Locked text (this file is also mirrored in `probe/energy/pf-rt-tri/spec.md`; the
> SHA-256 of the mirror is recorded in the probe `results.json` and `report.md`).
> Boundary: parameter-free direction only. Cell moments are not assumed mandatory
> by the project; in this candidate the cell pressure space is a genuine added
> solution DOF space (polynomial cell moments).

## Scope

- **Meshes:** affine triangular meshes derived from the contract families
  `triangular` and the diagonal triangulations of `kershaw` and `sine` quads
  (two positively oriented triangles per quad), five levels `n = 4, 8, 16, 32, 64`.
  Shape regularity is checked on every mesh. Non-affine quadrilateral cells and
  general polygons are **not** in v1.
- **Coefficient classes:** C1 constant isotropic, C2 constant rotated
  anisotropic (nonzero off-diagonal), C3 smooth uniformly elliptic SPD matrix;
  C4 interface-aligned piecewise constant is out of scope.
- **Boundary partitions:** `dirichlet` (all sides D), `neumann` (all sides N,
  nonhomogeneous, compatibility and zero-mean gauge), `mixed_lr` (left/right D,
  bottom/top N), `mixed_bl` (left/bottom D, right/top N). Nonhomogeneous data
  on both D and N sides.
- **Degree:** `r = 1, 2` implemented; `r = 2` is the target-degree case
  (pressure `P_2`, flux `RT_2`). No polynomial degree or quadrature-order
  parameter is tuned; quadrature orders are fixed by exactness of the
  polynomial degree.

## Discrete unknowns and counts

- **Flux:** on each cell `T`, `q_h|_T in RT_r(T)` (reference triangle:
  `(P_r)^2 + x H_r`). Global face unknowns are shared normal-flux moments
  `q_sigma^i = int_sigma (q.n_sigma) L_i(2t-1) ds`, `i = 0..r`, one set per
  face (H(div)-conforming); local interior flux moments are cell-local. On a
  triangle `dim RT_r = (r+1)(r+3)`, with `3(r+1)` face moments and `r(r+1)`
  interior moments (`r=1`: 8 = 6+2; `r=2`: 15 = 9+6).
- **Pressure / cell moments:** on each cell `T`, `u_h|_T in Q_T = P_r(T)`;
  reference monomial coefficients are the global pressure unknowns, dimension
  `(r+1)(r+2)/2` per cell (`r=1`: 3, `r=2`: 6). These are genuine independent
  solution DOFs in the assembled system (not post-processing).
- **Counts:** on a mesh with `C` triangles and `F` faces, flux DOFs =
  `(r+1)F + C r(r+1)`, pressure DOFs = `C (r+1)(r+2)/2`.

## Energy, constraints and flux

Complementary energy

    E(q) = 1/2 sum_K int_K q . Lambda^{-1} q dx
         = 1/2 sum_K q_K^T W_K q_K,
    (W_K)_{ij} = int_K (Lambda^{-1} phi_j) . phi_i dx.

`W_K` is the exact inverse-diffusion mass matrix on `RT_r(K)` (computed by
exact reference integrals + quadrature for variable `Lambda`); it is SPD for
uniformly elliptic `Lambda` and contains no free parameter. Hard constraints:

    (div q, chi)_K = (f, chi)_K   for all chi in Q_K = div RT_r(K) = P_r(T).

The mixed KKT system is

    W c - B u = -G_D - W c_N,        B^T c = f_r,

where `G_D` is the Dirichlet boundary functional, `c_N` are the prescribed
Neumann boundary face flux moments, `f_r` are the cell-load moments, and the
free flux tests vanish in normal trace on `Gamma_N`. The physical flux is
`q_h = sum_K sum_i c_{K,i} phi_{K,i}` (Piola-mapped RT basis). The single-valued
total face flux is `F_sigma = q_sigma^0 = int_sigma q_h . n_sigma ds`; shared
faces carry one value with opposite outward signs in the two cell balances
(structural identity for arbitrary states, because the face moment is one
global unknown and the two cell signs are opposite).

This is a **mixed complementary-energy FVE** formulation. The preferred
SM-VFVM-style identity `face_flux = dE/d(face difference)` is **not** claimed:
`nabla_q E = Wq = Bu` is the KKT potential, not the physical flux `q`; the
physical flux is the constrained minimizer. The alternative pairing is stated
explicitly and is not silently identified with a face-difference energy.

## Boundary treatment

- **Dirichlet (weak):** add `-<g_D, tau.n>_{Gamma_D}` to the RHS for test
  functions with nonzero normal trace on `Gamma_D`; boundary flux moments on
  `Gamma_D` remain free unknowns.
- **Neumann (essential):** fix boundary face flux moments on `Gamma_N` to
  `q_sigma^i = eps * int_sigma g_N L_i ds` (`eps` is the +/-1 orientation
  between canonical face normal and domain outward normal); test functions
  have zero normal trace on `Gamma_N`; the known flux moments are moved to
  the RHS.
- **Mixed:** apply the two rules on their respective sides simultaneously.
- **Pure Neumann:** impose the compatibility condition
  `int_Omega f - int_{Gamma_N} g_N = 0` (from the data) and the gauge
  `int_Omega u_h dx = 0` by one Lagrange multiplier row/column.

## Parameters (P4)

**Empty.** No penalty, stabilization amplitude, weight, empirical threshold
or fitted constant is present. `W_K` is uniquely defined by `Lambda` and the
RT basis; the RT reference basis and Gauss rules are fixed by exactness of
the polynomial degree; quadrature order is a fixed function of `r` (no
problem-dependent selection). If a future implementation needs a parameter,
it must be moved to the parameter-dependent archive or proved as a closed-form
optimal/geometric estimate.

## Solvability, SPD and ease of solve

- After eliminating the free flux via `W_ff` (SPD), the pressure Schur
  complement is `A = B_f^T W_ff^{-1} B_f`, symmetric PSD. With a nonempty
  Dirichlet boundary it is SPD; for pure Neumann its kernel is exactly the
  global constant pressure mode and the gauge row removes it.
- The implementation solves the sparse symmetric saddle system (free flux +
  pressure [+ gauge multiplier]) with a sparse direct solver; the reduced
  pressure operator and its mass-normalized spectrum are reported on small
  patches. Mesh-uniform condition-number bounds are **not yet proved** (open
  obligation).

## Predicted orders and exactness

- For constant `Lambda` and `u_ex in P_{r+1}`, the exact flux
  `q* = -Lambda grad u_ex` lies in `RT_r`; `div RT_r = P_r` and the L2
  projection onto `Q_K = P_r` make the mixed residual zero. Thus flux is
  reproduced exactly (and pressure exactly when `u_ex in P_r`; otherwise
  `u_h = Pi_r u_ex` with the expected projection error).
- For smooth `u`: mixed RT_r/FVE expected pressure L2 order `r+1`, flux L2
  order `r+1` under standard shape-regularity/regularity assumptions; `r=2`
  is the third-order target case. These are pre-registered expectations; the
  observed convergence rates below are **E1 evidence**, not a theorem.
- Variable `Lambda` (C3): polynomial reproduction is not exact in general;
  convergence is checked numerically; no theorem is claimed in v1.

## Falsifiable checks / red lights

1. `W_K` symmetric and positive definite on every cell in the tested range.
2. Exact flux reproduction for `poly2_iso` / `poly2_aniso` on all four
   boundary cases (`r=1,2`); pressure reproduction for `r=2`.
3. Cell balance `sum_{faces} s F_sigma - int_K f` at the solution and the
   harness arbitrary-DOF balance identity.
4. Single-valued face flux/antisymmetric two-cell signs for arbitrary states.
5. Pure Neumann kernel (`dim ker A = 1`, mass-normalized second eigenvalue
   positive) and zero-mean gauge; Dirichlet/mixed reduced operator SPD.
6. Boundary sign mutations (flip one Neumann/Dirichlet datum sign) and
   arbitrary pressure perturbation must turn conservation/reproduction red.
7. No tuning parameter in the specification; parameter registry empty.

## Out of scope / honest limitations

- No general non-affine quadrilateral or polygonal cells; no 3D; no C4
  interface-discontinuous coefficients in v1.
- No proved error theorem yet; no uniform condition-number proof; no fresh
  physical-operator Lean proof. The current clean Lean library contains only
  generic parameter-free tools; the old penalty-SIPG tree is archived and is
  not used. The Lean target remains a direct convergence proof without
  linearity preservation as a hypothesis.
- Mathematical novelty is not claimed: the construction is the standard mixed
  RT/FVE complementary-energy/div-match pattern; the project contribution here
  is a parameter-free, complete-boundary, unstructured-triangle verification
  candidacy and its reproducibility evidence.
