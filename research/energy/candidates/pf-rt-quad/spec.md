# pf-rt-quad v1 — parameter-free mixed RT/FVE on true quadrilateral meshes

> `spec_id`: `pf-rt-quad-v1`; version: 1; date: 2026-12-16.
> Extension test of candidate `pf-rt-tri-v1` to genuine (non-affine) quadrilateral
> cells. Locked text; the SHA-256 of this file is recorded in `results.json` and
> `report.md`. Parameter-free direction only; cell moments are not assumed
> mandatory by the project. Boundary: bounded feasibility probe; no convergence
> theorem is claimed.

## Scope

- **Meshes:** genuine quadrilateral meshes from the contract families
  `kershaw` and `sine` (quads, **no diagonal triangulation**), five levels
  `n = 4, 8, 16, 32, 64`; plus an affine square-quadrilateral control mesh and
  small affine/non-affine patches. Every cell is a straight-sided strictly
  convex quadrilateral, positively oriented; non-affinity is checked/diagnosed
  (`max |V0 - V1 + V2 - V3| / h > 0` on `kershaw`/`sine`). General polygons,
  curved cells and 3D are out of scope.
- **Reference element:** unit square `[0,1]^2` with vertices
  `(0,0),(1,0),(1,1),(0,1)`.
- **Spaces:** tensor-product Raviart-Thomas `RT_r(Q) = Q_{r+1,r} x Q_{r,r+1}`
  and pressure `Q_K = Q_r(Q) = Q_{r,r} = div RT_r(Q)`; `r = 1, 2` (r=1
  declared order; r=2 target-degree case). Flux basis is pulled to the physical
  quadrilateral with the contravariant (bilinear) Piola transform
  `phi(x) = J(xi) psi_hat(xi) / det J(xi)`, where `F_K` is the bilinear map of
  the reference square onto the physical cell.
- **Coefficient classes:** C1 constant isotropic, C2 constant rotated
  anisotropic, C3 smooth uniformly elliptic SPD matrix; C4
  interface-discontinuous coefficients are out of scope.
- **Boundary partitions:** `dirichlet`, `neumann` (nonhomogeneous, compatibility
  and zero-mean gauge), `mixed_lr`, `mixed_bl`; nonhomogeneous D and N data.

## Discrete unknowns and counts

- **Flux:** on each cell `K`, `q_h|_K in RT_r(K)` (Piola pullback of the
  reference tensor-product RT space). Global shared face unknowns are normal
  flux moments
  `q_sigma^i = int_sigma (q . n_sigma) L_i(2t-1) ds`, `i = 0..r`, one set per
  face (H(div)-conforming); cell-local interior moments complete the space.
  On a quad `dim RT_r = 2(r+1)(r+2)`, with `4(r+1)` face moments and
  `2r(r+1)` interior moments (`r=1`: 12 = 8+4; `r=2`: 24 = 12+12).
- **Pressure:** on each cell `K`, `u_h|_K in Q_r(Q)`; reference tensor-product
  monomials `xi^a eta^b`, `0 <= a,b <= r`, are the cell-local pressure
  coefficients (`r=1`: 4 = Q_{1,1}; `r=2`: 9 = Q_{2,2}`). These are genuine
  independent solution DOFs in the assembled system.
- **Counts:** on a mesh with `C` cells and `F` faces, flux DOFs =
  `(r+1)F + C * 2r(r+1)`, pressure DOFs = `C (r+1)^2`.

## Energy, constraints and flux

Complementary energy

    E(q) = 1/2 sum_K int_K q . Lambda^{-1} q dx
         = 1/2 sum_K q_K^T W_K q_K,
    (W_K)_{ij} = int_K (Lambda^{-1} phi_j) . phi_i dx.

`W_K` is the canonical inverse-diffusion mass matrix on the physical quad; it
is SPD for uniformly elliptic `Lambda` and contains no free parameter. In
reference coordinates

    W_K = int_ref (1/det J) (J psi_i)^T Lambda^{-1}(F(xi)) (J psi_j) dxi.

On a non-affine quad `det J(xi)` is affine and non-constant, so the integrand
is rational in `xi` (Piola-mapped basis is rational in physical coordinates);
the integral is evaluated with a fixed tensor Gauss-Legendre rule of order
`n = 2r + 8` per direction (fixed function of `r`, no problem-dependent
choice; quadrature convergence is reported as a diagnostic). Hard constraints:

    (div q, chi)_K = (f, chi)_K   for all chi in Q_K = div RT_r(K).

The mixed KKT system is

    W c - B u = -G_D - W c_N,        B^T c = f_r,

where `G_D` is the Dirichlet boundary functional, `c_N` are the prescribed
Neumann boundary face flux moments, and `f_r` are the cell-load moments
`int_ref f(F(xi)) chi_j(xi) det J(xi) dxi`. The physical flux is the Piola
pullback `q_h = sum_K sum_i c_{K,i} phi_{K,i}`. The single-valued total face
flux is `F_sigma = q_sigma^0 = int_sigma q_h . n_sigma ds`; shared faces carry
one value with opposite outward signs in the two cell balances (structural
identity for arbitrary states).

This is a mixed complementary-energy FVE formulation. The identity
`face_flux = dE/d(face difference)` is **not** claimed: `Wq = Bu` is the KKT
potential, not the physical flux.

## Boundary treatment

Identical in form to `pf-rt-tri-v1`:

- **Dirichlet (weak):** add `-<g_D, tau.n>_{Gamma_D}` to the RHS for test
  functions with nonzero normal trace on `Gamma_D`; boundary flux moments on
  `Gamma_D` remain free unknowns.
- **Neumann (essential):** fix boundary face flux moments on `Gamma_N` to
  `q_sigma^i = eps * int_sigma g_N L_i ds` (`eps` is the +/-1 orientation
  between canonical face normal and domain outward normal); test functions
  have zero normal trace on `Gamma_N`; known moments move to the RHS.
- **Mixed:** apply both rules simultaneously.
- **Pure Neumann:** impose the compatibility condition
  `int_Omega f - int_{Gamma_N} g_N = 0` (from the data) and the gauge
  `int_Omega u_h dx = 0` by one Lagrange multiplier row/column; the gauge
  vector is `gvec_{K,j} = int_ref chi_j(xi) det J(xi) dxi`.

## Parameters (P4)

**Empty.** No penalty, stabilization amplitude, weight, empirical threshold or
fitted constant is present. `W_K` is uniquely defined by `Lambda`, the physical
quadrilateral and the bilinear Piola RT basis; the reference RT/Q bases are
exact rational constructions; the tensor Gauss order is the fixed function
`n = 2r + 8` of `r` (not of the problem or mesh level), and the probe reports
its convergence/sensitivity.

## Solvability, SPD and ease of solve

- Local `W_K` is symmetric positive definite on every nondegenerate convex
  quad; after fixing essential Neumann moments, `W_ff` is SPD.
- The pressure Schur complement is `A = B_f^T W_ff^{-1} B_f`, symmetric PSD.
  With a nonempty Dirichlet boundary it is SPD; for pure Neumann its kernel is
  exactly the global constant pressure mode and the gauge row removes it.
- The implementation solves the sparse symmetric saddle system with a sparse
  direct solver; reduced pressure spectra on small patches are reported. No
  mesh-uniform condition-number bound or inf-sup proof is claimed here.

## Exactness and predicted orders

- **Algebraic exactness (straight-sided quad, any non-affinity, constant
  `Lambda`):** every physical polynomial vector field of total degree `<= r`
  is contained in the Piola `RT_r` space, and every physical polynomial scalar
  of total degree `<= r` is contained in `Q_r` (composition with the bilinear
  map has bidegree `<= (r,r)`). Hence for `u_ex in P_{r+1}` (constant
  `Lambda`) the exact flux `q* = -Lambda grad u_ex` lies in `RT_r` and is
  reproduced exactly; pressure is reproduced exactly when `u_ex in P_r`.
  Consequences: `r=1` reproduces flux for quadratic `u_ex`, pressure only for
  affine `u_ex`; `r=2` reproduces both for quadratic `u_ex`. This holds on
  non-affine quads as well as affine ones (to floating-point solver tolerance).
- **Smooth data on non-affine quads:** pre-registered expected pressure/flux
  L2 order `r+1` under shape regularity and standard mixed RT approximation;
  observed rates are E1 evidence, not a theorem. Variable `Lambda` (C3):
  polynomial reproduction is not exact in general; convergence is checked
  numerically.

## Falsifiable checks / red lights

1. `W_K` symmetric and positive definite on every cell in the tested range.
2. Exact flux reproduction for `poly2_iso`/`poly2_aniso` on all four boundary
   cases (`r=1,2`) on affine and non-affine patches; pressure reproduction for
   `r=2`; `r=1` pressure shows admissible projection error only.
3. Cell balance `sum_faces s F_sigma - int_K f` at the solution and the harness
   arbitrary-DOF balance identity.
4. Single-valued face flux / antisymmetric two-cell signs for arbitrary states.
5. Pure Neumann kernel (`dim ker A = 1`, second generalized eigenvalue
   positive) and zero-mean gauge; Dirichlet/mixed reduced operator SPD.
6. Boundary sign mutations and arbitrary pressure perturbation turn
   conservation/reproduction red.
7. No tuning parameter in the specification; parameter registry empty;
   quadrature sensitivity does not change the reported outcome.
8. Genuine non-affine quadrilateral meshes are used (no diagonal triangulation
   substitution); non-affinity is measured and reported.

## Out of scope / honest limitations

- No general polygons, curved/high-order geometry, 3D, or C4
  interface-discontinuous coefficients in v1.
- No proved error/convergence theorem, no inf-sup or uniform condition-number
  proof, no physical-operator Lean bridge; observed rates are E1 evidence.
- Non-affine volume integrals are rational (1/det J); quadrature is fixed
  high-order Gauss, not exact. Convergence is verified numerically.
- The construction is the standard tensor-product Raviart-Thomas mixed method
  on quadrilateral meshes (bilinear Piola); mathematical novelty is not
  claimed. The contribution is a parameter-free verification candidacy and
  its reproducibility evidence.
