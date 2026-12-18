# pf-rt-vertex-dual v1 — parameter-free vertex-centered RT/FVE on centroid dual quadrilaterals

> `spec_id`: `pf-rt-vertex-dual-v1`; version: 1; date: 2026-12-18.
> Locked construction for a genuine dual-cell/vertex-centered companion to
> `pf-rt-quad-v1`. The SHA-256 of this file is computed externally and recorded
> in the numerical and Lean verdicts. No convergence theorem is claimed.

## 1. Scope and relation to the cell-centered companion

- **Primal meshes:** the contract's logical tensor-product quadrilateral
  families `kershaw` and `sine`, levels `n = 4, 8, 16, 32, 64`, together with
  small patches. Primal cells are straight-sided, positively oriented,
  nondegenerate quadrilaterals. No primal diagonal triangulation is used.
- **Dual meshes:** one centroid-dual control volume per *primal vertex*, built
  exactly as in Section 2. Every dual cell must be a straight-sided strictly
  convex CCW quadrilateral (checked through the bilinear-map corner
  determinants and at all assembly quadrature points). Failure of this
  condition is a red light, not permission to triangulate or tune the geometry.
- **Companion:** the cell-centered baseline is the already locked
  `pf-rt-quad-v1`, whose external SHA-256 is
  `b48b1d086a9c92217c9fa93f5e78803b173dd1e4d516ee714e49d118487da70a`.
  Both candidates use the same `PFRTQuadAdapter` local operator; only the
  control-volume mesh and hence the conservation ownership differ. Historical
  baseline numbers are not treated as freshly rerun evidence for this spec.
- **Spaces and degrees:** on each dual quadrilateral `D_v`, tensor-product
  `RT_r(Q) = Q_{r+1,r} x Q_{r,r+1}` and pressure `Q_r(Q) = Q_{r,r}`, with
  contravariant bilinear Piola mapping; `r = 1, 2`.
- **Coefficients:** C1 constant isotropic, C2 constant rotated anisotropic,
  C3 smooth uniformly elliptic SPD. C4 interface-discontinuous coefficients,
  curved cells, general polygons and 3D are out of scope.
- **Boundaries:** nonhomogeneous `dirichlet`, compatible nonhomogeneous pure
  `neumann` with zero-mean gauge, `mixed_lr`, and `mixed_bl`, applied to the
  tagged outer faces of the dual mesh.

## 2. Exact dual topology and geometry

Let `P` be a primal mesh of the unit square. For every primal cell `K`, define
its center `c_K` as the arithmetic mean of its four vertices (not an area
centroid or an optimized point). For every primal boundary edge `e`, define
`m_e` as its midpoint. For every primal corner `v`, retain `v` itself.

There is one dual cell `D_v` for each primal vertex `v`, using mesh incidence,
not assumed array indices:

1. **Interior vertex:** exactly four incident primal cells are required. Their
   four centers are sorted CCW by `atan2(x - v)` and form `D_v`.
2. **Non-corner boundary vertex:** exactly two incident primal cells and two
   incident primal boundary edges are required. The two cell centers and two
   boundary-edge midpoints are sorted CCW by `atan2(x - v)` and form `D_v`.
3. **Corner vertex:** exactly one incident primal cell and two incident primal
   boundary edges with different boundary tags are required. The polygon starts
   at `v`; the two edge midpoints and the cell center are then sorted CCW by
   angle about `v`.

All geometric points are interned by their unique incidence key: one per primal
cell, one per primal boundary edge, and one per primal corner. Thus adjacent
dual cells use identical vertex indices. `build_mesh` then constructs canonical
faces, checks CCW orientation, manifold incidence, opposite traversal of shared
faces, outer boundary tags, and total area one. On an `n x n` logical primal
quad mesh, the required dual cell count is `(n+1)^2`; the dual vertex count is
`n^2 + 4n + 4 = (n+2)^2` and the dual boundary-face count is `4(n+1)`.

For an interior primal edge, the two incident cell centers define a shared dual
edge between the control volumes of its endpoint vertices. Boundary midpoint
segments close the dual partition at the outer boundary. Consequently each
pressure DOF block and each local balance is owned by the original vertex `v`;
this is not a relabeling of primal-cell conservation.

The implementation records the primal vertex associated with each dual cell in
mesh diagnostics. The scope excludes any incidental primal mesh for which the
above incidence counts fail or the resulting dual quadrilateral is degenerate,
self-intersecting, non-CCW, or non-convex.

## 3. Discrete unknowns, internal moments and coordinates

For a dual mesh with `C` cells and `F` canonical faces:

- **Flux:** one shared set of normal face moments per face,
  `q_sigma^i = int_sigma (q.n_sigma) L_i(2t-1) ds`, `i=0..r`, with opposite
  outward signs in adjacent dual-cell balances. Cell-local RT interior moments
  complete `RT_r`; these are genuine internal moment functionals, not recovery
  samples. Per dual cell, `dim RT_r = 2(r+1)(r+2)`, of which `4(r+1)` are face
  moments and `2r(r+1)` are interior moments.
- **Pressure:** `u_h|D_v in Q_r`, with `(r+1)^2` independent solution DOFs per
  original vertex (`4` for `r=1`, `9` for `r=2`). The implementation stores
  coefficients `a_{v,j}` of reference monomials `chi_j(xi,eta)=xi^a eta^b`.
  It does **not** mislabel those coefficients as moment-functional values.
  The corresponding internal pressure moments are
  `mu_{v,j} = int_Dv u_h chi_j dx = (M_v a_v)_j`, where
  `M_v` is the fixed physical pressure mass/Gram matrix. `M_v` is SPD, so this
  is an invertible, parameter-free change of coordinates and all internal
  pressure moments are genuine degrees of freedom of the same discrete space.
- **Counts:** flux DOFs = `(r+1)F + 2r(r+1)C`; pressure DOFs = `(r+1)^2 C`.
  Higher pressure modes and RT interior modes enter the assembled equations;
  the verification includes mode-by-mode activity/perturbation checks.

The high-order mechanism is the mixed `RT_r/Q_r` approximation with divergence
constraints tested against the whole `Q_r`, not the mere presence of unused
moment arrays.

## 4. Energy, local balance and reduced operator

On every dual cell `D_v`, with Piola-mapped basis `phi_i`,

    E(q) = 1/2 sum_v int_Dv q . Lambda^{-1} q dx
         = 1/2 sum_v q_v^T W_v q_v,
    (W_v)_ij = int_Dv (Lambda^{-1} phi_j) . phi_i dx.

The hard divergence constraints and load moments are

    (div q, chi_j)_Dv = (f, chi_j)_Dv,   j=0..(r+1)^2-1.

The mixed symmetric saddle system is

    W c - B u = -G_D - W c_N,       B^T c = f_r.

The full KKT matrix is **not SPD**. The SPD statement concerns the generalized
pressure Schur complement `A = B_f^T W_ff^{-1} B_f` after essential Neumann
moments are removed. The physical flux is the Piola field represented by `c`,
not a face-difference derivative of `E`.

For arbitrary pressure DOFs, the adapter defines the complementary flux by
`c_f = W_ff^{-1}(B_f u - G_f - W_f c_N)`, restores prescribed `c_N`, and uses a
single total face flux `F_sigma = q_sigma^0`. Every dual-cell balance has the
structural incidence form

    r_v = sum_{sigma subset partial Dv} s_{v,sigma} F_sigma
          - int_Dv f dx,

with exactly one shared `F_sigma` and `s_{v,sigma}+s_{w,sigma}=0` on an interior
face. This identity is checked for arbitrary states as well as at the solution.

## 5. Boundary treatment and quadrature

- **Dirichlet (weak):** add `-<g_D,tau.n>` for test fluxes with nonzero trace;
  Dirichlet face moments remain unknowns.
- **Neumann (essential):** prescribe every boundary face moment of `q.n` from
  `g_N`, with canonical/outward orientation sign; remove those free flux modes.
- **Mixed:** apply both rules on their tagged dual boundary faces.
- **Pure Neumann:** use compatible data and add one Lagrange multiplier enforcing
  `int_Omega u_h dx = 0`. Before the gauge, the reduced pressure operator must
  have exactly one numerical zero mode, the global constant pressure mode.

Volume integrals use the same fixed tensor Gauss-Legendre rule as the companion:
`n_q = 2r + 8` points per direction. Boundary rules are fixed by
`max(12,2r+4)`. On non-affine dual cells, `1/det J` makes the mass integrand
rational, so volume integration is not asserted exact; a `+4` points per
 direction sensitivity diagnostic is mandatory. These fixed rules are not
mesh- or solution-tuned parameters.

## 6. Parameters (P4)

**Empty.** There is no penalty, stabilization amplitude, weighting factor,
empirical threshold, fitted coefficient, dual-center relaxation, or geometry
repair parameter. Cell centers and edge midpoints are fixed arithmetic formulas;
RT/Piola, boundary conditions, gauge and quadrature orders are fixed above.

## 7. Solvability and exactness claims to test

- `W_v` is symmetric positive definite on each admissible nondegenerate dual
  cell; after essential Neumann elimination `W_ff` is SPD.
- `A` is symmetric PSD. With nonempty Dirichlet boundary it must be SPD on the
  tested patches. For pure Neumann its kernel must be exactly the constants;
  the gauge removes that single mode. No mesh-uniform inf-sup or condition
  number result is claimed.
- For constant `Lambda` and physical `u_ex in P_{r+1}`, `q_ex=-Lambda grad u_ex`
  lies in the Piola `RT_r` space and must be reproduced on affine and non-affine
  admissible dual cells. Pressure is exactly reproduced when `u_ex in P_r`.
  Thus `r=1,2` must reproduce quadratic-solution flux, and `r=2` must reproduce
  quadratic pressure; nonzero `r=1` quadratic-pressure projection error is not
  misreported as exactness.
- Pre-registered empirical expectation under dual shape regularity: pressure
  and flux L2 order `r+1` (`r=1`: order 2; `r=2`: order 3). This is an E1 target
  to be measured, not a theorem or a guaranteed result on every dual mesh.

## 8. Required falsifiable checks

1. **Topology:** both primal families and all five levels; pure dual quads,
   `(n+1)^2` vertex-owned cells, total area one, expected boundary counts,
   manifold/opposite shared-face incidence, and positive bilinear determinants.
2. **E0 exactness:** `r=1,2` x `poly2_iso/poly2_aniso` x all four boundary
   cases on both families; flux reproduction, `r=2` pressure reproduction,
   KKT residual/symmetry, and local/global conservation.
3. **Arbitrary-state conservation:** random pressure DOFs must satisfy exactly
   the same incidence balance computed from the single-valued oriented fluxes.
4. **SPD/kernel:** local `W_v` SPD; Dirichlet and mixed generalized reduced
   spectra positive; pure Neumann exactly one zero mode and near-zero gauge.
5. **Internal-mode activity:** pressure Gram blocks SPD; every nonconstant
   pressure basis mode has nonzero reduced energy on a Dirichlet patch;
   perturbing a highest-degree pressure mode must change the reconstructed flux
   and turn exact reproduction red.
6. **Red-light mutations:** flip one boundary face flux sign and perturb a
   high-order pressure DOF; both tests must go red. A test that cannot fail is
   not evidence.
7. **E1 convergence:** five levels on `kershaw/sine`, `r=1,2`, Dirichlet and C3;
   pure Neumann and both mixed partitions, including C3 at `r=2`. Report every
   adjacent rate, last-three fit, h, DOFs, quality/non-affinity, KKT residual,
   conservation and quadrature sensitivity. Save each completed case
   incrementally.
8. **P4:** parameter registry remains empty; no geometry change after a red
   light without a new spec version.

## 9. Honest limitations

- This is standard tensor-product RT on a centroid-dual quadrilateral complex;
  mathematical novelty is not claimed. The verified contribution is the genuine
  vertex-centered conservation interpretation and its reproducible evidence.
- E0/E1 results cover only the stated implementation and admissible mesh
  families. They do not prove general-mesh stability, approximation, error
  order, mesh-uniform conditioning, or solvability.
- No complete mesh-uniform inf-sup/Poincare, consistency, duality or
  high-order error root theorem is claimed. Numerical slopes are not Lean
  theorems. Any Lean algebra with explicit SPD/injectivity hypotheses is only a
  conditional component and must not be presented as discharging those physical
  hypotheses.
- General polygons, curved/high-order geometry, 3D, C4 and automatic dual-mesh
  repair are out of scope. No diagonal triangulation is permitted as a fallback.
