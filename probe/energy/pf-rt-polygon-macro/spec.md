# pf-rt-polygon-macro v1 — numerical macro-cell RT/FVE on simple polygon meshes

> `spec_id`: `pf-rt-polygon-macro-v1`; version: 1; date: 2026-12-18.
> This is a **new numerical extension**, not a reinterpretation of
> `pf-rt-quad-v1`, `pf-rt-tri-v1`, or `pf-rt-vertex-dual-v1`.
> The user explicitly requires numerical experiments only in this wave; no
> distorted-mesh geometry or convergence Lean proof is an acceptance obligation.

## 1. Purpose and honest classification

The locked purpose is to test high-order, conservative, reduced-SPD mixed FVE on
straight-sided simple polygon meshes with mixed edge counts, collinear vertices,
true hanging-node/T-junction interfaces, nonconvex cells and deliberately poor
cell quality. The original tri/quad adapters are also run as **negative scope
controls**; their documented rejection is not silently repaired.

This candidate uses a polygonal **macro-cell** space. A fixed auxiliary
triangulation represents the flux inside each original polygon, while pressure
and all declared conservation constraints remain attached to the original
polygon. It is not a claim that classical polynomial `RT_r(K)` is unisolvent on
an arbitrary polygon, and it is not a replacement of the test domain by an
unrelated triangular mesh. Auxiliary internal faces cancel from every zeroth
macro-cell balance. The construction is partition-dependent and is not claimed
to be a minimal-dof MFD/VEM scheme or mathematically novel.

## 2. Admissible original meshes and required test families

An admissible original cell is a straight-sided simple CCW polygon with positive
area and at least three distinct vertices. Convexity is not required. Consecutive
collinear vertices are allowed and retained. Mesh faces are canonical unique
segments with one or two oppositely oriented owner cells; hanging nodes are
represented explicitly as coarse-cell collinear vertices, never projected away.

Out of scope: self-intersecting cells, zero-area cells/edges, curved edges,
nonmanifold faces, 3D, and automatic geometric repair. “Arbitrary polygon” in
this spec means this declared simple-polygon class; the finite experiments are
not a universal theorem about every member of the class.

Required numerical families on the unit square:

1. `hanging`: a coarse left grid and twice-as-fine right grid. Coarse interface
   cells retain the fine-side midpoints as collinear vertices, producing true
   hanging nodes and pentagonal coarse cells beside quadrilaterals. Five levels
   `n=2,4,8,16,32` are generated.
2. `graded_hanging`: the same topology with the fixed coordinate grading
   `s -> s^2` from each outer/inner interface, producing strongly graded,
   high-aspect-ratio cells. This is a stress/robustness family, not a promised
   shape-regular convergence family.
3. `voronoi_mixed`: clipped Voronoi cells from deterministic jittered grid
   generators, with mixed edge counts and non-quadrilateral convex cells.
4. `nonconvex_l_hanging`: an exact three-cell patch consisting of one concave
   seven-vertex L-shaped macro cell and two rectangular cells; the L cell owns a
   collinear T-junction vertex adjacent to the two rectangles.

The `voronoi_mixed` generator identifies shared clip intersections by a fixed
canonical identity key: coordinates are rounded to 12 decimal places for
vertex-identity lookup only, while stored coordinates remain the original
floating-point values. This merges numerically identical intersections
(agreement ~1e-16) and is a mesh-generator canonicalization rule, not a scheme
parameter or a geometric repair tolerance.

For every mesh report cell/face counts, edge-count histogram, area, diameter,
`diameter^2/area`, edge-length ratio, interior-angle extrema, collinear-vertex
count, true hanging-node count, and auxiliary-subtriangle geometry. No failed
mesh may be deleted from the results.

## 3. Fixed auxiliary triangulation

Each original polygon is triangulated using deterministic ear clipping on its
existing vertices; no Steiner point and no geometric tolerance/relaxation
parameter are introduced. At each step the first admissible CCW ear in current
cyclic order is clipped. A candidate ear is rejected if its cross product is
nonpositive or if any other remaining polygon vertex lies in or on its triangle.
Failure to find an ear is a red geometry result. The final triangle must have
positive area.

The union of all these triangles is the auxiliary fine mesh. Original boundary
edges are unchanged; only polygon-internal diagonals are added. Each fine
triangle records its unique original macro-cell owner. Original and auxiliary
face ids are explicitly mapped by endpoint pairs.

## 4. Macro spaces, internal moments and conservation

For degree `r=1,2`:

- On each auxiliary triangle, use the repository's exact reference `RT_r` basis,
  affine contravariant Piola map and canonical physical inverse-diffusion mass.
  Normal moments are single-valued on every auxiliary face, including internal
  diagonals. RT interior moments remain genuine flux unknowns.
- On each **original polygon** `K`, pressure is one total-degree `P_r` polynomial
  with centered/scaled monomial basis
  `chi_j=((x-c_K)/h_K)^a((y-c_K)/h_K)^b`, `a+b<=r`.
  Here `c_K` is the arithmetic mean of the original polygon vertices and `h_K`
  its maximum vertex pairwise distance. The coefficient vector is not mislabeled
  as moment values; its internal moments are obtained through the SPD Gram map.
- If `T` expresses every macro pressure basis polynomial in each auxiliary
  triangle reference pressure basis, the macro constraint and load are
  `B_macro=B_fine*T` and `f_macro=T^T*f_fine`. Thus
  `(div q,chi)_K=(f,chi)_K` for all `chi in P_r(K)`, with one pressure block per
  original polygon, not one independent pressure block per auxiliary triangle.
- The energy is `1/2 c^T W c` with `W` the canonical sum of physical auxiliary
  triangle RT mass matrices. No stabilization or penalty is added.

The declared local conservation object is the **original polygon**. For every
macro cell and arbitrary pressure state, reconstruct the complementary flux from
the same reduced system and check

  `sum_{sigma subset partial K} s_Ksigma F_sigma - int_K f = 0`

at the solution, and check the corresponding incidence identity for arbitrary
states. Auxiliary internal faces are not additional conservation centers. The
constant macro-pressure row contains only original boundary faces because the
auxiliary internal face terms cancel in pairs.

The discrete macro load in this balance is the constant-pressure row of
`f_macro = T^T f_fine`, i.e. it uses the same fixed auxiliary-triangle rule as
the scheme. The generic test-kit polygon-quadrature source integral
(`min_degree=8`) is a separate diagnostic quantity; for nonpolynomial loads the
gap between the two conventions is reported explicitly and is not treated as a
conservation defect.

## 5. SPD, kernel and boundary conditions

The full KKT matrix is a symmetric saddle matrix, not SPD. SPD refers to `W_ff`
and the generalized pressure Schur complement
`A=B_f^T W_ff^{-1}B_f` after essential Neumann elimination, measured against the
macro pressure mass matrix.

Weak nonhomogeneous Dirichlet, essential nonhomogeneous Neumann, both mixed
partitions and the compatible pure-Neumann zero-mean gauge are inherited without
change from the tested triangular adapter. On small patches, Dirichlet and mixed
generalized reduced spectra must be positive. Before the gauge, pure Neumann
must have one numerical zero mode with a constant-pressure null vector and a
positive second generalized eigenvalue. These are finite-system diagnostics, not
mesh-uniform stability proofs.

## 6. Quadrature and parameter registry

Auxiliary triangle integration uses the existing fixed rule
`max(10,2*r+6)`; boundary edges use `max(12,2*r+4)` points. A `+4` auxiliary
triangle rule is used only for sensitivity diagnostics. Error integration uses
`2*r+8` unless stated in the result row.

The scheme parameter registry is **empty**. Ear selection, pressure scaling,
quadrature and gauge are fixed formulas. Mesh jitter and grading belong to the
mesh definitions, not tunable scheme parameters. No result-dependent retuning,
cell deletion, diagonal optimization or stabilization is permitted.
The default adapter exposes no quadrature parameter; the `+4` auxiliary
triangle rule is reachable only through a separately labelled diagnostic helper
used by the pre-registered sensitivity check and cannot alter the default
scheme path.

## 7. Pre-registered numerical checks

1. **Scope controls:** record the exact exceptions from `PFRTTriAdapter`,
   `PFRTQuadAdapter` and `centroid_dual_quad_mesh` on nonconforming input.
2. **Topology/triangulation:** positive macro areas and fine triangle Jacobians;
   total macro/fine area one; matching original boundary faces; every auxiliary
   interior face manifold with opposite incidence; explicit macro ownership.
3. **Exactness:** on `hanging`, `voronoi_mixed` and `nonconvex_l_hanging`, test
   `r=1,2`, `poly2_iso/poly2_aniso`, and all four boundary partitions. Flux must
   be reproduced near solver precision; `r=2` quadratic pressure must be exact.
   The nonzero `r=1` quadratic-pressure projection error is not a failure.
4. **Conservation:** solution and arbitrary-state macro balances, global balance,
   auxiliary-face cancellation and harness identity. Flip one original boundary
   flux sign as a red mutation.
5. **SPD/kernel/internal activity:** small-patch `W_ff` and generalized Schur
   spectra, Neumann null vector/gauge, pressure Gram blocks, and a highest-mode
   pressure perturbation that must change flux and destroy exactness.
6. **Convergence:** on `hanging`, five levels for `r=1,2`, Dirichlet
   `trig_aniso` and `smooth_var`; `r=2 trig_aniso` also under the other three
   boundary partitions. On `voronoi_mixed`, at least four levels for `r=1,2`
   Dirichlet `trig_aniso`. Report every adjacent rate and the last-three fit.
   The E1 target is pressure/flux order `r+1` within `0.25` on these two
   non-graded families; observed rates remain numerical evidence only.
7. **Poor quality:** run at least four `graded_hanging` levels for `r=1,2`
   Dirichlet `trig_aniso`. Report errors/rates and solver residuals without an
   order-pass guarantee. A lost rate is a result, not permission to change the
   mesh or add stabilization. Also report the nonconvex/hanging exact patch.
8. **Sensitivity:** compare the locked and `+4` auxiliary quadrature on selected
   hanging/nonconvex cases and record pressure/flux differences.
9. **Incremental evidence:** save every completed case and a `partial` flag;
   no summary may be based on a partial result presented as complete.

## 8. Acceptance and reporting boundaries

Exactness thresholds are `2e-8` for flux and `r=2` pressure, macro balance, and
relative KKT residual, unless a row is explicitly reported red. Spectral zero
modes are diagnosed numerically with the raw eigenvalues included. All expected
rate failures, poor-quality failures and old-adapter scope exceptions remain in
`results.json` and the report.

No Lean convergence claim, mesh-uniform SPD/coercivity claim, universal
arbitrary-polygon theorem, condition-number bound, or novelty claim is made.
The report must distinguish: (a) old-format scope rejection, (b) macro-cell
numerical evidence, (c) auxiliary triangular implementation details, and
(d) untested geometry. The finite mesh plots are illustrations, not substitutes
for the machine-readable quality metrics.
