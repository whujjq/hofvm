# `pf-rt-tri` Lean closure-gap audit (2026-12-18)

- Audit date: 2026-12-18
- Repository HEAD: `01c7db9fcbcce6e754fb28ea187a63eed6af55ea`
- Audited tree state: recursive gate reports **139 files / 1015 theorems / 0 failures**, 0 placeholders or custom axioms, all reported theorems depending only on `[propext, Classical.choice, Quot.sound]` (`HOFVM/README.md` Build status, `research/lean/pf-rt-tri-lean-status-2026-12-16.md`, handoff round 329).
- Inputs inspected: `docs/theorem-tree.md`, `docs/assumption-ledger.md`, tail of `docs/agent-handoff.md`, `HOFVM/README.md`, `research/lean/pf-rt-tri-boundary-incidence-review-2026-12-18.md`, the locked `pf-rt-tri-v1` spec, and representative Lean files in `HOFVM/PFRTTri/`.
- Workspace drift observed during the audit: `HOFVM/PFRTTri/ReferenceDyadicDepth2PhysicalConservation.lean` is untracked, is not imported by `HOFVM.lean`, and is not in the theorem-tree or gate counts. It is excluded from all “proved now” claims below; it is also an instance of the local-variant expansion risk identified in §3.

## 0. Verdict

The current asset base is an extensive **local/reference-cell and local-diagnostic** library, not a proof of the `pf-rt-tri` scheme. It contains no global coupled operator, no global boundary semantics, no actual RT/P interpolation operator, no discrete error equation, no P3/P4 root theorem, and no P5 global bridge. The recursive dyadic/finite-patch Taylor convergence results are reference-field Taylor diagnostics and must not be read as convergence of the discrete solution.

**Recommendation:** take **global coupled assembly** as the single highest-value closure path. Do **not** prioritize “P5 depth-n” incidence as the next campaign. Depth-n incidence only strengthens a dyadic local conservation illustration; it does not unlock any scheme-level theorem. A generic finite mesh/incidence interface needed by global assembly can be instantiated first on the existing depth-1 (or depth-2) data and generalized later if a dyadic root theorem actually needs it.

---

## 1. P1b–P5 scoreboard against the original objective

| Original obligation | Current Lean status | Remaining scheme-level gap |
|---|---|---|
| P1b: local RT/P DOFs, moment/unisolvence, local algebra/KKT | Reference `r=1/r=2` basis, divergence surjectivity, explicit DOF matrices with left inverses, symbol-moment/analytic moment links, real-cast DOF matrix bijections, local mass SPD, local KKT/reduced KKT/gauge bijection | Real moment-functional extension is matrix-level only; no physical Piola-transformed constraint matrix; everything is local |
| P2: affine mesh geometry, Piola, global assembly, SPD, boundary | Local affine-Piola energy and local KKT (constant tensor), variable-coefficient **reference** mass SPD, finite-patch physical energies, block-diagonal product KKT | No global shared-face DOF identification/signed assembly, no global coupled `W/B`, no global boundary rows, no physical variable-coefficient mass bridge |
| P3: RT/P interpolation, approximation, discrete stability | Local/reference Taylor flux and pressure L2 bounds; polynomial reproduction; local KKT SPD/Schur | No canonical RT interpolation operator or P_r L2 projection, no commuting divergence, no global stability/inf-sup constant, no error equation |
| P4: direct convergence theorem (no LP, no tuning) | Dyadic/finite-patch **Taylor error** convergence diagnostics (`ReferenceDyadic*`, `ReferenceGrowingPatch*`, `ReferenceTranslated*`) | No discrete solution, no scheme error estimate, no mesh-family convergence theorem, no r=1/r=2 root |
| P5: physical operator bridge and final closure | Local physical face moment = reference face moment, local weak-divergence transport, finite-patch physical conservation, depth-1/2 face-set incidence, depth-1 conditional conservation witnesses | No global face-moment gluing, no global assembled physical conservation, no global weak-Dirichlet/Neumann data bridge, no final P5 root |

---

## 2. What is actually proved now, by cluster

### 2.1 Local reference-cell algebra / KKT

**Proved.**

- `KktAlgebra` / `KktBijective`: abstract `QuadPosDef W` + injective `B` imply Schur SPD and a bijective local KKT map.
- `ReferenceRT1`, `ReferenceRT1DOF`, `ReferenceRT1Integrals`, `ReferenceRT1Mass`, `ReferenceRT2`, `ReferenceRT2DOF`, `ReferenceRT2Moments`, `ReferenceRT2AnalyticMoments`, `ReferenceRT2PolynomialEdge`, `ReferenceRT2PolynomialInterior`, `ReferenceRT2PolynomialMoments`, `ReferenceRT2Constraint`, `ReferenceRT2Energy`, `ReferenceRT2KKT`: reference `r=1/r=2` basis/moment/DOF algebra, divergence surjectivity, DOF matrix invertibility, reference mass SPD, and local reference KKT bijectivity.
- `ReferenceRTDofReal`: real-cast `dofMatrixRT1R` / `dofMatrixRT2R` are bijective (`dofMatrixRT1R_mulVec_bijective`, `dofMatrixRT2R_mulVec_bijective`); every real moment vector has a unique coefficient preimage **at matrix level**.
- `AffinePiolaEnergy`, `AffinePiolaKKT`, `AffinePiolaRT2`, `AffinePiolaRT2Measure`: affine-Piola local physical mass SPD and local KKT bijectivity (constant tensor; the KKT constraint is still the reference constraint matrix).
- `LocalConstraintRT1`, `ReferenceDirichletKKT`, `ReferencePureNeumannGauge`, `ReferencePureNeumannCompatibility`, `ReferenceReducedKKT`, `ReferenceWeakConstraintBridge`: local constraint injectivity, local pure-Neumann gauge bijection, local reduced KKT under injective `F` and `FᵀB`, local compatibility forward implication, and local weak/unweighted constraint bridge.

**Exact limits.**

- All “Dirichlet” local layers are essential/Neumann-type face-moment layers; the spec’s weak-Dirichlet functional is only the later local `weakDirichletLoadRT1/RT2` construction. There is no global boundary partition.
- The `constraintMatrixRT1/R` used by many mixed KKT theorems is the unweighted reference constraint; `ReferenceWeakConstraintBridge` proves the local transfer to `Dᵀ M_p`, not a global physical constraint assembly.
- No physical Piola pressure-coordinate/constraint transform is defined. `ReferencePiolaWeakDivergence` gives local weak-divergence transport identities, but they are not plugged into the local KKT constraint matrix.
- No global `B`, no global pressure Schur complement, no mesh-uniform inf-sup/coercivity constant.

### 2.2 SPD

**Proved.**

- `ReferenceTensorEnergy` / `ReferenceRT1Mass` / `ReferenceRT2Energy` / `ReferenceMonomialMass` / `ReferenceMonomialMass3` / `ScalarMonomialEnergy`: reference scalar/vector mass/Gram SPD.
- `AffinePiolaEnergy` / `AffinePiolaRT2Measure`: affine-Piola physical local energy and mass quadratic form positive for constant tensor.
- `ReferenceVariableEnergyRT1/RT2` + `ReferencePointwiseCoercivity`: continuous pointwise SPD coefficients admit a uniform coercivity lower bound, yielding reference-cell variable-coefficient `rt1VarMassMatrix` / `rt2VarMassMatrix` SPD.
- `FinitePatchEnergy` / `ReferenceVariableFinitePatch`: finite-patch local physical/reference energy positivity.
- `ReferenceGlobalBlockAssembly`: block-diagonal mass symmetry/positive quadratic form, block-diagonal constraint injectivity, and product KKT bijection (`finite_patch_product_kkt_bijective`, `finite_patch_rt1Var_product_kkt_bijective`, `finite_patch_rt2Var_product_kkt_bijective`).

**Exact limits.**

- The assembled matrix in `ReferenceGlobalBlockAssembly` is **block diagonal**: it uses a separate local flux unknown per cell. It does not identify shared face moments, impose signed face-moment gluing, or form a global `B`/Schur complement.
- No mesh-uniform global inf-sup or coercivity estimate, no h-independent stability constant, no global gauge-compatible reduced operator.
- Variable coefficients are closed only for the reference-cell `rt*VarMassMatrix`; there is no affine-Piola physical variable-coefficient mass matrix and no global variable-coefficient assembly.

### 2.3 Dyadic incidence depth 1 / depth 2

**Proved.**

- `ReferenceDyadicMesh`: recursive depth-n cell maps form an a.e. partition of the reference triangle; cell Jacobians are `sign · (1/2)^n · I`; cell maps are injective.
- `ReferenceDyadicIncidence`: depth-1 `faceMate` involution, `dyadicBoundary_eq` (six fixed faces), three interior face image equalities, and `dyadicChildFace_subset_referenceBoundary`.
- `ReferenceDyadicIncidenceDepth2`: depth-2 16-cell/48-face `faceMate2` involution, boundary characterization, all depth-2 shared-face image equalities (`depth2Face_faceMate2`), cross-parent boundary-parameter matching, and depth-2 affine map identification.

**Exact limits.**

- Incidence is at the level of **sets of points/images**; there is no signed face orientation or normal-flux sign theorem, no global face indexing/DOF gluing, and no general depth-n `faceMate` induction.
- Depth 1/2 incidence does not by itself identify face-moment DOFs or prove full trace conformity. There is no depth-n signed gluing theorem.
- The depth-2 set-incidence file is not a global assembled operator; it is another local geometry layer.

### 2.4 First-level physical conservation and witnesses

**Proved.**

- `ReferencePhysicalConservation` / `ReferencePhysicalFaceMoment`: local and finite-patch physical divergence integrals equal boundary physical face moments, and `physicalFaceMomentRT1/RT2_eq_actual` identifies the physical edge moment with the reference moment. There are cell, two-cell, finite-patch, and closed-patch physical balance theorems.
- `ReferenceDyadicFirstPatchConservation`: `first_level_dyadic_physical_balanceRT1/RT2` — under `hanti`, the sum of four child physical divergence integrals equals the sum of the six boundary-face physical moments.
- `ReferenceDyadicFirstPatchWitness` / `...RT2`: explicit rational coefficients satisfying `hanti` with boundary value exactly `1`.
- `ReferenceDyadicFirstPatchWitnessNonzeroGluing` / `...RT2NonzeroGluing`: explicit coefficients proving shared-face moments `+1` / `-1` and boundary balance `1`.

**Exact limits.**

- `hanti` is only the **zeroth** reference face moment (`actualFaceMoment ... 0`), not full H(div) trace conformity over all `r+1` face moment rows. The nonzero-gluing witnesses prove only zeroth-moment anti-symmetry.
- Witnesses are explicit rational coefficient assignments for the four-child patch, not a general theorem that geometric/DOF data automatically satisfy gluing.
- No depth-2 or depth-n conservation is in the gated tree; the untracked depth-2 file noted above is not part of the proved asset base.

### 2.5 Boundary masks and data interfaces

**Proved.**

- `ReferenceDirichletRT1/RT2`: all-face essential flux-moment parametrization, `rt1FaceLift`/`rt2FaceLift`, and arbitrary-flux decomposition into face lift plus free interior flux.
- `ReferenceDirichletKKT`: local gauge KKT for arbitrary prescribed face-moment data (mass-block lift shift; constraint block absorbable into arbitrary RHS).
- `ReferencePureNeumannCompatibility`: local homogeneous zero-boundary-flux compatibility, forward direction only; the Lean gauge is `u_0 = 0`, not the spec’s zero-mean integral gauge.
- `ReferenceReducedKKT`: abstract reduced KKT for a flux subspace `F` with `F` and `FᵀB` injective.
- `ReferenceMixedRT1/RT2`, `ReferenceMixedBoundaryData`, `ReferenceMixedSpecWeakDirichlet`, `ReferenceMixedSpecData`, `ReferenceMixedEdge2RT1/RT2`: concrete local mixed partitions, reduced KKT bijectivity, unweighted/weak variants, nonhomogeneous essential-data lifts, local weak-Dirichlet load, and spec-aligned partitions.
- `ReferenceWeakDirichletLoad`: local `weakDirichletLoadRT1/RT2` on selected edges and local combined weak-Dirichlet/essential-Neumann existence-uniqueness.
- `ReferenceWeakConstraintBridge`: local pressure-mass injectivity, `weakConstraintMatrixRT* = constraintMatrixRT* * pressureMassMatrix*`, and local mixed weak KKT bijectivity.

**Exact limits.**

- No global boundary type function, no global free/fixed individual face-moment selection, no global Neumann-data vector with orientation signs, no global weak-Dirichlet load assembly, no global mixed boundary rows, no global pure-Neumann compatibility or global mean-zero gauge.
- The all-face `ReferenceDirichlet*` layers are not weak Dirichlet semantics; the spec-aligned weak-Dirichlet layer exists only as a local construction.
- Data interfaces shift the mass block only; a composed global system must also state the constraint-block shift explicitly.

### 2.6 Reduced / weak constraint bridges

**Proved.** `ReferenceReducedKKT` gives abstract reduced KKT bijectivity under explicit injectivity assumptions; `ReferenceWeakConstraintBridge` proves the local transfer from `constraintMatrixRT*` to `weakConstraintMatrixRT*` using pressure-mass injectivity and concrete mixed instances. `ReferenceMixedSpecWeakDirichlet` discharges the reduced-constraint rank assumptions for the spec-aligned local partitions, and `ReferenceMixedEdge2RT1/RT2` does the same for the edge-2 local partition.

**Exact limits.** These are local reference-cell theorems. There is no global pressure-mass matrix, no global weak-constraint assembly, and no global bridge between the unweighted and weak conventions.

---

## 3. What remains truly scheme-level

### 3.1 Global coupled assembly

**Missing Lean definitions.**

- A finite mesh/incidence structure: finite `Cell` and `Face` types, a face-incidence map `localFace : Cell × Fin 3 → Face`, a sign/orientation `orient : Cell × Fin 3 → ℝ` with values `±1`, a boundary predicate on faces, and a shared-face relation.
- Global flux DOF space: one shared face-moment block per `(Face, i : Fin (r+1))`, plus cell-local interior flux moments `(Cell, Fin (r(r+1)))`; an assembly map from global flux DOFs to local coefficients/moments, and a single-valued global `q_h`.
- Global assembly matrices `W_global`, `B_global`, `rhs_global`, and a `GlobalKKTMap`; for the weak form the pressure block must use the correct pressure mass matrix / weak constraint convention.

**Missing theorems.**

- Shared-face gluing: for each interior face and each moment row, the assembled local face moments satisfy the opposite-sign relation for all coefficients (not merely zeroth moment).
- `W_global` symmetry and positive definiteness (or positivity on the free flux subspace), with the local `W_K` inputs discharged.
- Global `B_global` full-row/column rank according to the boundary partition; global Schur complement SPD; global KKT bijectivity/existence-uniqueness.
- Non-vacuous instantiation on at least one explicit triangular mesh; the existing depth-1/depth-2 dyadic patch can serve as an instance.

**Are current assets sufficient inputs?** Only partially. Local `W` SPD (constant, and variable on the reference cell), local constraint injectivity, local KKT bijection, local face-moment parametrizations, and local physical face moments are valid building blocks. The decisive missing pieces are global face indexing with signs, identification of shared face DOFs, and global constraint/boundary assembly. The current block-diagonal `ReferenceGlobalBlockAssembly` does **not** discharge this.

### 3.2 Full boundary semantics

**Missing Lean definitions.**

- `BoundaryPartition : Face → BoundaryType` covering Dirichlet, Neumann, mixed, and pure Neumann sides; global free-face flag for each face moment.
- Global Neumann data `c_N` with the spec orientation sign `ε`; global essential lift into the flux vector and the corresponding constraint-block shift.
- Global weak-Dirichlet functional `G_D` as the sum over `Γ_D` of `∫ g_D (v·n)` pairings (or the exact discretized weak pairing), and its RHS assembly.
- Global gauge row for pure Neumann (spec: `∫_Ω u_h = 0`) and the global data compatibility condition `∫_Ω f = ∫_{Γ_N} g_N`.

**Missing theorems.**

- Free global flux subspace `F_global` injectivity and `F_globalᵀ B_global` full-column-rank/SPD.
- Global reduced/global KKT existence-uniqueness for every declared boundary case, including inhomogeneous Neumann and weak-Dirichlet data.
- Global Neumann lift imposes the prescribed global face moments exactly; global weak-Dirichlet load equals the declared boundary functional.
- Global pure-Neumann compatibility theorem (including the lifted boundary contribution) and global gauge compatibility.
- Global boundary signs/orientations match the numerical adapter and locked spec.

**Are current assets sufficient inputs?** No. Local `G_D`, local lifts, local reduced KKT, local pure-Neumann gauge, and `ReferenceWeakConstraintBridge` provide local algebra and sign conventions, but no global boundary partition, global face indexing, or global assembly exists. In particular, the existing local compatibility theorem is one-direction, homogeneous, and uses `u_0=0`.

### 3.3 True RT/P interpolation

**Missing Lean definitions.**

- A canonical RT interpolation operator `rtFluxInterp` (or coefficient-level `rtInterpCoeff`) built from the actual face moments of a physical flux field, not from Taylor coefficients.
- A real-valued face/interior moment functional on arbitrary real polynomial flux data, with the real basis extension; `ReferenceRTDofReal` only gives the real cast matrix bijection.
- A global piecewise interpolation map pieced through shared face moments; a pressure L2 projection `pressureL2Projection` onto `P_r` (or the declared pressure projection) and a global piecewise pressure interpolation.
- Explicit mapping between the reference-cell interpolant and the physical affine-Piola cell field.

**Missing theorems.**

- `rtFluxInterp` has the prescribed face moments and is H(div)-conforming/single-valued on shared faces.
- Commuting divergence: `div (rtFluxInterp q) = pressureProjection (div q)` (or the exact discrete divergence relation with the actual load moments).
- Local/global L2 approximation bounds for RT1/RT2 flux and P1/P2 pressure at the declared order, derived from the existing local Taylor estimates and affine/dyadic scaling.
- Real moment extension/linearity and interpolation reproduction for exact polynomial flux/pressure fields.

**Are current assets sufficient inputs?** Only as ingredients. Local Taylor bounds (`ReferenceAffineRT1Taylor`, `ReferenceAffineRT2Taylor`, `ReferenceAffineTaylorApprox`, `ReferenceTaylorTriangle`, `ReferenceDyadicScaling`), polynomial reproduction (`ReferenceReproduction`, `ReferenceRT2Reproduction`), local DOF matrices, and affine change-of-variables provide much of the estimate machinery. But the actual interpolation/projection operators, their real moment functionals, and the global single-valued piecing are absent. No pressure L2 projection orthogonality theorem exists.

### 3.4 Discrete error equation

**Missing Lean definitions.**

- The discrete scheme solution `(q_h, u_h)` as the unique global KKT solution for a specified mesh, coefficient, load, and boundary data.
- The exact solution pair `(q, u)` and the load moments `f_r` (e.g. `(f, χ)_K` in the pressure basis); current local KKT files take arbitrary RHS vectors and do not define the physical load functional.
- Error variables `e_q = q_h - rtFluxInterp q`, `e_u = u_h - pressureInterp u`, a discrete bilinear form/operator `a_h`, constraint operator `b_h`, and the residual functional `R_h`.

**Missing theorems.**

- Load/constraint consistency: for the chosen interpolation/projection, the discrete weak-divergence equation matches the exact weak equation up to an explicitly bounded consistency residual.
- Derivation of the mixed error equation, e.g. `a_h(e_q, v_h) - b_h(v_h, e_u) = R_h(v_h)` and `b_h(e_q, χ) = residual_div(χ)`, from the actual global KKT equations.
- Global coercivity/inf-sup of `a_h` on the free subspace, or the corresponding Brezzi stability estimate with an h-independent constant.
- Error-equation lemma instantiating the generic abstract `EnergyInfSup`/`CoerciveInfSup` template for the concrete mixed scheme (the template alone is not an instance).

**Are current assets sufficient inputs?** No. Local KKT algebra, local conservation, and local weak-divergence transport are inputs, but no global solution, no physical load definition, no interpolation, and no error equation exist. The abstract `EnergyInfSup` template has all analytic obligations as un-discharged binders and is a single-space template; it does not supply the mixed scheme instance.

### 3.5 P3/P4 root theorem

**Missing Lean definitions.**

- A declared mesh family with `h_n → 0`, shape regularity, and the declared coefficient/tensor class; a boundary-class parameter covering Dirichlet/Neumann/mixed/pure Neumann.
- The concrete discrete solution operator and its error functionals for flux and pressure in declared L2/energy norms.
- The constants/regularity assumptions actually needed for the root, stated as explicit assumptions on the exact solution and mesh family.

**Missing theorems.**

- Global stability: h-independent discrete inf-sup / coercivity / Schur SPD estimate for the actual assembled operator.
- Approximation: the actual RT/P interpolation error estimates.
- Consistency/error equation from §3.4.
- Final root theorem(s), e.g. `pf_rt_tri_convergence_r1` and `pf_rt_tri_convergence_r2` (or a named root covering `r=1,2`), giving the declared flux/pressure L2 orders (spec predicts order `r+1` for both) as `h_n → 0`, with **no LP assumption** and no tuning parameters.
- For constant coefficients and polynomial data, exact reproduction can be a corollary; it is not a substitute for the convergence root.

**Are current assets sufficient inputs?** No. The existing `dyadicP1/P2GlobalError...`, `dyadicRT1/RT2GlobalError...`, `ReferenceFinitePatchConvergence`, `ReferenceGrowingPatch*`, and `ReferenceTranslated*` results are Taylor-error convergence statements for reference/self-similar or translated patches. They do not define or estimate a discrete solution and cannot be promoted to the P3/P4 root. They are useful local diagnostics/estimate components only.

### 3.6 P5 global bridge

**Missing Lean definitions.**

- The global physical flux and pressure solution in the actual affine-image coordinates, with the global assembly from §3.1.
- Global physical conservation/pairing functionals: sum of cell divergence integrals against pressure tests, global boundary physical face moments, and the global weak-divergence residual.
- A global face-moment gluing theorem for **all** shared face-moment rows, including orientation reversal and the sign relation between the two adjacent cells; not only the zeroth `hanti` condition.
- Global boundary data functionals matching the locked spec signs and weak-Dirichlet/Neumann conventions.

**Missing theorems.**

- Global shared-face gluing from the single-valued global flux DOFs, with all face-moment rows and orientations.
- Global physical conservation/weak-divergence theorem for the assembled `q_h` and every allowed boundary class; consistency with the physical load and boundary data.
- Global P5 bridge connecting the assembled operator, boundary semantics, physical flux/pressure fields, conservation, and the declared error/convergence statements to the locked spec.
- Final P5 root/closure theorem and final axiom/audit evidence.

**Are current assets sufficient inputs?** No. Local physical face-moment equalities, local weak-divergence transport, finite-patch physical conservation, depth-1/depth-2 set incidence, and depth-1 conditional witnesses are useful local components, but the global incidence/sign/assembly and full-moment gluing are missing. **P5 depth-n incidence is not the main blocker:** even a general depth-n `faceMate` theorem would still not give the global coupled operator, boundary semantics, or P5 bridge. It should be treated as an optional dyadic-specific lemma.

---

## 4. Circular-work risk: local-variant families to freeze

The following families have already become dense and should no longer be expanded as standalone work. New files in these families are acceptable only if they are a required lemma in the dependency DAG of the global root/P5 bridge.

1. **Additional local mixed-boundary partitions and spec-data variants.** More edge partitions (edge 0 / edge 1 / edge 2 combinations), more `RT1/RT2` unweighted/weak data-shift variants, or more spec-aligned local `F`/`G_D`/lift permutations. The missing object is a global boundary partition, not more local permutations.
2. **Depth-3+ dyadic incidence, depth-2/n physical conservation variants, and additional explicit rational nonzero-gluing witnesses.** `ReferenceDyadicIncidenceDepth2` and the four depth-1 witness files already establish the existence/nonzero pattern. General depth-n set incidence and more witness coefficients would be a local loop; the untracked `ReferenceDyadicDepth2PhysicalConservation.lean` is exactly this risk in progress.
3. **Further local Taylor/affine-Piola approximation or scaling estimates.** More variants of `ReferenceAffine*Taylor`, `ReferenceFinitePatchTaylor`, `ReferenceUniformScaling`, `ReferenceTranslated*`, `ReferenceGrowingPatch*`, `ReferenceSquare*`, or dyadic piecewise Taylor convergence. The dyadic Taylor convergence family in particular is a diagnostic, not a discrete-scheme theorem. Freeze unless a lemma is needed to instantiate the actual interpolation/error estimate.
4. **More local SPD/Gram/mass certificates.** Additional scalar/vector monomial Gram matrices, per-cell mass SPD proofs, block-diagonal positivity variants, or finite-patch energy positivity. Local SPD is already available in the needed degrees; the missing matrix is the global coupled assembled operator.
5. **More local pure-Neumann/gauge compatibility variants.** Additional one-direction local compatibility statements or local gauge choices. Replace with global pure-Neumann data compatibility and the spec’s global zero-mean gauge.
6. **More local boundary data interfaces.** Additional local `ReferenceMixed*`/`weakDirichletLoad*`/lift/shift files after the current spec-aligned and edge-2 families. The next required layer is global assembly of one chosen boundary scheme, then the remaining global boundary cases, not more enumerations.
7. **More local conservation/witness refinements.** More finite-patch or cell-pair conservation theorems and explicit wrinkle-free witnesses. The next required conservation statement must use global shared-face DOFs and global boundary data.
8. **Standalone local polynomial/moment/analytic-integral extensions** (more moment rows, more symbolic integral links, more real-cast matrix facts) beyond what the actual RT/P interpolation and error equation consume. Freeze until the global operator identifies which real moment functionals are needed.

**Discipline rule:** every new PFRTTri file during the reset goal must name in its header (a) the global scheme-level obligation it discharges, (b) the root theorem or global bridge that imports it, and (c) why an existing local file cannot be reused. A file that only adds another local variant should not be started.

---

## 5. Recommended single closure path and stopping rule

### 5.1 Recommendation: global coupled assembly first

**Chosen path:** build the generic global coupled assembly path, using a finite mesh/face-incidence interface and a concrete non-vacuous instance (the existing depth-1 dyadic patch, or a small explicit triangular mesh) before any depth-n generalization.

**Why not P5 depth-n first.**

- Depth-n incidence is a geometry sublemma. It supplies neither a global shared-moment DOF space nor a global boundary operator nor a discrete error equation. Completing it would add another local layer without moving P3/P4/P5.
- The existing depth-1 and depth-2 incidence already serves as a concrete instance for a global assembly test. If the global assembly is defined abstractly over a finite mesh, depth-n incidence can be added later as an instance/lemma only if the root theorem needs it.
- Global assembly is the only prerequisite that simultaneously unlocks: global `B`/Schur stability, boundary semantics, actual interpolation piecing, the discrete error equation, P3/P4 root, and P5 global conservation. It is the highest-leverage unblocker.
- The depth-2 conservation file currently appearing untracked confirms that the P5-depth-n route is liable to keep generating local variants; freezing that branch is part of the reset discipline.

**Order of work.** Do not start with depth-n incidence or more local boundary variants. First define the global mesh/incidence/DOF layer and assemble the global KKT operator on a concrete mesh; then add global boundary cases; only then define the actual interpolation/error equation and root theorem.

### 5.2 Concrete deliverable list for the reset closure goal

The reset goal should be considered closed only after the following deliverables exist and are verified. Suggested file names are under `HOFVM/PFRTTri/`; exact naming is negotiable, but the content is the acceptance criterion.

1. **`GlobalMesh.lean` (or equivalent)**
   - finite `Cell`/`Face` types, local-face incidence, orientation sign `±1`, boundary predicate, shared-face pairing;
   - a concrete finite mesh instance proving non-vacuity (depth-1 dyadic or small triangle mesh is enough).
2. **`GlobalAssembly.lean`**
   - global face-moment + cell-interior flux DOF space;
   - assembly maps global flux DOFs to local cell coefficients and to global pressure/constraint equations;
   - theorem: shared-face all-moment signed gluing for arbitrary global flux DOFs;
   - instantiation of `W_global`, `B_global`, `rhs_global` using local `W_K`/constraint building blocks.
3. **`GlobalKKT.lean`**
   - global `W_global` symmetric positive definite (or free-subspace SPD);
   - global `B_global` injective/full-rank under each declared boundary partition;
   - global KKT bijectivity/existence-uniqueness on the concrete instance;
   - global pure-Neumann compatibility + global gauge (spec-compatible zero-mean or explicitly documented equivalent).
4. **`GlobalBoundary.lean`**
   - global boundary partition and free-face flags;
   - global Neumann essential data with orientation signs and constraint-block shift;
   - global weak-Dirichlet `G_D`/RHS assembly;
   - one full declared boundary family per spec (`dirichlet`, `neumann`, `mixed_lr`, `mixed_bl`) with global boundary semantics.
5. **`RTInterpolation.lean`**
   - actual canonical `rtFluxInterp` from face moments (real-coefficient moment functional extension included);
   - pressure L2 projection/interpolation;
   - global piecewise interpolation single-valuedness;
   - commuting divergence and local/global L2 approximation orders.
6. **`DiscreteError.lean`**
   - global discrete solution definition, physical load moments `f_r`, error variables;
   - error equation derived from the global KKT/weak-divergence equations;
   - consistency residual and global stability estimate instantiating the abstract error template for the concrete scheme.
7. **`GlobalConvergence.lean`**
   - named root theorem(s) for `r=1` and `r=2` (or the declared target `r=2` if a documented scope reduction is approved) with declared mesh/coefficient/boundary classes, L2 error orders, no LP assumption, and no tuning parameters.
8. **`GlobalPhysicalBridge.lean` (P5)**
   - global all-moment shared-face gluing from global DOFs;
   - global physical conservation/weak-divergence theorem for the assembled solution and each boundary class;
   - final P5 bridge/root linking the assembled scheme to the locked `pf-rt-tri-v1` spec.
9. **Verification and documentation**
   - `python3 scripts/lean_verify.py gate` PASS with 0 failures/placeholders/custom axioms and standard three axioms;
   - mutation test on the root/P5 conclusions killed;
   - independent review of statements, norm choices, constants, boundary semantics, and spec correspondence;
   - theorem-tree, assumption-ledger, README, and status report updated (separate from this audit report).

### 5.3 Stopping rule

- **Freeze local-variant expansion immediately.** No new `ReferenceMixed*`, `ReferenceDirichlet*`, `ReferenceDyadic*Witness*`, local Taylor/SPD, or local conservation file is on the critical path unless it is imported by one of deliverables 1–9.
- **Progress criterion:** closure is achieved only when deliverables 1–8 compile, the named global root theorem(s) and P5 bridge exist, and deliverable 9 passes. Counting local theorem totals is explicitly not closure.
- **Blocker rule:** if a deliverable hits a mathematical obstruction, stop after the project’s standard attempt threshold and write a structured blocker report (theorem, exact Lean goal/context, mathematical classification A–E, attempted approaches, minimal missing lemma, next distinct strategy). Do not substitute another local variant for the blocked scheme-level obligation.
- **Scope rule:** if the full spec scope (all boundary types, all coefficient classes, `r=1,2`) cannot be closed in one round, narrow the root theorem by a documented, explicit scope reduction (e.g. constant tensor first, one boundary family) rather than silently weakening definitions or adding unproved assumptions. The narrowed theorem must still be scheme-level (global assembled solution + error estimate), not another local/reference diagnostic.
- **No circular proxy:** no LP assumption, no tuning/penalty parameter, no replacement of L2 norms by semi-norms, no assumption equivalent to the conclusion, and no `sorry`/`admit`/custom axioms.

---

## 6. Bottom line

The tree has enough local algebra, local SPD/KKT, local Piola/moment identities, and depth-1/2 geometric scaffolding to begin a global assembly. It does **not** yet have a scheme-level proof, and adding more depth-n incidence or local boundary/taylor variants will not create one. The next campaign should spend its budget on the global mesh/incidence/DOF assembly and global KKT/boundary operator, then interpolation/error equation and the P3/P4 root, with P5 global gluing as the final bridge.

