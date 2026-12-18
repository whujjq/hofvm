# Independent mathematical/formal review — pf-rt-tri boundary, incidence, and KKT layers

- Review date: 2026-12-18
- Reviewer: independent subagent `pfrttri-boundary-review`
- Repository HEAD: `0418396d16e37f6b612c3686cc29c9fafaf31135`
- Reviewed commit range: `3d311e9^..0418396` (the commits that introduced and documented the layers below)
- Review type: theorem statements, hypotheses, circularity, witness nonzeroness, KKT gauge/bijection, and consistency with the locked spec and the theorem/assumption ledgers. Not compile-only.

## Verdict

**No blocker** in the formal truth of the reviewed theorems.

- No false Lean theorem was found.
- No import/dependency cycle was found among the reviewed PFRTTri files.
- All extra hypotheses are explicit (`ha`, `hdet`, `hanti`, `hF`, `hBF`, `hcompat`, etc.); no hidden analytic or geometric assumption was found beyond those binders.
- The nonzero witness claims are genuinely nonzero: each balance theorem proves the boundary value is exactly `1` (not merely `≠ 0`), and the RT1/RT2 gluing witnesses prove the shared moment values `+1` and `-1` explicitly (see §2).
- A spot check of `HOFVM/PFRTTri/ReferenceDirichletKKT.lean` passed (`lean_verify.py check`: 2 theorems, 0 placeholders/axioms, 0 `#print axioms` failures). No `sorry`/`admit`/custom `axiom` appears in the 15 reviewed files.

**However, there is a major documentation/semantics defect** that blocks citing these layers as coverage of the locked spec's **Dirichlet** boundary condition, and a second major consistency gap between the constraint-matrix convention used by the mixed layers and the one used by the locked spec/numerical adapter. Neither issue makes a stated Lean theorem false, but both must be corrected/annotated in the docs and before these results are composed into a scheme-level theorem.

## 1. What is mathematically correct

### 1.1 First-level dyadic incidence (`ReferenceDyadicIncidence`)

- `faceMate` is an involution (`faceMate_mate`).
- `dyadicBoundary_eq` lists exactly the six fixed child faces; `mem_dyadicBoundary_iff` identifies the boundary set with the fixed points.
- The three interior face equalities (`(0,1)↔(3,1)`, `(1,2)↔(3,2)`, `(2,0)↔(3,0)`) are proved as equal images of the reference edges under the four first-level child maps.
- The boundary-subset lemma proves the six fixed faces lie on the reference triangle boundary.

This is correct for the first dyadic level. Limitations are explicit in the file/docs: it is not a recursive multilevel incidence theorem, and the equalities are set equalities, not a signed face-orientation/normal theorem.

### 1.2 First-level physical conservation (`ReferenceDyadicFirstPatchConservation`)

- `dyadicChildJ_det_pos` is proved for all four children (`det = 1/4`).
- The finite-patch physical measure-balance theorems are applied to `Cell := Fin 4`, with the matching conditions discharged by `mem_dyadicBoundary_iff`, `faceMate_mate`, and the explicit `hanti` hypothesis.
- The conclusion is the correct total-divergence identity: sum of the four physical divergence integrals equals the sum of the boundary-face physical moments.

The only substantive caveat is that `hanti` is the **zeroth** reference-face-moment anti-symmetry (`actualFaceMoment ... 0 ... = - actualFaceMoment ... 0 ...`), not full conforming-flux (all face-moment) continuity; see §3, Minor 1.

### 1.3 Nonzero witnesses

The constructions use `dofLeftInverse` / `dofLeftInverseRT2` to prescribe exact rational reference moment vectors. The moment-row bridges (`actualFaceMoment_basisLin_eq` and its RT2 analog) are proved via `dofMatrix * dofLeftInverse = 1`.

| File | Coefficient support | What is proved |
|---|---|---|
| `ReferenceDyadicFirstPatchWitness` | RT1: child 0 has moment row 0 = 1; child 3 has interior row 6 = 1; children 1,2 vanish | `hanti` holds; four-child physical balance = `1` |
| `ReferenceDyadicFirstPatchWitnessRT2` | RT2: child 0 has moment row 0 = 1; child 3 has interior row 9 = 1; children 1,2 vanish | `hanti` holds; four-child physical balance = `1` |
| `ReferenceDyadicFirstPatchWitnessNonzeroGluing` | RT1: child 0 has rows 0 and 2 = 1; child 3 has row 2 = -1 | `hanti`; balance = `1`; lemmas **prove** `actualFaceMoment 1 0 (basisLin firstPatchCoeffA2) = 1` and `... firstPatchCoeffM2 = -1` |
| `ReferenceDyadicFirstPatchWitnessRT2NonzeroGluing` | RT2: child 0 has rows 0 and 3 = 1; child 3 has row 3 = -1 | `hanti`; balance = `1`; lemmas **prove** `actualFaceMomentRT2 1 0 ... = 1` and `-1` |

Thus the internal gluing **is genuinely nonzero** in the sense of the theorem's zeroth reference moment. It is not merely a "zero times nonzero" witness. One qualification: the nonzero gluing is demonstrated for the zeroth face moment only; the theorem's `hanti` does not require or prove higher-moment/full-trace conformity (Minor 1).

### 1.4 Real DOF matrices (`ReferenceRTDofReal`)

- The real cast matrices are proved to have left and right inverses by explicit rational computation, hence `mulVec` is bijective and every real vector has a unique coefficient preimage.
- This is a correct **matrix-level** statement. It does not explicitly define or link a real-coefficient extension of `actualFaceMoment`; the existing `actualFaceMoment` is stated on rational `VecPoly` data. See Minor 4.

### 1.5 Face-moment parametrizations (`ReferenceDirichletRT1`, `ReferenceDirichletRT2`)

- `dofMatrixRT1R * freeFluxN = fluxInteriorMomentEmbedding` (and RT2 analog) is proven.
- `rt1_flux_decomposition` / `rt2_flux_decomposition` correctly split an arbitrary coefficient vector into the face-moment lift and the free interior-flux part.
- `rt1PrescribedFlux_faceMoment` / `rt2PrescribedFlux_faceMoment` correctly prove the prescribed face moments.

The algebra is correct, but the **Dirichlet** label is not the locked spec's Dirichlet semantics; see Major 1.

### 1.6 Local gauge KKT (`ReferenceDirichletKKT`)

- The theorem takes arbitrary prescribed face-moment data `g`, lifts it inside the mass RHS, and invokes the proved pure-Neumann gauge bijection.
- It proves existence and uniqueness for arbitrary `rhs0`, `rhs1`, `rhs2`, with explicit `ha : 0 < a` and `hdet : 0 < ac - b^2`.
- The mass shift `rhs0 - freeFluxNᵀ (rt1MassMatrix a b c (rt1FaceLift g))` is correct for the free-interior mass block.

Caveats: the constraint block is not shifted by the lift (absorbable into the arbitrary `rhs1`), and the theorem does not assert the full lifted flux solves the full mixed system with a specified divergence RHS. Also the boundary-condition label is wrong relative to the spec; see Major 1 and Minor 3.

### 1.7 Pure-Neumann compatibility (`ReferencePureNeumannCompatibility`)

- `gaugeSquareKKT_multiplier_zero_of_compatible` is correct: if `B k = 0`, `g·k ≠ 0`, and the pressure RHS `r1` is orthogonal to `k`, then any gauge-KKT solution with last component `0` has gauge multiplier `r1` component zero. The proof uses the transpose identity correctly.
- The concrete RT1/RT2 applications use the proved kernels of `freeWeakConstraintMatrixRT1/RT2`, and `constantPressureVec3/6` has self dot product `1`.
- The compatibility condition is a genuine local compatibility condition for the free-flux singular problem.

Caveats: only the zero-boundary-flux homogeneous problem is covered; the gauge vector is `e0 = (1,0,0)`, not the spec's mean-zero `∫u_h = 0`; the theorem proves the forward implication, not a formalized iff; see Minor 2.

### 1.8 Reduced KKT (`ReferenceReducedKKT`)

- The abstract theorem is correct: `QuadPosDef W`, injective `F.mulVec`, and injective `(Fᵀ B).mulVec` imply `QuadPosDef (Fᵀ W F)` and bijectivity of the reduced KKT map `(x,u) ↦ (Fᵀ W F x - Fᵀ B u, -(Fᵀ B)ᵀ x)`.
- No hidden assumption; all three hypotheses are explicit and used.

### 1.9 Concrete mixed spaces and data (`ReferenceMixedRT1`, `ReferenceMixedRT2`, `ReferenceMixedBoundaryData`)

- The matrices `F` and `FRT2` are correctly proved to encode the selection of the stated free moment rows (columns of the inverse matrices). Injectivity of `F.mulVec` and `FRT2.mulVec` is correctly proved.
- The displayed reduced constraint matrices and their full-column-rank proofs are correct. Independent arithmetic verified:
  - RT1: `Fᵀ * constraintMatrixRT1` matches the displayed `6×3` matrix; its first three rows have nonzero determinant `864`.
  - RT2: `FRT2ᵀ * constraintMatrixRT2R` matches the displayed `12×6` matrix; rows `10,1,2,3,4,5` have nonzero determinant `27993600000`.
- Therefore the KKT bijection/existence-uniqueness theorems are algebraically true for the matrices stated.

Caveats: the labels "Dirichlet edge0 / Neumann edges1,2" and the choice of free moment rows are inverted relative to the locked spec's weak-Dirichlet/essential-Neumann convention (Major 1), and the constraint matrix used is the unweighted divergence transpose rather than the weak mass-weighted constraint used by the numerical adapter and by the Dirichlet/pure-Neumann layers (Major 2). `ReferenceMixedBoundaryData` proves the edge0 face moments and the mass-RHS shift correctly, but it does not state the constraint-block shift from the lifted flux (absorbable into arbitrary `rhs1`; Minor 3).

## 2. Findings by severity

### Blocker

None. No theorem in the 15 files is false, no dependency cycle, no hidden assumption invalidating a statement, and no witness nonzero claim fails.

### Major 1 — "Dirichlet" naming and reduced subspace are inverted relative to the locked spec/numerical implementation

The locked candidate spec (`research/energy/candidates/pf-rt-tri/spec.md`, lines 58–90) and the numerical adapter (`py/fvm_research/adapters/pf_rt_tri.py`, lines 9–12) define:

- **Dirichlet (weak):** add `-<g_D, tau.n>` to the RHS for test functions with nonzero normal trace on `Γ_D`; **boundary flux moments on `Γ_D` remain free unknowns** (spec lines 79–81).
- **Neumann (essential):** **fix boundary face flux moments** on `Γ_N` to `q_sigma^i = eps * ∫ g_N L_i ds`; test functions have zero normal trace on `Γ_N`; known flux moments are moved to the RHS (spec lines 82–86).
- **Pure Neumann:** fix boundary flux data, impose the data compatibility condition and gauge `∫_Ω u_h dx = 0` (spec lines 88–90).

Against that convention:

- `ReferenceDirichletRT1`, `ReferenceDirichletRT2`, and `ReferenceDirichletKKT` prescribe **all** face moments (rows `0..5` for RT1, `0..8` for RT2), leaving only the interior flux free. That is the **essential flux-moment / Neumann-type** construction, not the spec's Dirichlet weak condition. No boundary functional `G_D` is defined anywhere in the reviewed Lean files.
- `ReferenceMixedRT1` and `ReferenceMixedRT2` fix **edge 0** face flux moments to zero (rows `0,1` / `0,1,2`) and leave **edges 1,2** face moments free (rows `2..7` / `3..14`). Per the locked spec this is **Neumann on edge 0 and (homogeneous) weak Dirichlet on edges 1,2**, i.e. the opposite of the stated "Dirichlet edge0 / Neumann edges1,2".
- `ReferenceMixedBoundaryData` lifts edge-0 flux moments and shifts the mass RHS by `-Fᵀ W c_N`. That is exactly the spec's **inhomogeneous Neumann (essential) data** procedure on `Γ_N`, not Dirichlet data.
- The spec-correct free rows for "Dirichlet edge0 / Neumann edges1,2" would instead be:
  - RT1: rows `0,1,6,7` free, rows `2,3,4,5` fixed;
  - RT2: rows `0,1,2,9,10,11,12,13,14` free, rows `3,4,5,6,7,8` fixed.
  The current `F`/`FRT2` are the complement. (Independent rank check: the spec-correct free-row reduced constraints are also full column rank — RT1 rank 3/3, RT2 rank 6/6 — so the current choice is not forced by singular algebra; it is simply a different boundary partition.)
- Consequently `ReferenceDirichletKKT` solves a gauge-augmented all-fixed-flux (Neumann-type) problem; it does not solve the spec's weak-Dirichlet local problem (which would keep boundary flux moments free and add `G_D` to the RHS). The `ReferencePureNeumannCompatibility` theorem only covers the homogeneous zero-boundary-flux case; nonzero pure-Neumann boundary data and the corresponding compatibility shift are not formalized.

**Required correction/caveat:** rename or re-scope these layers as essential-flux / Neumann face-moment layers, or add a separate weak-Dirichlet layer with free boundary flux moments and the boundary functional. At minimum, `docs/theorem-tree.md`, `docs/assumption-ledger.md` (G5, G7, G8), and README must not present them as Dirichlet-boundary coverage. The current G5 caveat ("prescribed face-moment / normal-flux moment interface, not equal to complete pressure Dirichlet global boundary assembly") is directionally incomplete: under the locked spec this is the **Neumann essential** rule, not a partial pressure-Dirichlet assembly.

### Major 2 — Constraint-matrix convention mismatch between the mixed layers and the spec/numerical adapter

- The locked spec imposes the weak constraints `(div q, chi)_K = (f, chi)_K` (spec line 56); the numerical adapter builds `B` from `ref["Cq"]` with entries `∫ (div ψ_a) χ_j` (`py/fvm_research/adapters/pf_rt_tri.py`, assembly loop around lines 236–264; `probe/energy/divmatch-rt/probe.py`, lines 208–237), and solves for pressure basis coefficients (`lam = M^{-1} * moments` in `manufactured_dofs`, `probe/energy/divmatch-rt/probe.py`, lines 654–680). For monomial pressure basis, this `B` is `Dᵀ M_p`, the **weak mass-weighted constraint**, i.e. Lean's `weakConstraintMatrixRT1/RT2` (`ReferenceWeakNeumannKernel`, `ReferenceWeakNeumannKernelRT2`).
- `ReferenceDirichletRT1/RT2`, `ReferenceDirichletKKT`, and `ReferencePureNeumannCompatibility` use the weak constraint (`freeWeakConstraintMatrixRT* = Nᵀ Dᵀ M_p`), consistent with the adapter.
- `ReferenceMixedRT1`, `ReferenceMixedRT2`, and `ReferenceMixedBoundaryData` use `constraintMatrixRT1 = Dᵀ` and `constraintMatrixRT2R` **without** `M_p`. Thus the reduced KKT matrix `Fᵀ * constraintMatrixRT1` is not literally the adapter/spec's `Fᵀ B`; it is related by the invertible pressure-column scaling `B_weak = B * M_p`.

Because `M_p` is invertible, injectivity of `Fᵀ B` is preserved under right multiplication by `M_p`, so bijectivity/existence-uniqueness of the reduced KKT system transfers between the two conventions (after a pressure change of variable/RHS scaling). However, **no theorem in the reviewed files states this bridge**, and the two boundary-layer families use different pressure-coordinate conventions:

- mixed layers: pressure unknown corresponds to the unweighted `B = Dᵀ` convention (pressure moment/dual coordinates);
- weak-Dirichlet/pure-Neumann layers: pressure unknown is in coefficient coordinates with `B = Dᵀ M_p`.

The docs/assumption ledger should state which convention each KKT theorem uses and, if the layers are to be composed, prove the invertible-change-of-variable bridge (or use one convention consistently).

### Minor 1 — `hanti` is only the zeroth face moment; "conforming-flux gluing" is too strong

`ReferenceDyadicFirstPatchConservation` (theorem `hanti` at lines 26–28 and 55–57) and the finite-patch theorem only use `actualFaceMoment ... 0` (the zeroth/constant test moment). The file comment calls this "conforming-flux gluing"; `docs/assumption-ledger.md` G3 says "共享面 reference 面矩反号胶合" without saying zeroth moment. Full H(div) conformity for RT1/RT2 would require all face-moment rows, and the central child's edge parametrization is reversed, so higher-moment sign conventions are not addressed. The conservation result is correct for total balance under the zeroth-moment hypothesis, and the witnesses are valid for that hypothesis; the docs should say "zeroth shared-face moment anti-symmetry" and not imply full conforming flux continuity.

### Minor 2 — Pure-Neumann gauge vector and compatibility scope

- The Lean gauge `constantPressureVec3/6 = (1,0,0)` with `gaugeSquareKKT` imposes `u_0 = 0` (constant-pressure coefficient normalization). The locked spec and adapter impose `∫_Ω u_h dx = 0` (in coefficient coordinates this is `g = M_p e_0`, not `e_0`; adapter lines 312–329 build `gvec_j = ∫ χ_j`). Both are valid nondegenerate gauges for the constant-pressure kernel, but they are not the same gauge matrix/solution. The Lean theorem proves bijectivity for its gauge; it is not the exact gauge used numerically.
- `referenceRT1/RT2_pureNeumann_compatible_exists_unique` proves `hcompat ⇒ multiplier = 0` and existence/uniqueness for the compatible gauge-KKT solution with zero boundary moments. The converse direction ("multiplier = 0 ⇒ compatibility") is immediate from the KKT equations but is not a separate theorem, contrary to the "iff"/"precisely when" wording in `HOFVM/README.md` line 115 and the file header. The theorem-tree formula "multiplier given by dotProduct r1 constantPressure" is derivable from the proof but not stated as its own theorem.
- No inhomogeneous pure-Neumann boundary-data compatibility theorem (including the lifted boundary flux contribution) is present; `ReferenceDirichletKKT` does not impose a compatibility condition. The assumption ledger's "全局纯 Neumann 兼容/边界数据未证" is appropriate, but the gauge-vector difference and the one-direction formalization should also be noted.

### Minor 3 — Mass-block-only shifts and missing full-system assertions

`ReferenceDirichletKKT` and `ReferenceMixedBoundaryData` shift only the mass/free-flux RHS by the lift contribution (`rhs0 - Fᵀ W lift` / `rhs0 - freeFluxNᵀ W lift`). In the full lifted flux system `c = lift + F x`, the constraint block also receives a `Bᵀ lift` contribution. Because `rhs1` is universally quantified and arbitrary, the theorems remain true; but they do not state that the lifted flux satisfies the full mixed/divergence system for a specified physical RHS. If these layers are composed into a scheme-level statement, the constraint RHS shift (`rhs1 = rhs1_phys + Bᵀ lift`, sign according to the chosen convention) must be added explicitly. Also, no Dirichlet boundary functional `G_D` (required by spec for weak Dirichlet data) is defined.

### Minor 4 — Real DOF bijection is matrix-level; real moment-functional link is not formalized

`ReferenceRTDofReal` proves bijectivity of the cast matrices `dofMatrixRT1R` / `dofMatrixRT2R`. The existing `actualFaceMoment`/`actualFaceMomentRT2` are defined on rational polynomial data (`basisLin`/`basisLinRT2` with `ℚ` coefficients), so the statement "arbitrary real face/interior moment data uniquely lifts" is a matrix-level statement unless a real-coefficient extension of the basis/moment functionals is defined and linked. Mathematically the extension is linear algebra, but the Lean tree does not contain that explicit bridge. The docs should phrase this as "real cast moment-matrix bijection" rather than an already-formalized real analytic moment unisolvence theorem.

### Minor 5 — Documentation precision/staleness

- `ReferenceMixedRT1` line 13 says "while faces 2..7 are free"; rows `6,7` are interior moments, not faces. Similarly wording should say "moment rows".
- `docs/theorem-tree.md` rows 128–135 retain stale "still pending" scope notes (e.g. "RT2 面矩参数化 ... 仍待完成", "shift 未接入面矩 RHS") even though later rows/files claim those layers are implemented; these should be reconciled with the actual layer names.
- `HOFVM/README.md` line 115 says pure-Neumann "gauge multiplier vanishes iff"; the Lean theorem only proves the forward direction (the converse is obvious but unformalized).
- `docs/assumption-ledger.md` G7 says "edge0 Dirichlet / edge1,2 Neumann" and G8 says "edge0 Dirichlet data"; both should be corrected per Major 1 (edge0 is the essential-flux/Neumann side of the current free complement).

## 3. Required scope caveats (summary)

1. **Dirichlet semantics:** No weak Dirichlet boundary functional `G_D` is formalized. Prescribed face moments are the locked spec's **Neumann (essential)** data. The current `ReferenceDirichlet*` layers are all-face essential flux-moment (pure-Neumann-type) layers; the current `ReferenceMixed*` layers fix edge 0 flux moments and free edges 1,2, i.e. the opposite of the stated "Dirichlet edge0 / Neumann edges1,2" partition.
2. **Constraint matrix:** Mixed layers use unweighted `Dᵀ`; the locked spec/adapter and the weak-Dirichlet/pure-Neumann layers use the weak `Dᵀ M_p`. Bijectivity is invariant under the invertible pressure-column scaling, but the bridge theorem is not formalized and the pressure-coordinate conventions differ.
3. **First-level incidence only:** `faceMate` and the three equalities are first-level; no recursive/multilevel incidence, orientation sign, or global shared-face assembly is proved.
4. **Conservation hypothesis:** `hanti` is only the zeroth reference face moment. The witness nonzero gluing is real but zeroth-moment-only; full conforming flux continuity is not claimed/formalized.
5. **Pure Neumann:** Compatibility is proved for the homogeneous zero-boundary-flux local problem, one direction only, with the coefficient-normalization gauge `u_0 = 0`; the spec's zero-mean gauge `∫u_h =0` and inhomogeneous boundary-data compatibility are not formalized. Global pure-Neumann compatibility/assembly remains open.
6. **Local reference cell only:** No global coupling, cross-cell compatibility, physical Piola boundary assembly, or scheme-level convergence theorem follows from these layers.
7. **Real moment matrix:** The real DOF result is a matrix-cast bijection; the real-coefficient moment-functional extension is not formalized.
8. **Witness scope:** The explicit witnesses are rational coefficient assignments for the first-level four-child patch; they prove nonzero boundary balance and nonzero internal zeroth-moment gluing, not general geometric/DOF gluing or global conservation.

## 4. Reviewed files and commits

Reviewed Lean files (all under `HOFVM/PFRTTri/`):

- `ReferenceDyadicIncidence.lean`
- `ReferenceDyadicFirstPatchConservation.lean`
- `ReferenceDyadicFirstPatchWitness.lean`
- `ReferenceDyadicFirstPatchWitnessRT2.lean`
- `ReferenceDyadicFirstPatchWitnessNonzeroGluing.lean`
- `ReferenceDyadicFirstPatchWitnessRT2NonzeroGluing.lean`
- `ReferenceRTDofReal.lean`
- `ReferenceDirichletRT1.lean`
- `ReferenceDirichletRT2.lean`
- `ReferenceDirichletKKT.lean`
- `ReferencePureNeumannCompatibility.lean`
- `ReferenceReducedKKT.lean`
- `ReferenceMixedRT1.lean`
- `ReferenceMixedRT2.lean`
- `ReferenceMixedBoundaryData.lean`

Also inspected for consistency/terminology:

- `docs/theorem-tree.md`
- `docs/assumption-ledger.md`
- `HOFVM/README.md`
- `research/energy/candidates/pf-rt-tri/spec.md` and `probe/energy/pf-rt-tri/spec.md`
- `py/fvm_research/adapters/pf_rt_tri.py` and `probe/energy/divmatch-rt/probe.py` (boundary/constraint implementation)
- Supporting Lean layers used by the reviewed statements: `ReferenceWeakNeumannKernel.lean`, `ReferenceWeakNeumannKernelRT2.lean`, `ReferencePureNeumannGauge.lean`, `ReferencePhysicalFaceMoment.lean`, `ReferencePhysicalConservation.lean`, `ReferenceDyadicMesh.lean`, `ReferenceRT1DOF.lean`, `ReferenceRT2DOF.lean`, `ReferenceRT1Integrals.lean`, `ReferenceRT2Moments.lean`, `ReferenceRT2PolynomialMoments.lean`, `KktAlgebra.lean`, `KktBijective.lean`, `GaugeBijective.lean`, `LocalConstraintRT1.lean`, `ReferenceRT2Constraint.lean`, `ReferenceRT2KKT.lean`.

Commits (in order) introducing/documenting the reviewed layers:

`3d311e9`, `92edf01`, `437e72b`, `f64be13`, `b500174`, `af823de`, `3e08746`, `9349424`, `44b08e6`, `d03f2df`, `39ff4e4`, `0167487`, `bb306b7`, `8f90f63`, `088e420`, `8ce73da`, `272c794`, `4a5f584`, `b2568ba`, `2accb8a`, `ece0141`, `6cf65f2`, `7c02606`, `bf1fe9d`, `ad54638`, `b65eba8`, `5d3644f`, `dca1fda`, `b3952a4`, `bb5cf65`, `0418396`.

## 5. Verification evidence

- Working tree was clean at review start; HEAD `0418396d16e37f6b612c3686cc29c9fafaf31135`.
- `python3 scripts/lean_verify.py check HOFVM/PFRTTri/ReferenceDirichletKKT.lean`:
  - Overall status: PASS (51.24 s)
  - 1 file audited, 0 placeholders/axioms, 2 theorems checked, 0 `#print axioms` failures
  - 2 theorems, both unconditional
- `grep` over all 15 reviewed files found no `sorry`, `admit`, or custom `axiom`.
- Import-graph scan of all `HOFVM/PFRTTri/*.lean` found no cycles.
- Independent exact-rational arithmetic recomputed the reduced constraint matrices for `ReferenceMixedRT1`/`ReferenceMixedRT2` and their selected-submatrix determinants, confirming the displayed matrices and full-column-rank claims.
- Only this report file was created; no Lean file or other project document was edited.
