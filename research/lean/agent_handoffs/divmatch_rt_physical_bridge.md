# Lean blocker handoff: divmatch-rt physical RT bridge

Date: 2026-12-15

## Snapshot

**THEOREM:** `divmatch_rt_reference_element_matches_abstract_B` (not yet declared)

**CURRENT GOAL:** No Lean goal exists yet. The claimed bridge would identify the local physical RT degrees of freedom and divergence-pairing matrix on an affine reference cell with the abstract `ProbeDivmatchRT.Topo.B`/`FD`/`CD` model.

**LOCAL CONTEXT:** `probe/energy/divmatch-rt/probe.lean` defines `FD Cell Face := (Face × Fin 2) ⊕ Cell` and `CD Cell := Cell × Fin 2`. `Topo.B` is an abstract signed face-moment jump plus one cell bubble row. `W` is any positive-definite matrix. The file contains no polynomial vector fields, reference-cell geometry, Piola map, trace, normal moment, or geometric Gram integral. Existing proved results are conditional algebraic identities for these abstractions.

**MATHEMATICAL MEANING:** The current abstract row/DOF counts do not match physical RT₁ elements. On a triangle, `RT₁ = P₁² ⊕ x·P̃₁` has dimension 8, with six degree-1 edge-normal moments and two interior DOFs; `div RT₁ = P₁` has dimension 3. On a tensor quadrilateral, `RT₁ = Q₂,₁ × Q₁,₂` has dimension 12, with eight edge-normal moments and four interior DOFs; `div RT₁ = Q₁,₁` has dimension 4. The Lean abstraction has respectively 7/9 flux indices per cell (six/eight face moments plus one bubble) and only 2 multiplier rows per cell. Thus an equality to the physical RT₁ matrices cannot be proved by adding a Piola lemma to the present model; the interfaces themselves need replacement.

**PREVIOUS ATTEMPTS:** The existing 26-theorem file proves the abstract KKT, conservation, kernel, projection, and `1/12` regression. It explicitly records `div RT_r = P_r`, physical RT basis construction, and geometric spectral constants as unproved gaps. No physical-geometry proof attempts are recorded; do not repeat the abstract algebra as if it discharged them.

**CURRENT BLOCKER:** **B — formalization/interface mismatch**, preceded by a model specification mismatch. This is not a Lean tactic failure. The exact reference element family, basis/DOF ordering, and which element family to implement first must be fixed before a valid theorem statement exists.

**NEXT ATTEMPT:** Define the reference triangle `RT₁` first with its eight coefficient DOFs and three `P₁` divergence moments; separately define rectangular `Q₂,₁ × Q₁,₂` with twelve DOFs and four `Q₁,₁` moments. Prove exact dimensions and divergence-map surjectivity, then define contravariant Piola transport and prove preservation of integrated normal moments before attempting global face assembly. Keep the abstract `Topo.B` theorems as reusable algebraic lemmas, not as the physical bridge.

**SUCCESS CRITERION:** A checked Lean theorem giving (1) the concrete local RT basis/DOF maps, (2) the concrete divergence matrix into the stated multiplier space, and (3) equality of its shared face-normal moments under reference-to-cell maps. The theorem must compile with no placeholders and standard axioms only. A subsequent theorem must connect the assembled physical Gram/KKT matrix to `Bᵀ W⁻¹ B`; only then can the present abstract P1–P4 theorems be cited as evidence for the implemented scheme.

## Skill/tool note

The installed `lean-formalization` skill names `scripts/check_skill_version.py`, but that checker is absent from the installed skill directories, so its version could not be verified. No Lean source was changed in this handoff.
