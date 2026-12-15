# divmatch-rt asset audit: RT/FVE + physical/geometry/boundary bridges

Date: 2026-12-15
Worker: `rt-assets`
Research question: For the existing `divmatch-rt` mixed RT/FVE reference, what is defined and verified today (physical spaces, DOFs, bilinear form/energy, discrete flux, boundary/load treatment, numerical evidence, Lean theorems), and which exact bridges are missing for the project contract (real cell moments, general Dirichlet/Neumann/mixed boundaries, physical RT Piola assembly, single-valued face flux = `dE/dy`)?

All paths below are repository-relative unless absolute. Claims are separated into **spec claims**, **verified numerical/exact artifacts**, **historical Lean checks**, and **unverified/blocked**.

---

## 0. Bottom line

`divmatch-rt` is implemented as a mixed Raviart–Thomas (RT) complementary-energy / FVE reference on bounded, structured parallelogram (and diagonal-split triangle) grids with constant isotropic coefficients, `r=1,2`. The on-disk Python probe defines genuine local RT spaces, shared face-flux moments, cell multiplier moments `Q_K = div RT_r(K)`, the complementary-energy Gram `W_K`, the load `(f, chi)_K`, and a weak all-boundary Dirichlet term. It verifies local conservation, face-moment antisymmetry, reproduction, pure-Neumann kernel/spectrum diagnostics, and observed `r+1` pressure convergence on its tested domain. It does **not** establish the project contract: there is no single-valued face flux that is the derivative of an energy with respect to oriented face-difference variables (the energy variables are the flux moments themselves; `∇_q E = Wq = Bu`, not `q`), no general Dirichlet/Neumann/mixed boundary implementation or test, no physical RT/Piola Lean bridge, no mesh-uniform stability theorem, and no error estimate. The Lean file contains an abstract `r=1` incidence/Gram kernel with a historical successful compilation log, but the mandated fresh gate timed out and that abstraction's interfaces do not match physical RT₁ (see §4). The tested domain is **not** periodic despite the "periodic" label in README/closeout/registry/assumption-ledger (§2.6).

---

## 1. Artifact inventory and provenance

| Artifact | What it is | Status on disk |
|---|---|---|
| [`research/energy/candidates/divmatch-rt/spec.md`](../../../../research/energy/candidates/divmatch-rt/spec.md) | Original candidate spec (173 lines), SHA-256 `148fb223…a08f297` | Exists. `fluxRule` is the **stale** wording (says flux is the face DOF itself / `∂E/∂q|_stationary = W^{-1}Bu`); lacks the Lean-verifier appendix. |
| [`probe/energy/divmatch-rt/spec.md`](../../../../probe/energy/divmatch-rt/spec.md) | Working spec (228 lines), SHA-256 `c6de7013…150754b` | Exists. Has the corrected `fluxRule`/boundary read and `mathSketch` appendix (`:55-66`, `:137-190`). It is a **different file/hash** from the candidate spec. |
| [`probe/energy/divmatch-rt/probe.py`](../../../../probe/energy/divmatch-rt/probe.py) | Numerical probe (1559 lines): RT reference elements, assembly, solve, phase checks/mutations | Exists; this is the only implementation. mtime 2026-12-15 16:00. |
| [`probe/energy/divmatch-rt/probe.lean`](../../../../probe/energy/divmatch-rt/probe.lean) | 718 lines; abstract `r=1` algebraic kernel | 43 `theorem` declarations; 26 `#print axioms` entries (`:682-706`); no physical RT basis/Piola. |
| [`probe/energy/divmatch-rt/lean-output.txt`](../../../../probe/energy/divmatch-rt/lean-output.txt) | Historical Lean output | 26 lines `depends on axioms: [propext, Classical.choice, Quot.sound]`; warnings only; no error line. mtime 2026-12-14 13:21. |
| [`probe/energy/divmatch-rt/findings.csv`](../../../../probe/energy/divmatch-rt/findings.csv) | Numerical result table | Exists. 61 data rows: 42 `green`, 16 `red`, 3 `n.a.`; 5 duplicate rows, hence 56 unique `(phase,name,metric)` rows and 11 distinct red assertions (`M2–M5` are re-run in `mut-repro`). mtime 2026-12-15 15:49. |
| [`probe/energy/divmatch-rt/findings.md`](../../../../probe/energy/divmatch-rt/findings.md) | Lean/verification findings note | Exists; says abstract-kernel verdict "proved" (`:5-7`), records the abstract-model honesty boundary (`:11-15`) and D-class gaps (`:71-76`). It is not a numerical `report.md`. |
| [`probe/energy/divmatch-rt/probe.log`](../../../../probe/energy/divmatch-rt/probe.log) | Output log of a `--phase all` run | Exists; ends `总耗时 96.2s` (`:89`). mtime 2026-12-14 12:58, older than `findings.csv`. |
| `probe/energy/divmatch-rt/mutation1-sign.txt`, `mutation2-constant.txt` | Lean mutation red logs | Exist; KILLED at `sign_right` / `p3_death_defect` (summarized in `findings.md:64-69`). |
| [`research/energy/divmatch-rt-closeout.md`](../../../../research/energy/divmatch-rt-closeout.md) | Judge closeout | Prose record of the run and scope; no machine-readable verdict JSON. |
| [`research/lean/agent_handoffs/divmatch_rt_physical_bridge.md`](../../../../research/lean/agent_handoffs/divmatch_rt_physical_bridge.md) | Prior Lean blocker handoff | **Key evidence of the interface mismatch**: no physical RT/Piola in Lean; abstract 7/9 flux indices and 2 multiplier rows vs physical RT₁ 8/12 and 3/4 (`:11-13`). |
| [`docs/FAILURES-hofvm.md`](../../../../docs/FAILURES-hofvm.md) | Failure ledger | divmatch-rt Lean gate timeout entry (`:23-27`); mimetic-flux/hdg-schur/wg-stab lessons (`:55-78`). |
| [`docs/numerical-experiments.md`](../../../../docs/numerical-experiments.md) | Numerical ledger | divmatch-rt rerun (`:209-214`); notes fresh Lean run timed out/open. |
| [`docs/theorem-tree.md`](../../../../docs/theorem-tree.md) | Lean asset ledger | divmatch-rt abstract-kernel entry (`:1-13`). |
| [`docs/assumption-ledger.md`](../../../../docs/assumption-ledger.md) | Assumption/binder ledger | E-RT1–E-RT4 open obligations (`:258-267`). |
| [`research/energy/candidates/REGISTRY.md`](../../../../research/energy/candidates/REGISTRY.md) | Dated registry | `:21` old "待验证"; `:42` usable-in-scope/requested-contract-open snapshot. |

### 1.1 Provenance caveats (verified against disk)

- **Two spec versions with different hashes.** The candidate spec (`148fb223…`) still contains the stale `fluxRule` text at `:55-65` and lacks the corrected non-identification paragraph and appendix; the probe spec (`c6de7013…`) has them. The closeout (`:44`) says the candidate spec was corrected for `Q_{r,r}`, but the on-disk candidate copy still differs. Do not treat either hash as a locked scheme spec without the Judge choosing one.
- **The "periodic" scope label is not supported by `probe.py`.** No periodic face identification exists. `build_quad_mesh`/`build_tri_mesh` make a unit square grid (`probe.py:382-387`), `finalize_mesh` marks single-incidence faces as boundary (`:390-416`), `build_rhs` applies `gfun` to every boundary face (`:573-581`), and `free_interior_face_mask`/`restrict` remove boundary face DOFs for the pure-Neumann checks (`:633-651`). Convergence runs use `gfun = 0` homogeneous Dirichlet (`:1244-1248`). This contradicts the "periodic"/"周期" wording in `README.md:59,240`, `research/energy/divmatch-rt-closeout.md:15-16`, `docs/assumption-ledger.md:263`, `research/energy/candidates/REGISTRY.md:42`, and `docs/numerical-experiments.md:209`. (`docs/agent-handoff.md:26` only says "限域数值可复跑" and does not claim periodicity.) The actual tested boundary evidence is bounded-domain all-Dirichlet (weakly enforced) plus homogeneous pure-Neumann.
- **No `report.md` or numerical verdict JSON.** `probe.py:36` promises `report.md`; none exists. The only numerical verdict artifacts are prose (closeout, reliable-construction, ledger) plus `findings.csv`/`probe.log`.
- **Run provenance not fully sealed.** `findings.csv` (mtime 15:49) is older than `probe.py` and `findings.md` (mtime 16:00); `probe.log` (mtime 2026-12-14) is older than `findings.csv`. The values in `probe.log` and `findings.csv` agree where checked, but disk timestamps do not establish that the current `probe.py` produced the current CSV or that the log is from the same run. No exit code is embedded in `lean-output.txt`/`probe.log` (exit 0 and 96.2 s are reported in `research/energy/divmatch-rt-closeout.md:13-14` and `research/energy/reliable-construction.md:38`).
- **Docstring vs code on `W_K`.** `probe.py:21-22` says `W_K` is assembled by high-order Gauss quadrature of the basis; the actual `local_W` uses exact rational reference Gram tensors `Pk` and the affine Piola scaling `W = (Jᵀ Λ⁻¹ J) / detJ` (`probe.py:239-285`). Gauss quadrature is used for `f`, `g`, and cell/edge integrals, not for `W_K`.
- **Row-count wording.** Closeout `:14` counts "16 expected-red mutation checks" and "3 n.a."; the CSV indeed has 16 red rows, but 5 are duplicate re-runs of M2–M5, so there are 11 distinct red assertions. `analysis` of the CSV gives 42 green / 16 red / 3 n.a. exactly.
- **Lean timeout ledger discrepancy.** `docs/FAILURES-hofvm.md:26` says a subsequent direct `lake env lean` completed and printed the 26 axiom lines; `docs/numerical-experiments.md:214` says the direct run did not complete in the observation window and was interrupted. A rerun output with 26 axiom lines exists at `probe/energy/_aggregate/logs/divmatch-rt-probe.lean.rerun.log`; this supports historical completion but not a fresh mandated `lean_verify.py check` pass.

---

## 2. What is actually defined and implemented

### 2.1 PDE / sign convention / discrete spaces

- Sign convention: `q = -Λ∇u_ex`, `f = div q = -Δu_ex`; the boundary natural term is `G_a = <g, τ_a·n>` with `g = u_D` (`probe.py:12-13`). Thus the model problem is `-div(Λ∇u)=f` with flux `q=-Λ∇u`.
- Local flux space: `RT_r(K)`.
  - triangle: `[P_r]^2 + x̃ P̃_r` (reference monomial generator, `probe.py:88-100`);
  - tensor quadrilateral: `P_{r+1,r} × P_{r,r+1}` (`probe.py:101-108`).
  - Only affine triangles and parallelograms (`J` constant per cell, `probe.py:327-329,332-387`); general polygons are explicitly out of scope in the spec (`probe/.../spec.md:215-218`, M1).
- Multiplier space: `Q_K := div(RT_r(K))`, implemented as `P_r` on triangles and `Q_{r,r}` on quads (`probe.py:131-137,208-230`; spec `:33-40`). This correction matters: reading quad as total-degree `P_r` breaks reproduction and is recorded as a note (`findings.csv:49-50`; `probe.py:1075-1091`).
- Reference DOF functionals (`probe.py:163-187`):
  - face normal moments `q_σ^i = ∫_σ q·n_σ L_i(2t-1) ds`, `i=0..r` (`:163-176`, evaluation `:438-450`);
  - interior moments `∫ ξ^a η^b ψ_comp dξ` (`:151-159,177-183`).
- Exact rational DOF matrix `D` and inverse `C = D^{-1}`; `assert m == len(vecs)` (`probe.py:160-161,163-187`). Thus unisolvence of the chosen reference basis is checked by invertibility of the explicit rational matrix in the tested `(kind,r)` cases, not by a written proof.
- Affine contravariant Piola is implemented in the local Gram: `W_K = (1/detJ) Σ_{k1,k2} (Jᵀ Λ⁻¹ J)[k1,k2] Pk[k1,k2]` (`probe.py:277-285`), where `Pk` are exact reference Gram matrices (`:239-263`). Face orientation flips use `chi_i = (-1)^i` and the cell-outward sign `eps` (`:390-416`).

### 2.2 Exact DOF list and counts (`r=1,2`)

Global independent face DOFs are **one shared normal-moment set per face** (`q_σ^i`, `i=0..r`); `H(div)` conformity is encoded by sharing one global index per `(face,i)` and using `eps` for the two-cell sign (`probe.py:551-555`, `:906-926`; spec `:44-53`). Cell interiors carry local RT DOFs (not shared). Cell multipliers `u_K^j` are one set of `Q_K`-basis moments per cell and are the global unknowns after flux elimination (`probe.py:519-532`; spec `:44-53`).

| Element | `r` | Face DOFs per face | Local interior flux DOFs per cell | Local RT flux DOFs per cell | Cell multiplier DOFs per cell (`dim Q_K`) |
|---|---:|---:|---:|---:|---:|
| triangle | 1 | 2 | 2 | **8** | **3** (`P_1`) |
| triangle | 2 | 3 | 6 | **15** | **6** (`P_2`) |
| quad | 1 | 2 | 4 | **12** | **4** (`Q_{1,1}`) |
| quad | 2 | 3 | 12 | **24** | **9** (`Q_{2,2}`) |

Sources: face/interior counts from `probe.py:143-161,177-183`; `Q_K` monomial counts from `:131-137`; global indices `ndof = nf*(r+1) + nc*ni`, `nu = nc*|active Q|` from `:519-532`. On an `n×n` quad grid, `nf = 2n(n+1)`, `nc = n²`; on the triangle split, `nf = 3n²+2n`, `nc = 2n²` (`probe.py:347-378`). For example at `n=8`, r=1: quad has 288 shared face DOFs, 256 cell-multiplier DOFs, and 64×4=256 local interior flux DOFs; tri has 416 shared face DOFs, 384 cell-multiplier DOFs, and 128×2=256 local interior flux DOFs. These are **not** all active in the condensed operator: the reduced operator `A = BᵀW⁻¹B` is on the cell multiplier moments only (`probe.py:615-622`), while the probe's direct saddle solve also carries the local flux DOFs (`:589-596`).

**Cell moments vs face flux moments.**
- `u_K^j` (Q_K-basis coefficients, called cell pressure moments/multipliers) are the genuine independent primal/multiplier unknowns; they enter the constraint pairing `(u, div τ)`/matrix `B` and the condensed matrix `A` (`probe.py:565-571,610-622`; spec `:49-53`).
- `q_σ^i` are the shared face flux moments; the physical face flux on a face is `F̂_{K,σ}^i = ε_{Kσ} q_σ^i` (`spec.md:60-62`; `probe.py:920-926`).
- The RT interior flux moments are local (cell-internal) DOFs; they are not shared across faces. They are present in the saddle system but are not global unknowns after flux elimination.
- The load is the moment vector `f_r[K,j] = (f, χ_j)_K` (`probe.py:478-485,582-587`), not a reconstructed pointwise load. This is the pairing of `f` with the multiplier basis `Q_K`.

### 2.3 Energy, constraints, KKT, and assembled operator

- Complementary energy:
  `E(q) = 1/2 Σ_K q_Kᵀ W_K q_K`, `(W_K)_{ij} = ∫_K (Λ⁻¹ φ_j)·φ_i dx` (`probe/.../spec.md:20-29`; `probe.py:277-285`). `W_K` is SPD for `Λ≻0` in exact arithmetic; the probe assembles it from exact rational reference tensors then maps by Piola.
- Hard divergence constraint, the candidate's core repair:
  `∀χ∈Q_K: (div q, χ)_K = (f, χ)_K` (spec `:31-36`), assembled as `Bᵀ q = f_r` with `B` columns from `Cq[j,a] = ∫_ref div(ψ_a) χ_j` (`probe.py:565-571`; `Cq` computed `:208-230`).
- KKT system solved in the probe:
  `[W  -B;  Bᵀ  0] [c; u] = [-G; f_r]`, i.e. `W c = B u - G`, `Bᵀ c = f_r` (`probe.py:589-596`); condensed operator `A = BᵀW⁻¹B` (`:610-622`). `G` is the boundary Dirichlet term defined below (`:573-581`).
- Symmetry is Gram symmetry at the discrete level; the probe checks `||A-Aᵀ||` exactly on a rational 2-cell quad patch and numerically on small grids (`findings.csv:21-24`; `probe.py:759-852,891-909`).
- Kernel: the probe tests pure homogeneous Neumann by removing boundary face DOFs, then computes `ker A` and mass-normalized generalized eigenvalues (`probe.py:1098-1188`). The Lean algebra proves conditional `ker A = ker B`, `ker B = constants`, and Dirichlet-mode SPD for the abstract model (`probe.lean:354-476`), subject to explicit `W.PosDef`, connectivity, and inhabitancy binders.
- **No symmetric positive definiteness numerical test for the Dirichlet-constrained real operator** was found: `p1_checks` tests symmetry of `A` but not eigenvalues with Dirichlet data (`probe.py:900-929`). The closeout itself says "boundary Dirichlet route unimplemented in the numerical campaign" (`divmatch-rt-closeout.md:36`).

### 2.4 Quadrature, boundary, and load treatment

- Source/load cell quadrature: Duffy/tensor Gauss (`probe.py:453-475`), default `nq = r+4`; `(f,χ_j)_K` computed at `:478-485`. Boundary/mass edge quadrature for `g`: 12-point Gauss in `t∈[0,1]` (`:423-435`). `W_K` is exact-rational reference Gram plus Piola (no quadrature), with a rational-truth comparison in `findings.csv:41-44`. `p4_checks` compares solutions at `nq=7` vs `11` for one r=1 case (`:1341-1352`). No general proof or declared exact quadrature order for non-polynomial `f/g` is on disk; spec M4 leaves this open (`probe/.../spec.md:221-223`).
- Boundary implementation is **all-boundary homogeneous/weak Dirichlet or homogeneous pure Neumann only**:
  - `build_rhs` applies `gfun` to every boundary face (`f['boundary']`, `probe.py:573-581`), with `G_a = ε*(2i+1)∫_0^1 g(F(t)) L_i(2t-1) dt` (`:428-435`). There is no boundary-type tag or mixed-partition selector.
  - Nonhomogeneous Dirichlet is exercised in the rational/float patch and reproduction tests by passing `uex` as `gfun` (`probe.py:910-912,1061-1064`).
  - Convergence rates use `gfun = 0` homogeneous Dirichlet (`:1244-1248`) with exact `u = sin(πx)sin(πy)` vanishing on the boundary.
  - "Pure Neumann" is implemented by fixing/removing all boundary face DOFs (`restrict`, `:633-651`; `free_interior_face_mask`, `:644-651`), i.e. homogeneous zero normal flux. There is no nonzero Neumann datum, no pure-Neumann compatibility/source check, and no mixed boundary test.
- `G` enters the boundary flux balance once per boundary face; the probe's P1 check reports all-`χ` constraint residual, mean conservation row, and interior face antisymmetry (`findings.csv:23,25`; code `:913-929`), but does not separately test a one-sided boundary-flux sum or load-variation sensitivity.

### 2.5 Face flux and why it is not `dE/dy`

The corrected spec states the distinction explicitly (`probe/.../spec.md:55-66`):

- `q = W⁻¹Bu` is the constrained-energy minimizer; its face components are the physical face flux moments.
- `∇_q E = Wq = Bu` is the KKT potential / constraint conjugate. It is **not** the physical flux `q` itself.
- The primal condensed energy `Ê(u) = 1/2 uᵀA u - f_rᵀu` has gradient `Au - f_r = Bᵀq - f_r`, whose components are cell residuals; it is zero at the solution. It is not a face flux.
- Therefore the current formulation does **not** satisfy the SM-VFVM-style contract "physical face flux = derivative of energy with respect to oriented face-difference variables". The probe/spec has no energy variable `y` of oriented face differences: the energy variables are the flux moments `q` (face + interior RT DOFs), while the face-difference-like objects in Lean (`u_L - u_R` moment jumps) are entries of the constraint matrix `B`, not variables of a primal energy (`probe.lean:114-118`). The spec itself says if the user contract requires this, one must construct an equivalent face-difference energy or change the method; the KKT identities cannot be substituted (`probe/.../spec.md:66`; also `:143-152`).
- This is corroborated by the closeout (`:40`) and reliable-construction (`:51`), and by the handoff (`docs/agent-handoff.md:55`): `Wq=Bu` is not physical `q`, and `∇_u Ê=Bᵀq` is a cell residual; the face-flux/energy-gradient contract is not met.
- Caveat on naming: the Lean theorem `p1_energy_gradient_face_flux` is titled "energy gradient = single-valued face flux" (`probe.lean:293-300`), but its actual statement is `A W *ᵥ u - f = Bᵀ *ᵥ (W⁻¹Bu) - f`, i.e. an identity between the cell residual and `Bᵀq`. It does not prove `q = dE/d(face difference)`. The corrected probe spec's `fluxRule`/appendix is the authoritative reading; the theorem name/docstring is misleading if quoted without its statement.

### 2.6 Mesh families and evidence scope

`probe.py` builds structured parallelogram grids with `e1=(Lx/n,0)`, `e2=(0,Ly/n)` (`build_quad_mesh`/`build_tri_mesh`, `:382-387`); triangles are the diagonal split of each parallelogram (`:365-379`). Distortion tests use sheared/anisotropic parallelogram cells with `shear∈{0,0.5,0.9}`, aspect∈{1,3,7}, n=4, and only test kernel dimension (`:1162-1187`). There are no non-structured polygonal meshes, no 3D meshes, no variable-coefficient convergence tests, and no mixed-boundary tests. The tested "quad" and "tri" families are both structured affine grids, not two independent non-structured shape-regular families required by README §1 target scope (`README.md:31`).

---

## 3. Numerical evidence actually on disk

| Claim | Evidence (artifact + locator) | Status |
|---|---|---|
| `probe.py --phase all` reproduced, exit 0, ~96.2 s | closeout `:13-14`; reliable `:38`; `probe.log:89` (`总耗时 96.2s`); `findings.csv` exists | Reported in prose/ledger; raw CSV/log exist; **exit code not embedded**; timestamps do not prove same-run provenance (§1.1). |
| 61 rows: 42 green / 16 red / 3 n.a.; 16 expected-red incl. mutations | `findings.csv` (61 rows; counted directly) | Verified. 5 red rows are duplicates, so 11 distinct red assertions. |
| Exact 2-cell quad r=1 patch: `A=Aᵀ`, rows = divergence moments, no non-face local term, face antisymmetry, `χ=1` pure face row | `findings.csv:21`; `probe.py:759-852` (sympy exact rational) | Verified exact rational patch. |
| Shared face flux antisymmetry and local balance; full-χ constraint residual, χ=1 conservation, `F̂_K+F̂_L` | `findings.csv:23,25`; `probe.py:900-929` (quad n=3, tri n=2, r=1); `:920-926` | Verified numerically (float) and symbolically for the patch; arbitrary-state identity, not solution-only. Boundary completeness not covered. |
| `div RT_r = Q_K` rank check | `findings.csv:37-40`; `probe.py:1022-1031`; `Cq` `:208-230` | Rank = dim Q = 4/9 (quad r=1/2), 3/6 (tri r=1/2); verified numerically with float `Cq`. |
| `W_K` construction matches exact rational truth | `findings.csv:41-44`; `probe.py:1033-1043`; `local_W` `:277-285` | Verified for the four `(kind,r)` cases (max error 2.84e-14). |
| Death-cause regression: P₀ defect 1/12, P_r defect 0 | `findings.csv:10-13`; `probe.py:936-988` | Verified exact rational (P₀=1/12, P₁=0) and float single-cell RT₁ residual ≤5.6e-15. |
| Polynomial reproduction: tri/quad r=1 P₂, r=2 P₃ | `findings.csv:45-48`; `probe.py:1022-1073` | Verified: worst residual ≤1.192e-10 over 7/11 fields. Patch grids bounded; nonhomogeneous Dirichlet data supplied via `uex`. |
| Rates: quad/tri r=1 2.000; r=2 3.000, L² pressure, n=8..64 | `findings.csv:51-58`; `probe.py:1244-1287`; `probe.log` rates lines | Verified output on **bounded structured** grids with constant Λ=I and homogeneous Dirichlet `sin(πx)sin(πy)`. Not periodic. Conservation residual max ≤3.24e-13 in the log (`probe.log`, closeout `:16`). |
| Pure-Neumann kernel=1, mass-normalized gap ~9.87, no checkerboard mode; distorted family kernel=1 | `findings.csv:26-36`; `probe.py:1098-1188` | Verified numerically in tested scope (r=1, constant Λ, n=2..16, built-in parallelogram family). **Raw λ_min⁺ decays** (fitted raw exponents 0.366 quad, 0.931 tri; mass-normalized exponents 0.003/−0.001); closeout calls this mass-normalized result "numerically supported" (`:36`). No mesh-uniform theorem. |
| P₀ multiplier mutation: exact 1/12 defect and rate collapse | `findings.csv:11,14,59`; `probe.py:955-957,980-988,1290-1315` | Verified (red-light, expected). |
| W asymmetry/drop-face/two-face-DOF/drop-basis mutations | `findings.csv:1-9,15-20`; `probe.py:1386-1482` | Verified expected red; 5 duplicate rows as noted. |
| P4: zero free parameters; geometry/Λ scaling; nq invariance | `findings.csv:60-62`; `probe.py:1322-1357`; parameter registry `:58,539-541` | Verified in tested scope. No stabilization/penalty. General quadrature exactness and degenerate polygon pseudo-inverse remain open. |
| Lean abstract kernel: 26 axiom-audited theorems, standard axioms | `lean-output.txt:1-130` (26 `depends on axioms` lines, standard three); `findings.md:5-7`; `probe.lean:682-706` | **Historical successful compilation log only**; no fresh gate pass. |
| Fresh Lean gate | `docs/FAILURES-hofvm.md:23-27`; `docs/numerical-experiments.md:213-214`; `research/lean/proof_attempts.jsonl:42,103` | **Blocked**: mandatory gate timed out at 120 s; direct `lake env lean` completion conflicts between ledgers (see §1.1). No new pass claimed. |
| Mutation Lean logs | `mutation1-sign.txt`, `mutation2-constant.txt`; `findings.md:64-69` | Historical KILLED evidence; source-level mutations reverted in `probe.lean:709-717` (comment). |
| Physical RT/Piola Lean bridge | absent; `probe.lean:11-17`; `research/lean/agent_handoffs/divmatch_rt_physical_bridge.md:11-13,19-21`; `docs/theorem-tree.md:5` | **Open**. No RT basis, Piola, trace, normal moment, or physical Gram integral in Lean. |
| General boundary/load closure | absent; `probe.py:573-587,633-651`; `probe/.../spec.md:224-225`; no mixed/Neumann code | **Open**. |
| Face flux = `dE/dy` | absent/structurally not satisfied; `probe/.../spec.md:55-66,143-152`; closeout `:40`; reliable `:51` | **Open / target-contract not met**. |

**Not verified on disk:** a fresh run of `python probe.py --phase all` by this audit (out of scope); a fresh `lean_verify.py check`; a numerical `report.md`/verdict JSON; the origin of `probe.log`; the "periodic" claim; any mixed/Neumann nonzero boundary result; any flux/energy/load accuracy metric; any mesh-uniform stability lower bound; any error-estimate theorem.

---

## 4. Lean evidence and physical bridge

### 4.1 What the Lean file actually states

`probe.lean` is an **abstract `r=1` incidence/Gram model**, explicitly declared not to be the formalization of RT element theory (`probe.lean:11-17`):

- `FD Cell Face := (Face × Fin 2) ⊕ Cell` ("two face moment components plus one cell bubble index") and `CD Cell := Cell × Fin 2` ("two cell multiplier rows") (`probe.lean:44-50`).
- `Topo` supplies a two-cell-per-face incidence with oriented `sign` (`:68-88`); `Fhat` is the signed single-valued face moment `ε q_σ^i` (`:97-98`); `B` has face rows = moment jumps and one bubble row per cell (`:114-118`). `W` is an arbitrary positive-definite matrix.
- Audited groups (`probe.lean:682-706`; summaries `findings.md:18-62`):
  - P1: face antisymmetry, cell balance, divergence-moment row, Hessian symmetry, `Au-f = Bᵀq-f`, first variation, conservation `χ=1` row, div-match row, KKT equivalence (10 audited `#print axioms` entries);
  - P2: energy formula, `ker A = ker B`, `ker B = constants`, conditional positive definiteness, boundary SPD, unmatched-spurious contrast (6 entries);
  - P3: L²-orthogonal projection reproduction, defect orthogonality, exact `1/12` / P₀ / P₁ pairings, `p3_flux_degree` (9 entries);
  - P4: parameter-free conservation and solution determinacy (2 entries);
  - plus `fin2_cases` (1).
- `#print axioms` output has 26 entries, all exactly `[propext, Classical.choice, Quot.sound]` (`lean-output.txt`); no `sorry`/`admit` in source (the only grep match is a comment at `probe.lean:716`). There are 43 `theorem` declarations in the file, so "26 theorems" means the 26 axiom-audited declarations, not the file's total declaration count.

### 4.2 Axiom and gate status

- Historical output: `lean-output.txt` has 26 standard-axiom lines and warnings only; `findings.md:5-7` reports exit 0. This supports a **historical** successful compilation of the abstract kernel.
- Fresh mandated gate: `python3 scripts/lean_verify.py check probe/energy/divmatch-rt/probe.lean` timed out at 120 s twice (`docs/FAILURES-hofvm.md:23-27`); the current status is **not a fresh Lean pass**. The direct `lake env lean` result is recorded inconsistently (FAILURES says completion / numerical-experiments says incomplete); a rerun log with all 26 axiom lines exists but no mandated gate success.
- Lean mutations: 2/2 KILLED at the intended constants (`findings.md:64-69`; logs `mutation1-sign.txt`, `mutation2-constant.txt`), historical.

### 4.3 Why the physical bridge is absent (exact mismatch)

1. **No physical spaces or geometry in Lean.** `probe.lean` has no polynomial vector fields, reference-cell geometry, trace, normal moment, Piola map, quadrature, or geometric Gram integral (`research/lean/agent_handoffs/divmatch_rt_physical_bridge.md:11`; `probe.lean:11-17`).
2. **Interfaces do not match physical RT₁.** The abstract per-cell flux-incidence count is 7 (triangle) / 9 (quad) (`FD` has 2 face moments per incident face plus one bubble), and it has 2 multiplier rows per cell (`CD`); physical RT₁ on a triangle requires 8 flux DOFs and `dim P₁ = 3` multiplier rows, and on a tensor quad 12 flux DOFs and `dim Q_{1,1} = 4` multiplier rows (`handoff:13`; compare the §2.2 table). This is a cardinality/interface obstruction, not a missing lemma: the handoff concludes "an equality to the physical RT₁ matrices cannot be proved by adding a Piola lemma to the present model; the interfaces themselves need replacement" (`handoff:13`). The correct next attempt is to define reference RT₁ concretely with eight coefficient DOFs and three `P₁` divergence moments (and separately the quad `Q_{2,1}×Q_{1,2}` with twelve DOFs and four `Q_{1,1}` moments), prove dimension/divergence surjectivity/unisolvence, then prove affine Piola preservation of integrated normal moments (`handoff:19`). Success criterion: a checked theorem with concrete basis/DOF maps, concrete divergence matrix into the stated multiplier space, and equality of shared face-normal moments under reference-to-cell maps; a subsequent theorem must connect the assembled physical Gram/KKT matrix to `BᵀW⁻¹B` (`handoff:21`).
3. **Python has the affine physical assembly, Lean does not.** The numerical probe builds exact reference spaces and affine Piola Gram (`probe.py:143-285`) and matches exact rational values, but the Lean abstraction is not connected to that assembly. Thus even the existing abstract P1–P4 statements cannot be cited as evidence for the implemented scheme until the bridge is proved (`handoff:21`).
4. **Missing stability/boundary relatives.** Open obligations in `docs/assumption-ledger.md:262-265`: E-RT1 (concrete RT/div surjectivity/gradient inclusion/Piola), E-RT2 (global H(div) assembly and one-sided boundary closure), E-RT3 (`ker B` characterization and mesh-uniform spectral gap; D-class), E-RT4 (load moments/quadrature and nonperiodic boundary). Only E-RT1's Python rank/reproduction pieces and a structured constant-coefficient probe are on disk.

---

## 5. Gate-by-gate assessment against README §2

README gate definitions are at `README.md:40-48`; the target contract is at `README.md:7-27`.

| Gate | Evidence-backed status | Evidence locators and exact missing bridge |
|---|---|---|
| **D0: added solution DOFs** | **Met in tested numerical scope; formal/physical bridge open.** Independent DOFs are listed with counts in §2.2; cell multiplier moments enter `B` and the condensed operator `A`; exact rational reference `D` inversion and `rank(Cq)=dim Q` checks pass for tri/quad r=1,2. But there is no Lean/geometric proof that `CD` equals the physical `Q_K` moment space; the Lean abstraction has 2 multiplier rows vs physical 3 (tri) / 4 (quad) and 7/9 vs 8/12 flux incidences (`handoff:13`). | Evidence: `probe.py:143-187,208-230,512-571`; `findings.csv:37-40,45-48`. Missing artifact: checked physical RT/DOF unisolvence/div-image theorem (`docs/theorem-tree.md:5,9`). |
| **P1: local conservation** | **Met in tested numerical scope (exact patch + float grids), abstract Lean identities; general boundary/general-mesh bridge open.** Shared single face-moment index and opposite `ε` signs give arbitrary-state antisymmetry; `χ=1` constraint row is volume conservation. Boundary term exists for all-boundary Dirichlet (`G`); no mixed/nonzero Neumann test, no separate one-sided boundary-flux accounting. | Evidence: `findings.csv:21,23,25`; `probe.py:900-929`; `spec.md:68-75`; `probe.lean:231-243,316-335`. Missing: general boundary partition and physical Lean assembly. |
| **P2: SPD and kernel** | **Partial.** `A=BᵀW⁻¹B` symmetry is checked exactly on a rational patch and numerically; pure-Neumann kernel=1 and mass-normalized gap ~9.87 are observed on tested structured grids; distorted-family kernel=1. But raw `λ_min⁺` decays under refinement; no mesh-uniform proof; no numerical Dirichlet SPD eigenvalue test; general Λ/mesh open. | Evidence: `findings.csv:26-36`; `probe.py:1098-1188`; abstract conditional Lean `probe.lean:354-476`; open binder `docs/assumption-ledger.md:264`. Missing: physical-assembly kernel/coercivity theorem with h-independent constant (Brezzi–Fortin/discrete Poincaré). |
| **P3: consistency and accuracy** | **Partial.** Polynomial reproduction P₂/P₃, observed L² pressure rates `r+1` (2.000/3.000) on bounded structured grids, conservation residual, death regression. Not present: separate physical face-flux accuracy, energy consistency error, load/boundary accuracy, error estimate, nonhomogeneous Neumann/mixed, variable Λ, non-structured families, 5–6 levels. | Evidence: `findings.csv:10-13,41-58`; `probe.py:1022-1073,1244-1287`; `README.md:45`; remaining fog `spec.md:221-223`. Missing: all separate P3 components except reproduction/rates and an error theorem. |
| **P4: no hand tuning** | **Met in tested scope** (empty free-parameter registry; `W` fixed by geometry and Λ; no penalty/stabilization; scaling and `nq` invariance checks pass). Open: general quadrature-order proof for non-polynomial data, degenerate-polygon pseudo-inverse, and a general parameter audit beyond the code registry. | Evidence: `findings.csv:60-62`; `probe.py:58,1322-1357`; spec `:111-116`. |
| **B: boundary completeness** | **Open/fails the stated contract.** Only all-boundary weak Dirichlet (homogeneous in convergence, nonhomogeneous in patch/reproduction) and homogeneous pure Neumann (boundary face DOFs removed) are present. No nonzero Neumann data, no mixed partition, no pure-Neumann compatibility/source test, no boundary partition tags. The "periodic" label is unsupported. | Evidence: `probe.py:573-587,633-651,1246-1248`; `spec.md:224-225`; `README.md:47`. Missing: all nonhomogeneous Neumann/mixed/pure-Neumann-compatibility code and tests. |
| **L: formal/physical bridge** | **Open/blocked.** Historical abstract 26-theorem kernel with standard axioms (historical success log); fresh gate timeout; no physical RT basis/Piola/DOF assembly; no theorem `assembled physical matrix = BᵀW⁻¹B`; abstract interface counts mismatch physical RT₁. | Evidence: `lean-output.txt`; `findings.md:5-15,71-76`; `docs/FAILURES-hofvm.md:23-27`; `handoff:11-21`; `docs/theorem-tree.md:5-13`. Missing: exact local reference-element theorem + global assembly theorem (single next gate, §6). |
| **Project contract: face flux = `dE/dy`** (README §1) | **Not met; structural, not currently a bridge.** The energy variables are flux moments `q`; `∇_qE=Wq=Bu`, physical flux is `q=W⁻¹Bu`, and `∇_uÊ=Bᵀq-f` is a cell residual. No oriented face-difference primal variable `y` exists. | Evidence: corrected `probe/.../spec.md:55-66,143-152`; closeout `:40`; reliable `:51`; handoff `:55`. |

---

## 6. Bounded bridge plan (no redesign here)

Ordered, with the cheapest and decisive steps identified. No item below edits shared files or changes the locked mathematical formula; any spec change must be a new version/hash by the owner.

1. **Cheapest — canonicalize/lock one scoped spec and correct the record (documentation only).** Choose one of the two on-disk spec hashes (preferably the probe spec `c6de7013…`, or issue `divmatch-rt-v2`), record the exact boundary/mesh scope, and explicitly state that the on-disk evidence is **bounded structured all-Dirichlet plus homogeneous pure Neumann**, not periodic. Record that the flux/energy-gradient contract is not met. This costs no numerics or proofs and removes the registry/ledger/README contradictions. (A worker may propose the text; the Judge/coordinator owns the shared files.)
2. **Decisive next gate (single gate) — physical reference-element bridge, triangle RT₁ first.** Replace the abstract `FD/CD` interface with concrete physical RT₁ interfaces: reference triangle basis with 8 DOFs (6 face-normal moments + 2 interior) and 3 `P₁` multiplier rows; separately rectangle `Q_{2,1}×Q_{1,2}` with 12 DOFs and 4 `Q_{1,1}` multiplier rows. Prove (i) dimensions/DOF unisolvence, (ii) `div` map surjectivity onto the stated multiplier space, (iii) affine contravariant Piola preservation of integrated normal moments, and (iv) local matrix equality to the Python reference assembly. Keep the existing abstract lemma file as reusable algebra, not as the bridge. Success criterion is the handoff's: checked Lean theorem for concrete local basis/DOF maps, concrete divergence matrix, and shared face-normal moment preservation, standard axioms only (`research/lean/agent_handoffs/divmatch_rt_physical_bridge.md:19-21`). A subsequent module must prove the assembled physical Gram/KKT matrix equals `BᵀW⁻¹B`. Because the current abstraction has 7/9 flux incidences and 2 multiplier rows vs physical 8/12 and 3/4 (`handoff:13`), a cardinality check alone shows a direct bridge lemma is impossible and the interface must be replaced before any Lean proof work.
3. **Bounded numerical boundary/load audit on the existing method.** Add independent tests (new probe phase, no formula change) for a nonzero Neumann datum, a mixed Dirichlet/Neumann partition, pure-Neumann compatibility with a nonzero source and documented gauge, one-sided boundary-flux sums, and load/boundary perturbation sensitivity. Also report separately physical face-flux error, energy error, load accuracy, and cell-balance residual rather than only pressure L². These are the missing B/P3 artifacts; they can run in parallel with Step 2. Cheapest numerical work: the boundary partition tests reuse the existing `finalize_mesh` incidence/boundary tags.
4. **After Steps 2–3: real-mesh kernel and mesh-uniform stability.** Prove `ker B` is exactly the constants for the concrete RT/H(div) assembly and a mesh-uniform lower bound in the mass/reference norm (Brezzi–Fortin or discrete Poincaré) under explicit shape-regularity assumptions; do not replace constants by `h`-dependent ones (`docs/assumption-ledger.md:264`; `AGENTS.md` rule 5). Split `probe.lean` into dependency-preserving modules so the 120 s check budget is met, then rerun `lean_verify.py check`, mutation tests, and the binder/axiom audit. This closes P2/L for the physical operator.
5. **Scope decision, not a bridge: face flux = `dE/dy`.** Either lock a separate candidate whose energy is written on oriented face-difference variables `y` and satisfies the single-valued `face_flux = dE/dy` identity with the same flux in the cell balances, or record `divmatch-rt` as `usable-in-scope FVE reference / target not met`. Do not claim the contract from the KKT identity (`probe/.../spec.md:55-66`; closeout `:40,60-65`).

**Single next gate:** **Step 2, the concrete physical RT₁ reference-element bridge (then its global assembly theorem).** The cheapest prerequisite is Step 1 (spec/scope reconciliation); the cheapest decision-relevant check is the interface cardinality test in Step 2, which already fails for the current abstract model. The flux/energy-gradient recast (Step 5) is a separate formulation decision and should not be attempted as a proof bridge on this spec.

---

## 7. Open questions / not found

- **No fresh Lean pass on disk.** `lean-output.txt` is historical (mtime 2026-12-14); the mandated gate timed out at 120 s (`docs/FAILURES-hofvm.md:23-27`). The direct `lake env lean` completion claim conflicts between FAILURES and numerical-experiments (§1.1). Whether a modular split makes the gate pass is not tested.
- **No numerical `report.md`/verdict JSON.** `probe.py:36` claims `report.md` is written; it does not exist. The only run result artifacts are `findings.csv`, `probe.log`, and prose ledgers. Run provenance is not sealed by timestamps (CSV older than current `probe.py`; log older than CSV).
- **"Periodic" is not found in the code.** No periodic face identification; the evidence is bounded structured all-Dirichlet/Neumann. The source of the "periodic" wording in README/closeout/registry/assumption-ledger/numerical-experiments is not explained by any artifact inspected here.
- **General boundaries are not implemented.** No nonzero Neumann data, no mixed partition, no pure-Neumann compatibility test; the only Neumann path is fixing boundary face DOFs to zero. The spec's M5 fog (`probe/.../spec.md:224-225`) is open.
- **No physical face-flux error, energy error, load/boundary accuracy, or convergence theorem.** Rate evidence is only pressure L² on bounded structured grids, constant isotropic `Λ=I`, homogeneous Dirichlet `sin(πx)sin(πy)`, four levels `n=8..64`, `r=1,2`. Distorted-family tests only check kernel dimension, not rates. No 5–6 levels, no non-structured polygonal family, no rotated/variable coefficient tests, no 3D.
- **No mesh-uniform stability proof.** The mass-normalized spectral gap is numerically flat (~9.87, exponents 0.003/−0.001) on n=2..16, but the raw `λ_min⁺` decays (0.366 quad / 0.931 tri); no theorem/constant bound on disk. The Dirichlet-constrained numerical SPD route is also absent.
- **No physical RT/Piola Lean bridge.** No theorem connects `probe.lean`'s `W`, `B`, `FD`, `CD` to polynomial RT spaces, reference geometry, divergence surjectivity, Piola maps, or the Python-assembled matrices. The current interface cardinalities (7/9 flux incidences, 2 multiplier rows) cannot match physical RT₁ (8/12, 3/4); the handoff records this as blocker B (`handoff:13,17`).
- **No face-difference energy variable.** No primal `y` of oriented face differences exists in the probe; the Lean `B` face rows are cell-moment jumps used as constraints, not an energy variable. The contract `face_flux = dE/dy` is therefore not merely unproved; the current formulation does not instantiate it (`spec.md:55-66`).
- **`26 theorems` wording.** The file contains 43 `theorem` declarations; 26 are `#print axioms`-audited. Any citation of "26 theorems" should name the audited subset (`probe.lean:682-706`).
- **`p1_energy_gradient_face_flux` is misnamed relative to its statement.** Its statement is `Au - f = Bᵀ(W⁻¹Bu) - f`, a cell residual identity, not `q = dE/d(face difference)` (`probe.lean:293-300`). Do not cite the name alone as evidence for the project contract.
- **Novelty not established.** The construction is in the established mixed RT / mixed-to-FV neighborhood (`closeout:46-56`; `reliable-construction:59`); no systematic high-order novelty comparison is on disk.
- **No independent reviewer artifact** for this candidate beyond the closeout prose; no final verdict JSON; no `report.md`. The closest reviewer statement is the agent handoff at `research/lean/agent_handoffs/divmatch_rt_physical_bridge.md`.
