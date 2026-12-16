# Group 4 — Historical / archived schemes developed in this repository

Scope: schemes designed or reimplemented in this repository that are **outside the current energy-format candidate pool**. All paths are relative to `/Users/jage/AI/hofvm`. Status labels follow the repository's own wording.

## Terminology clarification (two different "P2-SIPG" objects)

- **Standard P2-SIPG / P2-DG baseline** (`py/sipg_p2_experiment.py`, `py/cim_fvm/baseline_sipg.py`): exterior classical Arnold-type symmetric interior-penalty DG, reimplemented for comparison. DOFs are standard P2 Lagrange on triangles: 3 vertex values + 3 edge-midpoint values = 6 scalars/cell. It is **not** a cell-internal-moment scheme and **not** a new repository scheme.
- **HOFVM "CellMom" P2-SIPG prototype** (`HOFVM/Basic.lean`, `Bilinear.lean`, `Coercivity.lean`, `FluxGeneral.lean`, `Lax.lean`): the same P2 polynomial space written in 6 moment coordinates `(u, m_x, m_y, H_xx, H_xy, H_yy)` with a single-valued SIPG face flux (symmetric average of reconstructed gradients + penalty jump). This is the repository's formal precursor; adding least-squares (LS) moment recovery eliminates the 5 moments from the global unknowns and produces route A below.
- **Route A / explicit internal-moment FVM** (§2): only the cell average is global; gradient/Hessian (and higher Taylor) moments are recovered locally. This is the archived main scheme.

---

## 1. Standard P2-SIPG / P2-DG baseline (external method reimplemented)

**Era / status.** Early baseline and verification vehicle (2026-12-03 to 2026-12-07); historical/superseded; not project-designed. Used as the Lean-facing SIPG check and later as route A's comparison baseline.

**Formulation / DOFs.** `-div(Λ grad u)=f` on `Ω=(0,1)²` (homogeneous Dirichlet in convergence runs). P2 DG on triangles, 6 Lagrange DOFs/cell (3 vertices, 3 edge midpoints). Bilinear form `a_h(u,v)=Σ_K∫_K Λ∇u·∇v - Σ_σ∫_σ({{Λ∇u}}·n[v]+{{Λ∇v}}·n[u]) + Σ_σ(η/h_σ)∫_σ[u][v]`; penalty `η_σ=η·σ_max(Λ)/h_σ`, default `η=20`. Triangle quadrature: 6-point Dunavant degree 4; edge: 3-point Gauss. Standard SIPG orders: L² 3 (`p+1`), broken H¹ 2 (`p`) for P2.

**Verified results** (`docs/numerical-experiments.md` lines 9–63; reproduced Windows + Mac):
- A1 quadratic reproduction 1.11e-16; A2 symmetry 1.78e-15; A3 `λ_min` 6.4e-3 > 0; A4 conservation 4.34e-14; A5 L² order 3.00; A6 H¹ order 2.00; A5' anisotropic `Λ=[[10,3],[3,1]]` L² 3.00; A5'' perturbed mesh L² 3.32.
- Λ=I, η=20: L² errors `3.07e-4, 3.85e-5, 4.84e-6, 6.08e-7, 7.61e-8` at n=8…128 (orders 2.99, 2.99, 2.99, 3.00); H¹ `2.93e-2, 7.41e-3, 1.86e-3, 4.65e-4, 1.16e-4` (orders ~1.98–2.00).
- Baseline at n=128: 196,608 DOFs, L² 7.61e-8, gradient 1.16e-4, L² rate 3.00, mean nnz/row 19.7 (`experiments/results-l1/baseline_sipg.csv`).

**Documented bugs / limitations** (`docs/FAILURES-hofvm.md`): wrong source `f=-(u_xx+2u_xy+u_yy)` for Λ=I made `sin(πx)sin(πy)` not converge (L²≈0.0927, H¹≈0.87); corrected to `-(u_xx+u_yy)`, restoring L²≈3/H¹≈2. Triangle gradient-transform bug `J^{-T}` vs `J^{-1}` stalled L² at 0.35; edge-orientation mismatch gave linear reproduction ~9e-3; constant `η=20` under-penalized large anisotropic Λ; conservation test had wrong boundary normal and half-averaged boundary gradient. All fixed and archived.

**Artifacts.** `py/sipg_p2_experiment.py`, `py/cim_fvm/baseline_sipg.py`, `experiments/results-l1/baseline_sipg.csv`, `experiments/REPRO.md`, `docs/numerical-experiments.md`, `docs/FAILURES-hofvm.md`. Lean counterpart algebra: `HOFVM/Basic.lean` (`sipgFlux_conservation`, `reconstruct_exact_quadratic`), `Bilinear.lean` (`sipgA_symm`), `Coercivity.lean` (`sipgA_coercivity_reduction`), `FluxGeneral.lean` (`faceFlux_conservation`), `Lax.lean` (`sipg_lax_convergence`).

---

## 2. Route A / HOFVM: internal-moment FVM with LS recovery and single-valued penalty-SIPG flux

**Era / status.** Main developed scheme 2026-12-04 through 2026-12-14; fully archived/superseded by the energy-format campaign on 2026-12-14. This is the scheme in `docs/archive/paper/main.tex`, *"A Compact High-Order Finite Volume Method for Anisotropic Elliptic Equations on Polygonal Meshes"* (Junqing Jia).

**Formulation / DOFs.** Each cell carries a conserved cell average `u_K` plus internal Taylor moments. For degree `k`, `N_k=(k+1)(k+2)/2` scalars/cell: P2 = `u_K` + gradient `m_K` (2) + symmetric Hessian `H_K` (3) = 6; P3 = 10; P4 = 15. Mean-preserving reconstruction `p_K(x)=u_K - ½ tr(H_KΣ_K) + m_K·ξ + ½ ξᵀH_Kξ` (general k: Taylor monomials minus centered moments), `∇p_K=m_K+H_Kξ` for P2. Only `u_K` is a global unknown. Moments are recovered independently of conservation by weighted LS: `min_{q_K∈P_k} Σ_{L∈N(K)} w_KL ((1/|L|)∫_L q_K - u_L)^2`, then `d_{K,α}=∂^α q_K(x_K)`; one vertex ring for `k≤2`, enlarged/adaptively expanded for `k≥3`. Scaled monomial basis `ξ^α/h_K^|α|` controls conditioning.

**Face flux / system.** Single-valued interior-penalty flux `F̂_{K,σ} = -|σ| {{Λ∇p}}_σ·n_σ + |σ| η_σ [p]_σ`, `η_σ=η_0 σ_max(Λ)/h_σ`, `h_σ=max(h_K,h_L)`; boundary faces use one-sided flux with `[p]=p_K-g`. Cell balance `Σ_{σ⊂∂K} F̂_{K,σ} = |K|f_K`. Because recovery and flux are linear in `{u_L}`, this is one sparse linear system for the cell averages. Conservation is structural: `F̂_{K,σ}+F̂_{L,σ}=0` per interior face and global mass telescopes. Implementation uses a uniform 3-point Gauss rule for all face quadrature.

**Parameters / scope.** Default `η_0=10` in the paper and most archived experiments; later diagnostics recommended `η_0=1` for P4 accuracy, with unresolved tension against the theoretical coercivity lower bound (theory wants `4·C_grad < η_σ`; `docs/archive/numerical-scheme-spec.md` §1.2.1). Four mesh families: structured quads, criss-cross triangles, perturbed quads, Kershaw distorted quads. Constant SPD Λ in the energy theorem; anisotropic/rotated tensors tested numerically. Paper gives conditional error analysis up to k≤4 under stability/regularity assumptions (A1–A7), broken-energy and L² estimates stated as `O(h^k)`.

**Numerical results (paper tables).**
- P2, quad, `u₁=sin(πx)sin(πy)`, η_0=10: L² 1.520e-3 and H¹ 7.453e-3 at n=128 (orders 2.00/2.01). Four families: P2 L² EOC 1.95–2.42, H¹ 1.95–2.57; P1 ablation H¹ 1.00–1.22, L² 1.95–2.33. Hessian moments lift **gradient** order 1→2; L² ~2 already comes from linear Taylor. This corrected an earlier claim that Hessian moments gave L² high order.
- P3 (3-point Gauss), quad u₁: L² `1.354e-1, 1.079e-2, 5.382e-4, 2.705e-5`, orders 3.65/4.33/4.31; P4: `2.046e-2, 2.259e-3, 1.566e-4, 1.287e-5`, orders 3.18/3.85/3.60. For u₂=e^x sin y P4 orders are 3.49/4.52/4.83. Paper claims P3≈4, P4≈3.6–4.8 on quads.
- Face quadrature: single-point midpoint `|σ|g(mid)` is exact only for affine integrands and leaves an `O(h²)` quartic reproduction defect (`1.1e-5→7.2e-7`), capping P4 at ≈2.8. Three-point Gauss restores quartic reproduction to `3.95e-14` and P4 to 3.60 (mid-pair 3.85); P3 stays ≈4. Later P4 probe: at η_0=1 P4 rates become 4.77 quad / 4.55 tri / 4.34 Kershaw; at η_0=2, 3.84/3.66/3.71; recovery moments rec3/rec4 remain intrinsically under-ordered ≈2.4/1.
- Conservation: face antisymmetry residual exactly 0; local equation residual etc. between 1e-13 and 3.1e-10 of scale (ledger: local 9e-14–2.6e-11, global mass 1.7e-12–3.1e-10).
- Anisotropy/penalty sweep: all stable second order (η_0=1…40, rates 1.87–2.00); error constant grows ~10× from η_0=1 to 40. `η_σ=η_0σ_max(Λ)/max(h_K,h_L)`.
- Sparsity: bounded stencil; nnz/row saturates at ≤21 (quad) / ≤25 (tri) for P2. P4 needs larger patches (audit: up to 4 rings / 45–46 cells, nnz/row 55–64); the abstract's "one-ring" claim is false for P3/P4.
- SM-VFVM benchmark cross-validation (using route A P3/P4 fluxes, not the SM-VFVM implementation): Ex1 linear solution machine precision ≈1e-14; Ex2 uniform anisotropy P3 `2.70→3.11` (~3), P4 `2.78→4.05` (~4); Ex3 rotating anisotropy β=1e-3 P3 `3.24→4.01` (~4), P4 `2.12→3.25` (~3); Ex4 piecewise tensor 1e4 contrast degrades to ≈1 for both P3/P4 (`table_smvfvm.tex`).

**Documented defects / limitations** (`docs/FAILURES-hofvm.md`, `docs/numerical-experiments.md`, `docs/archive/forensic-audit/DEFECT_LEDGER.md`).
- **Rotated-anisotropy Hessian bug**: manufactured `u₁` Hessian omitted `u_xy=π²cos(πx)cos(πy)`; diagonal Λ only sees `tr(ΛH)`, so rot-aniso cases failed/stalled at error ≈0.13, rates −0.5…0.7 until fixed.
- **Perturbed-mesh NaN**: perturbation 0.3h could flip sliver triangles to negative area; reduced to 0.2h with area checks.
- **Face quadrature** (above): midpoint caps P4 at ~2.8.
- **A6 non-discriminative**: "P1 diagnostics must differ" stayed green with the truncation bug (P1=4.86e-3 vs P2=7.6e-16); a gradient-ratio variant also survived; only A6b (explicit truncation) and an ablation-no-op mutation discriminated. Later rows retract "A6 catches the bug".
- **P4 recovery/stencil**: P4 needs up to 4 rings; a 3-ring 16-cell patch is numerically rank-deficient (`σ_min/σ_0≈3e-18`) because an m×m tensor patch has only m independent averages per axis; 4th-derivative moments carry ~1e-9 relative error. `u₂` is harmonic (f=0), so it does not test source integration.
- **Piecewise tensor failure**: global polynomial LS recovery is not interface-aware; Ex4 (1e4 jump) falls to first order for P3/P4; paper states high order is not claimed for piecewise-discontinuous tensors.
- **Sine-mesh anomaly** (SM-VFVM mesh adaptation): n=32 L² jumps from 2.4e-3 to 1.2e-2 (order 2.67→−3.04); suspected degenerate cells/rank deficiency, unresolved.
- **Non-nested perturbation**: m6/m7 perturbed family used independent random perturbations per level (seed 7, 0.3h), producing negative rates (−0.2…−0.35); rates are meaningless without nested refinement.
- **P3-tri stability**: default 1-ring recovery (σ_min barely above tolerance) drives inf-sup β→0; 2 rings gives β≈0.021–0.054, 3 rings gives uniform coercivity and clean ~4 order; 1-ring at η=4 shows pre-asymptotic rate collapse (n=16 rate 0.11).
- **No coercivity at large η**: bounded Dirichlet P2 `α_h` turns negative at η_0=10, n=64 (≈−0.0055) and strongly negative at η_0=40, though β_h stays positive; the negative mode is a smooth interior mode from non-SIPG penalty truncation. Numerically coercive on [0.62,10] with `α_0≈0.114` (η_0=1), `0.181` (η_0=4); no boundary-local fix restores large η.
- **Variable coefficients**: `σ_max(Λ)` is sampled at cell centroids (not a certified face supremum); Gauss point-count argument assumes constant Λ along the face. Variable/discontinuous coefficients have no route-A theorem.
- **Representation mismatches**: operator-equivalence audit found paper exact face integrals vs Python 3-point Gauss vs Lean `sipgFlux` midpoint; Lean uses centroid-value reconstruction (no mean-preserving correction) and `nstar=rot90(mid−barycenter)`, not a true edge normal (Lean conservation requires an extra normal-antithesis hypothesis; `HOFVM/NstarCounterexample.lean`). Paper `h_K=diam` vs code `h_K=√area`. Paper L² theorem `O(h^k)` vs P3 measured `O(h^{k+1})` (forensic audit calls this a theory/measurement gap; DeepSeek audit argues the defensible theorem is `O(h^k)`, with P3's 4 pre-asymptotic/superconvergent).
- **Neumann / mixed boundaries**: no archived numerical validation for route A; the attempted Neumann small-perturbation stability route failed (`ρ=‖S⁻¹(A−S)‖>1` except one point), so the proof was routed through discrete inf-sup.

**Formal proof campaign (G1–G4) and status.** Archived paper's error theorem is conditional. Last claim: algebraic core S0–S3 proved (0 sorry, standard three axioms), but G1–G4 not all closed. G1 jump wiring: lemma layer closed, recovery-side component bounds open. G2 discrete Poincaré / bounded-domain inf-sup open; periodic Fourier-symbol part proved (`HOFVM/FourierSymbol.lean`: general-μ symbol λ≥(14/9)s for μ≥1, exact interval [1,∞)); boundary-layer leg open. G3 DualCalMatch: definition + assembly layer proved under face-well-formed/alignment hypotheses, actual-mesh alignment open. G4 Gauss quadrature: `HOFVM/GaussQuadrature.lean` `gauss3_exact` etc. proved but not wired into `sipgFlux`; halign/hrhs and variable-coefficient leg open. `docs/archive/convergence-theorem.md` calls P2 broken-energy convergence the minimal complete conditional theorem, L² honest order `O(h^k)`, stability/consistency inputs open.

**Key Lean assets.** `Basic` (`CellMom`, `reconstruct`, `gradP`, `sipgFlux`, `sipgFlux_conservation`), `AvgReconstruction`, `IntegratedFlux`, `AverageLeftInverse`, `EliminatedAssembly`, `RecoveredErrorEquation`, `RecoverySpectral` (`moment_remainder_le`), `ReconApprox`, `BrambleHilbert`, `ConsistencyAssembly`, `DefectBoundsR`, `JumpBounds`, `CellMomHigh`, `AssemblyHigh`, `EndToEndHigh` (`fvm_end_to_end_energy_k3/k4`, `l2_end_to_end_k3/k4`), `EndToEnd` (`fvm_end_to_end_energy`), `EnergyInfSup` (`energy_error_of_infsup`), `EnergyEndToEnd` (`hofvm_energy_convergence`), `CoerciveInfSup` (`infSup_of_coercive`), `P2Energy` (`p2_energy_error_of_infsup`), `FourierSymbol`, `GaussQuadrature`, `DualCalMatch`, `RowFaceIdentification`, `G1Wire`, `BoundaryFace`, `GlobalConsistency`.

**Why archived.** Structural weaknesses W1–W10 in `docs/archive/hofvm2-design-study.md`: recovery dependence/conditioning, non-symmetric eliminated operator, penalty fragility (coercivity only in an interval; large-η instability), norm mismatch, quadrature/operator mismatch, L² dual obstruction, interface-blind recovery, geometry/unisolvency assumptions, cost. The template "cell average only + LS recovery + single-valued conservative flux" was already published by Blanc et al. 2024 (JCP 518:113325), so template novelty failed. Campaign switched to an energy-evidence SPD route.

**Artifacts.** `docs/archive/paper/main.tex` + `tables/` + `figures/`; `docs/archive/numerical-scheme-spec.md`; `docs/archive/cim-fvm-design.md`; `docs/archive/scheme-primer.md`; `docs/archive/convergence-theorem.md`; `docs/archive/missing-proof-obligations.md`; `docs/archive/operator-equivalence-audit.md`; `docs/archive/small-eta-coercivity.md`; `docs/archive/boundary-stability.md`; `docs/archive/p2-energy-theorem.md`; `docs/archive/p3-tri-stability.md`; `docs/archive/face-defect-consistency.md`; `docs/archive/fourier-symbol.md`; `docs/archive/deepseek-audit/`; `docs/archive/forensic-audit/`; `docs/archive/agent-handoff-2026-12-14.md`; `py/cim_fvm/`; `experiments/results-l0/`, `results-l1/`, `results-v2/`, `results-highorder/`; `experiments/results-highorder/probes/`; `docs/numerical-experiments.md` old sections; `docs/FAILURES-hofvm.md`.

---

## 3. CIM-FVM (older compact internal-moment design, single-sided flux)

**Era / status.** Earlier (late 2026-11/early 2026-12) design spec and Python/Lean attempt; archived/superseded by route A. Uses a **single-sided compact flux** reading only the cell's own moments.

**Formulation / DOFs.** Same P2 6-scalar cell content (`u_K`, `m_K`, `H_K`), reconstructed P2 polynomial and optional mean-preserving correction. Flux `F_{K,σ}=-|σ|(∇p_K(mid_σ)·n_σ)` (no neighbor data, no penalty). Conservation update `Σ_{σ⊂∂K}F_{K,σ}=f_K|K|`; moments closed by local LS on a one-ring average patch (`q_K∈P2` fit to neighbor cell averages). Claimed three properties: compactness, internal-moment DOFs, L² O(h²). Design §4 gives an O(h²) chain assuming stability hypothesis A4; model linear diffusion with Λ=I (general anisotropy mentioned as an extension).

**Numerical results.** Python double-track (`tools/cim_fvm_convergence.py`, no longer in tree; results preserved in `docs/archive/FAILURES.md`): tri rates 1.90→1.95 (overall 1.928), quad 2.04→2.02 (overall 2.029) for `u=sin(πx)sin(πy)` at n=32,64,128; low levels pre-asymptotic (tri 1.736); true-moment density residual slope 1.997≈2. Design records an honest correction: convergence order does not track moment-recovery order (rec_rate tri ≈1.00 while L² rate ≈1.95); O(h) recovery plus quadratic reconstruction suffices for O(h²).

**Why archived / limitations.** Single-sided flux is not antisymmetric across an interior face, so it gives no single-valued conservative face flux; "conservation" is a single-cell mass balance, not shared-face cancellation (archive README; route-A spec §2). It lacks a penalty/stability mechanism and a general anisotropic/variable-coefficient theory.

**Legacy Lean.** A five-file `CMath.CIMFVM/` attempt is recorded in `docs/archive/FAILURES.md` (known files: `Basic.lean`, `Properties.lean`, `Convergence.lean`; remaining names not retained). Its later record claims compactness (`edgeFlux_compact`), internal-DOF/reproduction identities, `truncResidual_vref_h2` explicit O(h²) constant, and a conditional "stability⇒L² transfer" theorem with no `sorry` in that five-file snapshot. However the archive index's official summary of the legacy CMath attempts is **"tautological, hollow conservation, 42 sorry placeholders"**, and the legacy files are absent from the tree. Treat that summary as the accepted verdict.

**Artifacts.** `docs/archive/cim-fvm-design.md` (§1.2, §3.3, §6); `docs/archive/numerical-scheme-spec.md` §2; `docs/archive/FAILURES.md`; `docs/archive/README.md`; `docs/archive/LEGACY-CMath.md`; `docs/archive/ROADMAP.md`. Legacy Python `tools/cim_fvm_convergence.py` **not found**.

---

## 4. CMath/HighOrder (legacy "arbitrary-order" attempt)

**Era / status.** Very early CMath-tree attempt before the HOFVM rebuild; archived/replaced. Files are absent from the current tree; names/verdicts recorded in `docs/archive/FAILURES.md` and `docs/archive/LEGACY-CMath.md`.

**Formulation / why archived.** Hermite/Taylor reconstruction with `highOrderFlux`, single-sided face flux, arbitrary-P_k aim. Known ledger files include `Reconstruction.lean`, `MomentSpace.lean`, `Flux.lean`, `FluxConservation.lean`, `MainTheorem.lean`, `Residual.lean`, `GradRecovery.lean`, `ConcreteInstance.lean`, `Convergence.lean`. Audit defects: conservation required an assumption that adjacent cells carry the **same moments** (`mK=mL`), hollow because the single-sided flux is not continuous across a face; main theorem treated consistency/coercivity as independent binders not consuming the actual scheme; the theorem called "reproduction" (`reconPk_eq_eval`) was a trivial coefficient-synthesis identity, not data-to-DOF recovery. Counterexample: zero-gradient flux is zero, and on a non-degenerate field `∑_σ highOrderFlux m Λ v σ = -1 ≠ 0`; only `highOrderFlux_zero_grad` was safe. The Python double track on the HighOrder instance measured residual slope `log(T)/log(h)=2.000000` (ratios 4.0); Lean `#eval` gave `[1/30, 1/120, 1/480, 1/1920, 1/7680]`. This validates only that instance's O(h²) residual, not a general theorem. Deep lesson preserved: true arbitrary order requires data→DOF moment recovery, P_k fluxes, and mesh-level conservation; algebraic identities cannot substitute.

**Artifacts.** `docs/archive/FAILURES.md`; `docs/archive/LEGACY-CMath.md`; `docs/archive/ROADMAP.md` §2; `docs/archive/README.md`. Scripts `tools/residual_h2_slope.py` **not found**.

---

## 5. SM-VFVM (external reference scheme reimplemented in this repository)

**Era / status.** External second-order parameter-free SPD vertex-centred FVM of Cheng, Wu and Zhang; reimplemented in `py/smvfvm/` and used as the benchmark example suite. **Not designed by this repository.**

**Formulation.** Vertex unknowns; per-cell ring-triangle decomposition with edge-difference variables `δ_{K,σ}=u_ν−u_{ν+}`; cell energy `E_K=½Σ_τ S_{K,τ}G_{K,τ}ᵀΛ_τG_{K,τ}`; flux = per-cell energy derivative `F_{K,σ}=∂E_K/∂δ_{K,σ}`; symmetric Hessian/SPD; parameter-free (no penalty). Order 2.

**Results / limitations.** Cross-validation with route A's P3/P4 internal-moment fluxes: Ex1 machine precision 1e-14; Ex2 P3 ~3 / P4 ~4; Ex3 P3 ~4 / P4 ~3; Ex4 piecewise 1e4-contrast tensor degrades to ~1. Current audit (`research/energy/smvfvm-recipe/face-flux-audit.md`) finds the implemented cell flux is **not** a single-valued shared-face flux (`max|s1F1+s2F2|` ~1.8–2.0× flux scale, also at the discrete solution; cell-balance residual nonzero). Only vertex-balance/telescoping holds; route P1 score was corrected 3→1. The energy→Hessian mechanism, SPD/kernel structure, and parameter-free construction remain valuable reference assets.

**Artifacts.** `py/smvfvm/` (`energy.py`, `gradients.py`, `assembler.py`, `mesh.py`, `meshes.py`, `problems.py`, `solvers.py`, `observers.py`, `tensors.py`, `config.py`); `research/energy/smvfvm-recipe/recipe.md`, `cheatsheet.md`, `face-flux-audit.md`; `py/tests/`; `docs/fvm-literature-comparison.md`; `docs/archive/paper/§5.6` + `table_smvfvm.tex`; `README.md` §7.

---

## 6. HOFVM-2 successor directions (design study only; no implemented scheme)

**Era / status.** Archived design branch (2026-12-13, commit `bfe4f72`); never implemented as a scheme.

**Content.** Weaknesses W1–W10: recovery dependence/patch growth, non-symmetric eliminated operator, penalty interval/fragility, norm mismatch, quadrature mismatch, L² dual obstruction, interface-blind recovery, geometry assumptions, cost. Three directions: **A** symmetric energy cell-centred FVM keeping only cell averages (`a_h=Σ_K(Λ∇R_hu_h,∇R_hv_h)_K+s_h`), gated by OP-1; **B** mixed flux-equilibrium moment FVM with a few face unknowns + RT/BDM, judged a relabelled HHO (only OP-4 window); **C** certified adaptive mean-preserving recovery FVM, recommended as the only defensible novelty, targeting uniform spectral bound `c_0I≤MᵀWM≤C_0I`. Key conclusion: the three-ingredient template was already published by Blanc–Hermeline–Labourasse–Patela 2024; template novelty fails. Later current-campaign work found OP-1 false (a counterexample exists), so the symmetric energy route is not blocked by OP-1. No numerical results for A/B/C.

**Artifacts.** `docs/archive/hofvm2-design-study.md`; `docs/archive/hofvm2-research/` (`bibliography.md`, `comparison-matrix.md`, `evidence-table.md`, `novelty-assessment.md`, `open-problems.md`, `proposed-formulation.md`, `theory-summary.md`); `docs/fvm-literature-comparison.md`; `research/energy/op1-hunt/` (later finding).

---

## 7. Assets carried into the current energy-format campaign

Per `docs/agent-handoff.md` §2.1 and `README.md` §7:
- **HOFVM/** (handoff: 63 modules, no actual `sorry`; current tree has 67 `.lean` files) is kept as reusable **energy-route material**, not a current proof obligation. Reusable pieces named in the handoff: `EnergyGram.lean` (`energyBilin_symm`, `gramMatrix_symm`, `energy_posDef`), `P2Energy.lean` (`p2_energy_error_of_infsup`, `p2_energy_error_of_coercive`), `EnergyEndToEnd.lean` (`hofvm_energy_convergence`), `EnergyInfSup.lean` (`energy_error_of_infsup`), `FourierSymbol.lean` (periodic P2 symbol lower bound), `sipgA_symm`, mean-preserving reconstruction, `RecoverySpectral.lean` (`moment_remainder_le`, recovery stability), `ReconApprox.lean`, `BrambleHilbert.lean`, `GaussQuadrature.lean` (`gauss3_exact`), `DualCalMatch.lean`, `RowFaceIdentification.lean`, `G1Wire.lean`, `BoundaryFace.lean`, `GlobalConsistency.lean`. The archived LS+SIPG method is not restarted; its geometric/approximation/Lean assets are reused only when a current energy/FVE derivation consumes them.
- **`py/cim_fvm/`** kept as **negative/control evidence** (archived LS/recovery/SIPG implementation and counterexamples); not the active candidate.
- **`py/smvfvm/`** remains the second-order energy→Hessian **reference** (with the face-flux audit caveat).
- **`py/fvm_research/`** + `py/tests/test_fvm_research.py` are the current M1 common harness; not a historical scheme.
- **Current energy-format candidates** (e.g. `cm-sipg-p1`, `divmatch-rt`, r3g/r3t family) are **excluded from this historical count**; they are recorded under `research/energy/candidates/REGISTRY.md`, `probe/energy/`, and `docs/numerical-experiments.md` (post line 92).

---

## 8. Summary table

| Name | Era / status | Formulation / DOFs | Key result / limitation | Artifact paths |
|---|---|---|---|---|
| P2-SIPG / P2-DG baseline | 2026-12-03–12-07; historical, external method reimplemented | Triangle DG, P2 Lagrange 6 DOF/cell (3 vertex + 3 edge midpoint), SIPG penalty η σmax(Λ)/hσ, 3-pt Gauss edges | L² 3.00, H¹ 2.00, symmetry 1.8e-15, conservation 4.3e-14; source `f` bug fixed; baseline DOF 6× route A | `py/sipg_p2_experiment.py`, `py/cim_fvm/baseline_sipg.py`, `experiments/results-l1/baseline_sipg.csv`, `docs/numerical-experiments.md`, `docs/FAILURES-hofvm.md`, `HOFVM/{Bilinear,Coercivity,FluxGeneral,Lax}.lean` |
| HOFVM CellMom SIPG prototype | 2026-12-03–12-04; formal precursor | 6 moment scalars/cell `(u,m,H)`; single-valued SIPG flux; symmetric bilinear form | `sipgA_symm`, `sipg_lax_convergence`, `sipgA_coercivity_reduction`; conditions/Lax abstract; `nstar` not true edge normal | `HOFVM/Basic.lean`, `Bilinear.lean`, `Coercivity.lean`, `Lax.lean`, `NstarCounterexample.lean` |
| Route A / internal-moment FVM (LS recovery + penalty SIPG) | 2026-12-04–12-14; archived/superseded; old paper scheme | Global unknown `u_K` (cell average); moments `m,H` (and P3/P4 Taylor) recovered by local LS; single-valued SIPG flux η0σmax/hσ; P2 6 / P3 10 / P4 15 scalars/cell; linear sparse system | P2 L²/H¹ ~2; P3 ~4, P4 3.6–4.8 after Gauss fix; conservation machine precision; 4 families + anisotropy; limitations: non-symmetric, penalty-interval fragility, Ex4 (~1), P4 ring/conditioning, variable-λ theory absent, G1–G4 open, template novelty fails (Blanc 2024) | `docs/archive/paper/main.tex` + tables/figures; `docs/archive/numerical-scheme-spec.md`; `docs/archive/{convergence-theorem,missing-proof-obligations,operator-equivalence-audit,small-eta-coercivity,boundary-stability,p2-energy-theorem,p3-tri-stability,face-defect-consistency,fourier-symbol}.md`; `py/cim_fvm/`; `experiments/results-l0,results-l1,results-highorder`; `docs/numerical-experiments.md`; `docs/FAILURES-hofvm.md`; `docs/archive/{deepseek-audit,forensic-audit}/` |
| CIM-FVM | late 2026-11/early 12; archived/superseded old design | P2 6 scalars/cell; single-sided compact flux `- |σ|∇p_K·n`; P2 LS moment recovery; no penalty | tri 1.928 / quad 2.029 L² in Python; single-sided flux breaks interface antisymmetry; conservation is single-cell mass balance; no general theory | `docs/archive/cim-fvm-design.md`, `docs/archive/numerical-scheme-spec.md` §2, `docs/archive/FAILURES.md`, `docs/archive/LEGACY-CMath.md` |
| CMath/HighOrder legacy | early; archived/replaced; files absent | Hermite/high-order reconstruction, `highOrderFlux` single-sided; arbitrary P_k attempt | Same-moment conservation assumption hollow; main theorem binders tautological; "reproduction" trivial; flux sum counterexample −1; residual slope 2.000000 only for one instance | `docs/archive/FAILURES.md`, `docs/archive/LEGACY-CMath.md`, `docs/archive/ROADMAP.md`; source files not in tree |
| CMath/CIMFVM legacy five-file Lean | early; archived/replaced; files absent | P2 cell averages + internal moments + LS recovery + single-sided compact flux | Later record: compactness/reproduction identities, conditional stability⇒L² transfer; archive index verdict = hollow conservation / 42 sorry placeholders | `docs/archive/FAILURES.md`, `docs/archive/README.md`, `docs/archive/LEGACY-CMath.md` |
| SM-VFVM | external reference (Cheng–Wu–Zhang), reimplemented in repo | Vertex unknowns; ring-triangle edge differences; energy→flux=∂E/∂δ→SPD Hessian; second-order, parameter-free | Cross-validation Ex1–Ex4; face-flux audit: per-cell flux not shared single-valued (ratio ~1.8–2.0, cell balance nonzero); only vertex balance/telescoping. Reference asset, not repo invention | `py/smvfvm/`, `research/energy/smvfvm-recipe/{recipe,cheatsheet,face-flux-audit}.md`, `docs/archive/paper/tables/table_smvfvm.tex` |
| HOFVM-2 directions A/B/C | 2026-12-13 design study; archived; never implemented | A symmetric cell-average energy; B mixed flux-moment/RT-BDM; C certified adaptive recovery | Template already published (Blanc 2024); recommendation C; OP-1 gating; no numerical data | `docs/archive/hofvm2-design-study.md`, `docs/archive/hofvm2-research/` |

---

## 9. Honest claim labels for the coordinator's paper

- **Route A / archived HOFVM paper scheme**: label as *historical, archived 2026-12-14*, "internal-moment finite-volume method with local LS moment recovery and single-valued penalty-SIPG flux; conditional error analysis, not a completed theorem". Cite the P2/P3/P4 numbers as measured on the stated four mesh families and constant Λ (with η0=10 main tables; later η0=1 diagnostics), not as a general high-order theorem.
- **Conservation claim**: "machine-precision face antisymmetry / telescoping conservation for the discrete system", not "proved mesh-level local conservation for all geometries" (Lean `nstar` caveat).
- **P2-SIPG-DG baseline**: label as *standard external SIPG-DG baseline reimplemented for comparison*; it is not novel and its 6 DOF/cell vs route A's 1 unknown/cell explains the different orders.
- **CIM-FVM**: label as *earlier superseded design with single-sided compact flux*; do not cite its O(h²) Python runs as evidence for route A (different flux).
- **CMath/HighOrder and CMath/CIMFVM**: label as *legacy, replaced, not reproducible from current tree, official archive verdict hollow/42 sorry*; mention them only as historical failed attempts, not as methods.
- **SM-VFVM**: label as *external reference (Cheng–Wu–Zhang), second-order, parameter-free SPD*, reimplemented in `py/smvfvm/`; do not claim its implementation satisfies a single-valued shared-face flux (audit says no).
- **HOFVM-2 A/B/C**: label as *design study only, never implemented*; mention the Blanc 2024 template-priority finding and the later refutation of OP-1 if relevant.
- **Current energy-format assets**: label HOFVM Lean assets as *reused formal infrastructure*, not as a validated current method; current candidates are the energy-format pool and are excluded here.

---

## 10. Missing data / not found

- Exact current source files for legacy `CMath/HighOrder/` and `CMath/CIMFVM/`: **not found** (only file names recorded in `docs/archive/FAILURES.md`); the claimed "42 sorry" cannot be independently recounted from the current tree.
- Archived Python tools `tools/cim_fvm_convergence.py` and `tools/residual_h2_slope.py`: referenced in old ledgers, **not found** in tree.
- P2-SIPG numerical experiment on quadrilateral meshes: **not found**; implementation is triangle-based only (criss-cross triangulation).
- Archived numerical evidence for route A with Neumann or mixed boundary data, variable coefficients, or nested-perturbation reruns: **not found**.
- Some diagnostic raw outputs are preserved only as archived CSV/probe stdout (`experiments/results-highorder/probes/*.out`); full P3/P4 source tables beyond paper tables are not found.
- No fresh independent axiom audit of all current `HOFVM/*.lean` files was done here; "0 sorry / standard three axioms" is from archived docs (`docs/archive/README.md`, `docs/theorem-tree.md`, `docs/agent-handoff.md`), not re-run for this extraction.
