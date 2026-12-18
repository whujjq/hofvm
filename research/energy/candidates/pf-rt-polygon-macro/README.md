# pf-rt-polygon-macro-v1 — cell-centered macro RT/FVE on simple polygon meshes

> Candidate summary (2026-12-18). Spec: `spec.md`, spec id `pf-rt-polygon-macro-v1`,
> spec SHA-256 `0c150109f5f6e422a30d8f37ce76cce202c64cbd4e4cc04d8805c340a66ae12c`.
> Contract: `hofvm-problem-contract-v2` (`manifest SHA-256 60dc3d59…fe56`).
> Evidence levels: **E0+E1 numerical** and a **bounded Lean algebraic bridge**.
> Honest status: **`usable-in-scope / target limited`** — not acceptance-ready under the
> currently locked §7.3/§7.6 targets; two pre-registered red rows are recorded below.

## 1. What is the format?

Cell-centered macro RT/FVE on **general straight-sided simple polygon meshes**:

- Original cells may have arbitrary finite edge count, be nonconvex, retain consecutive
  collinear vertices, and represent hanging nodes explicitly. No fixed triangle/quad or
  edge-count restriction is imposed on the original mesh; `h ≤ h0` and admissibility are
  the only scale/geometry conventions declared in the spec.
- A fixed deterministic ear-clipping triangulation on the *existing* vertices represents
  the flux inside each original polygon. No Steiner point, geometric relaxation, diagonal
  optimization, stabilization, penalty, weight, or threshold is used.
- On each auxiliary triangle: exact reference `RT_r` basis (`r=1,2`), affine contravariant
  Piola map, canonical physical inverse-diffusion mass.
- On each **original polygon** `K`: one total-degree `P_r` pressure block with centered /
  scaled monomial basis `((x-c_K)/h_K)^a((y-c_K)/h_K)^b`, where `c_K` is the vertex mean and
  `h_K` the maximum vertex pairwise distance.
- Macro pressure transfer `T` gives `B_macro = B_fine * T`, `f_macro = T^T f_fine`, and
  energy `1/2 c^T W c` with `W` the sum of physical auxiliary RT mass matrices.
- Declared conservation center: the **original polygon**, with balance
  `∑_{σ⊂∂K} s_{Kσ} F_σ − ∫_K f = 0`; auxiliary internal faces cancel in pairs.
- Scheme parameter registry: **empty**. `quadrature_extra` is not accepted by the scheme
  constructor; the `+4` auxiliary rule is reachable only through the explicitly labeled
  `quadrature_sensitivity_adapter(degree)` diagnostic helper.

## 2. Numerical evidence (E0+E1, finite families)

Artifacts: `probe/energy/pf-rt-polygon-macro/{spec.md,probe.py,results.json,report.md,verdict-num.json,probe.log}`.
Run: `python3 probe/energy/pf-rt-polygon-macro/probe.py` (≈101 s). Final run:
`partial=false`, `errors=0`, 12/12 sections.

**Passed (finite scope):**

| Check | Result |
|---|---|
| Topology/ear clipping | 28/28 auxiliary audits; positive areas/Jacobians; area sum 1; original face map; Voronoi levels 0–3 |
| `T`, `B_macro`, `f_macro`, constant row | Independently verified to `1e-14`–`1e-16`; constant macro row boundary-only; auxiliary internal diagonals cancel |
| r=2 exactness (`poly2_iso/aniso`, 3 families × 4 boundaries) | 24/24 pass: flux `4.2e-13`–`6.5e-12`, pressure `2.2e-15`–`1.3e-13` |
| Conservation / arbitrary state | 16/16 poly2 rows pass; cell balance `≤3.3e-12`; auxiliary cancellation `≤8.9e-16`; boundary-flux sign mutation `3.3e-12 → 0.955` RED |
| SPD/kernel (small patches) | `W_ff` positive; Dirichlet/mixed Schur positive; pure Neumann exactly one numerical zero mode with constant null vector and gauge `≤1.9e-16`; pressure Gram blocks SPD; `T` full rank |
| Internal activity | Highest-mode r=2 pressure perturbation changes flux `1.09e-12 → 1.15e-2` and destroys exactness |
| Pressure order (`hanging`, `voronoi_mixed`, non-graded) | Fits r=1: `1.984`/`1.958`; r=2: `3.013`/`3.024` (target `r+1` passes) |
| Pressure **H1** error (`hanging`, `voronoi_mixed`, non-graded) | Broken H1 norm `sqrt(‖p_h−p‖² + ‖∇(p_h−p)‖²)`; fits r=1: `1.006`/`0.995`; r=2: `2.001`/`1.990` (order `r`, new diagnostic; see report §7) |
| Old-adapter controls | `PFRTTriAdapter`, `PFRTQuadAdapter`, `centroid_dual_quad_mesh` reject nonconforming polygon input with explicit `ValueError` |

**Pre-registered RED rows (not retuned):**

1. **§7.3 r=1 flux exactness is unattainable with macro `P_1(K)` pressure.** For r=1 and
   quadratic exact pressure, the exact flux is macro-feasible (`B_macro^T c_exact − f_macro ≈ 1e-13`)
   but not stationary because the exact pressure is not in `P_1(K)`. All 24 r=1 rows are red
   (`flux L2 0.284–1.518` vs `2e-8`); r=1 pressure projection error `~1e-2` is the allowed
   projection error. A diagnostic `poly1` check (linear exact solution, `u ∈ P_1(K)`) passes
   48/48 with pressure `≤5.5e-14` and flux `≤2.7e-12`, separating implementation correctness
   from the locked target.
2. **§7.6 flux order `r+1` fails; observed flux order is `r`.** All 9 non-graded pressure
   series pass, all 9 flux series are red by about one order: r=1 flux fits `0.990`
   (hanging) / `0.983` (voronoi); r=2 `2.004` / `1.991`. The conforming fine RT_r
   diagnostic on the same auxiliary mesh gives `r+1` for both pressure and flux, supporting
   the attribution to the macro `P_r(K)` pressure restriction. This is recorded as a
   red target miss, not as an E1 pass.

The numerical report is now organized **by mesh family** (`hanging`, `voronoi_mixed`,
`graded_hanging`, `nonconvex_l_hanging`) with tables of `h — L2 error — H1 error — rate`;
see `probe/energy/pf-rt-polygon-macro/report.md` §7. New pressure H1 diagnostics give order
`r` (r=1 ≈1.00, r=2 ≈2.00), while pressure L2 is `r+1`; H1 is not a pre-registered E1 target.

Other honest observations: `graded_hanging` (stress family) is kept with lost/degraded rates;
the Voronoi level-3 identity canonicalization (fixed 12-decimal key) merges `1156→1154`
vertices at `~1e-16` and is a mesh-generator fixed rule, not a scheme parameter; the source
quadrature convention is documented separately (`assembled load` vs testkit `min_degree=8`;
nonpolynomial gaps are recorded, polynomial sources agree).

## 3. Lean bridge (bounded algebraic result, not a convergence theorem)

Module: `HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean` (566 lines, 20 theorems/lemmas,
4 definitions). Evidence: `research/lean/pf-rt-polygon-macro-lean-2026-12-18.md`.

Proved under explicit hypotheses (`W` SPD, `B_fine` injective, `T` injective, owner
surjectivity, `det J_τ ≠ 0`, `h_K ≠ 0` for the concrete r=1,2 blocks):

- congruence `Tᵀ A T` preserves SPD and has trivial kernel;
- `B_macro = B_fine * T` ⇒ `schur W B_macro = Tᵀ * schur W B_fine * T`, hence the assembled
  macro pressure Schur complement is SPD with trivial kernel;
- the adapter's flattened block transfer `macroPressureTransfer` is injective from local
  block injectivity and owner surjectivity;
- concrete `transferBlockRT1/RT2` blocks match the adapter's `T` exactly (max error `0.0` on
  the audited meshes) and are injective under `h_K ≠ 0 ∧ det J ≠ 0`; the r=1/r=2 global
  transfer is injective.

Build/check: `lake build HOFVM.PFRTPolygonMacro.MacroPressureSchur` PASS;
`python3 scripts/lean_verify.py check HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean`
PASS (20 theorems, 0 placeholders, axioms only `[propext, Classical.choice, Quot.sound]`);
statement-falsifying mutation KILLED. Full `python3 scripts/lean_verify.py gate`:
**PASS** (169 files audited, 1790 axiom checks / 0 failures, 1792 theorems, 0 placeholders;
189 s; evidence `probe/energy/pf-rt-polygon-macro/lean-gate.txt`). This full-gate run
included the pre-existing untracked `HOFVM/PFRTTri/ReferenceGlobalMeanZeroGauge.lean`
(built explicitly; not part of this commit); the committed tree excludes that file.

**Not proved / not claimed:** ear-clipping geometry and `W_ff`/`B_f` from the actual mesh and
RT mass; boundary/gauge connection; mesh-uniform coercivity/SPD; approximation, consistency,
error equation, H¹/L² convergence; arbitrary-polygon universality; full KKT SPD (only the
pressure Schur complement is addressed); novelty.

## 4. Files and reproduction

| Path | Purpose |
|---|---|
| `research/energy/candidates/pf-rt-polygon-macro/spec.md` | locked candidate spec (mirror identical to probe spec) |
| `py/fvm_research/adapters/pf_rt_polygon_macro.py` | parameter-free macro adapter + diagnostics |
| `py/fvm_research/polygon_meshes.py` | hanging/graded/voronoi/nonconvex polygon mesh generators |
| `py/tests/test_pf_rt_polygon_macro.py` | 16 tests (`expected failures=1` for the locked r=1 red assertion) |
| `probe/energy/pf-rt-polygon-macro/` | probe, results, report, verdict, log |
| `HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean` | Lean algebraic bridge |
| `research/lean/pf-rt-polygon-macro-lean-2026-12-18.md` | Lean build/axiom/mutation evidence and gaps |
| `research/lean/pf-rt-polygon-macro-audit-2026-12-18.md` | independent read-only audit (B1/B2, pass/refute list) |

```sh
PYTHONPATH=py python3 -m unittest py.tests.test_pf_rt_polygon_macro -v   # 16 tests, OK (expected failures=1)
python3 probe/energy/pf-rt-polygon-macro/probe.py                        # ≈101 s, partial=false, errors=0
lake build HOFVM.PFRTPolygonMacro.MacroPressureSchur
python3 scripts/lean_verify.py check HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean
```

## 5. Acceptance boundary

This candidate is **not acceptance-ready** under the currently locked pre-registered targets:
B1 (r=1 flux exactness) is mathematically impossible with macro `P_1(K)` pressure, and B2
(flux order `r+1`) is false for both `r`; both are recorded honestly. A future revision must
either explicitly re-specify the flux targets (e.g. flux order `r`, r=1 exactness only for
`u ∈ P_r(K)`) or redesign the pressure/flux space; that decision is not made by silently
retuning this report. The numerical evidence is finite-family E0/E1 only, and the Lean module
is an algebraic reduced-SPD bridge, not a convergence root theorem.
