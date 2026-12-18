# Feasibility assessment: high-order conservative SPD FVM/FVE

**Purpose.** Rank research routes by feasibility against the user's full technical target, not by novelty. This is a provisional planning estimate based on repository state through 2026-12-15 and the downloaded papers in `literature/`. It is not a theorem or measured probability. Update it only when a new source, exact patch, verified implementation, or proof changes a score; record the old and new score with evidence.

> **Criteria update (2026-12-16).** The user clarified that cell moments are one
> option, not a mandatory D0 requirement; zero tuning parameters (P4) is a hard
> rule; linearity preservation (LP) is a sufficient consistency diagnostic/tool,
> not a hypothesis of the convergence-order theorem; local conservation must
> declare either cell-centered or dual-cell/vertex-centered control-volume
> balance; SPD/kernel and solvability/ease of solve are core goals. Rows and
> route scores below were written under the earlier D0 wording and are kept as
> historical planning evidence; a new candidate-level decision record follows.

## Scoring rubric

Score each dimension 0–3 using the definitions in the root README §3.1. Weighted total is out of 54. Scores describe current evidence and feasibility of reaching the project goal, not just the standard method family. A 0 on a hard requirement D0, P1, P2, or B blocks that route as a primary solution until the obstacle is resolved. Novelty is assessed separately.

Dimensions, in order: `D0` real cell DOFs ×3; `P1` local conservation ×3; `P2` SPD/kernel/uniform stability ×3; `P3` target order ×2; `B` boundaries/load ×2; `P4` parameter-free canonicalization ×2; `L` Lean-to-physical-operator bridge ×2; `A` available assets/theory ×1.

| Rank | Route | D0 | P1 | P2 | P3 | B | P4 | L | A | Total | Confidence | Current reason and first decisive gate |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| 1 | Hybrid cell moments + shared face moments, HHO/FVE energy | 3 | 1 | 3 | 3 | 2 | 1 | 2 | 3 | **40/54** | Medium-high for a valid high-order method; medium for full project target | Mature local cell/face polynomial energy framework and static condensation. **Standard primal HHO fails strict off-solution P1** (exact two-cell counterexample: one-sided traces `(6,0)` vs `(0,0)`, `probe/energy/hybrid-p1/`); its flux/continuity identities are solution-level only and face flux ≠ `dE/dy` for face traces. Gate: design a single-valued conservative flux from the same energy for arbitrary DOFs, canonical parameter-free stabilization, and mixed-boundary closure. Standard HHO is a baseline, not a novelty claim; an incidence-coupled face-difference energy restores the identity structurally on the patch but has open canonical W/load/boundary obligations. |
| 2 | Div-matched mixed RT/FVE, extended to general boundaries and energy contract | 2 | 3 | 2 | 3 | 1 | 3 | 1 | 3 | **40/54** | High for limited-scope valid FVE; medium-low for full target | Existing `divmatch-rt` has bounded structured tri/quad r=1/2 numerical evidence (weak all-Dirichlet + homogeneous pure Neumann; **not periodic**), locked spec `c6de7013…`, and abstract algebra assets. Gate: physical RT basis/Piola/assembly bridge plus nonzero Neumann/mixed boundary closure; then resolve the face-flux/energy-gradient mismatch. |
| 3 | Arbitrary-order mixed MFD / mimetic Gram | 2 | 3 | 3 | 3 | 2 | 1 | 0 | 3 | **39/54** | High as a method baseline; low-medium for this project's special certification contract | Arbitrary-order mixed MFD theory exists on polygonal/polyhedral meshes. Gate: extract exact DOFs, local product, stabilization parameter rule, and numerical flux from the paper; build an equivalent local patch and check whether cell scalar moments are genuine unknowns in the desired sense. |
| 4 | Incidence-coupled cell-moment Gram energy `z=(D ū,m)` | 3 | 2 | 0 | 1 | 0 | 2 | 1 | 1 | **24/54** | Blocked at E0 for the locked definition; only a definition repair can reopen | Direct match to the proposed cell-moment concept, but `probe/energy/r3g-salvage/report.md` (exact Q) shows the dual-load salvage still fails: 1D n=1 has consistent rows with forced `W[m2,m2]=0` (never PD; `A_h` nullity 1 even for the PSD witness); 2D one-square unit patch is inconsistent (`rank 39/40`, exact Farkas `y^T A=0`, `y^T b=1/6`). Raw-load obstruction reproduced exactly. Gate: definition repair only — exclude the constant from moment coordinates and make 2D boundary pairing compatible with the exact face functional — then retest smallest 1D/2D patches; do not tune W or run a solver before that. |
| 5 | SM-VFVM vertex-energy extension | 0 | 1 | 2 | 1 | 1 | 3 | 2 | 2 | **25/54** | Medium as an energy template; low fit to requested cell-moment direction | Proven second-order energy→Hessian template, but vertex-only enrichment fails D0 (no independent cell moments) and the as-implemented per-cell flux fails the P1 single-shared-face-flux gate (audit `smvfvm-recipe/face-flux-audit.md`: cell flux mismatch ~ flux scale, also at solution; only vertex-balance/telescoping holds). Gate: add cell moments as independent solution DOFs **and** change the conservation structure to a single-valued shared face flux; otherwise keep as reference only. |
| — | Mean-only wide stencil / OP-1 branch | 0 | 2 | 1 | 2 | 1 | 2 | 1 | 2 | **23/54** | Medium for narrow structured instances; not eligible as the target route | OP-1 witnesses show that some average-only P2 constructions are possible, but D0 fails the requested real-added-DOF condition. Use only as a control to measure what cell moments add. |

The totals do not automatically establish rank: a route scoring highly on common theory may have a decisive target-specific blocker. In particular, the HHO route leads as the most feasible **construction baseline**, while incidence Gram remains the most direct test of the user's original cell-moment energy hypothesis.

## Evidence ledger behind the provisional scores

- **Hybrid/HHO:** papers `di-pietro-ern-2015-hho-variable-diffusion.pdf`, `di-pietro-ern-2017-introduction-to-hho.pdf` (actual authors Di Pietro–Tittarelli), and `cockburn-di-pietro-ern-2016-hho-hdg-bridge.pdf`; extraction `research/energy/literature/notes/hho-fve.md`; exact strict-P1 screen `probe/energy/hybrid-p1/report.md`. Independent cell+face `P^k` DOFs, reconstruction, symmetric energy, fixed `kappa/h` scaling but non-unique stabilization form; one-sided flux/conservation only at the discrete solution; homogeneous Dirichlet only; no `dE/dy` for oriented face-difference variables. **E0 counterexample**: on a two-quad `k=1` patch the HHO one-sided traces do not cancel off-solution (`e[0]` witness: `S_K1=(6,0)`, `S_K2=(0,0)`), and at the exact solution the face-trace gradient is zero while the one-sided flux is nonzero. The candidate must supply canonical stabilization choice, Neumann/mixed closure, and the face-flux identity itself (an incidence-coupled face-difference energy restores it structurally on the patch, with W/load/boundary open).
- **RT/FVE:** `research/energy/divmatch-rt-closeout.md`, `research/energy/reliable-construction.md`, `research/energy/candidates/divmatch-rt/spec.md` (synced, SHA-256 `c6de7013…`), and audit `research/energy/literature/notes/rt-divmatch.md`. Numerical scope is bounded structured triangles/parallelograms with constant coefficients and r=1/2, weak all-Dirichlet (nonhomogeneous patch/reproduction, homogeneous convergence) plus homogeneous pure Neumann; **not periodic**. Current physical-space Lean bridge (interface cardinality mismatch) and target energy-gradient identity remain open.
- **MFD:** `gyrya-lipnikov-manzini-2016-arbitrary-order-mixed-mfd.pdf`, `lipnikov-manzini-2016-mixed-formulations-polyhedral-meshes.pdf`, `research/energy/mfd-survey/report.md`, and extraction `research/energy/literature/notes/mfd.md`. Genuine cell moments D0 pass; local product has a free `mu_E` family and (S1) stability is assumed rather than proved for a canonical rule; nonhomogeneous Dirichlet only; no static condensation; no `dE/dy`.
- **Incidence Gram:** `possible-energy-definitions.md`, `candidates/r3g-1/spec.md`, `candidates/r3g-2/spec.md`, round-3 entry in `docs/numerical-experiments.md`, and exact feasibility screen `probe/energy/r3g-salvage/report.md` (E0). `r3g-1/r3g-2` expose load-duality and forced-row conflicts; the dual-load salvage confirms row consistency in 1D but forces `W[m2,m2]=0` (so W is never positive definite and the Dirichlet operator keeps a spurious pure-m2 null mode), and the smallest 2D patch is inconsistent with an exact Farkas certificate. No SDP/min-distance completion or larger-patch test is justified until the moment coordinates (exclude constant) and 2D boundary pairing are repaired.
- **SM-VFVM vertex:** `research/energy/smvfvm-recipe/` (including new `face-flux-audit.md`), and `research/energy/smvfvm-q3-patch-design.md`; the latter is design-only and too restrictive to define the current target. Audit corrects P1 3→1: per-cell fluxes are not single-valued across interior faces, so only vertex-balance/global conservation holds.
- **Mean-only stencil:** `research/energy/op1-hunt/`; useful counterexample and control route, but excluded from target completion because D0 is a user requirement.

## Allocation decision

1. Spend the first construction effort on a hybrid cell-moment FVE/HHO baseline because it has the shortest path to a real high-order conservative SPD method and supplies a meaningful comparator.
2. In parallel, spend a bounded feasibility pass on incidence Gram. Stop at the smallest patch if load pairing or boundary rows are incompatible; do not tune an arbitrary matrix to force a pass.
3. Assign one literature/implementation track to RT/FVE and MFD. Reuse them as candidate sources only after reconstructing their actual operators and mapping assumptions.
4. Do not spend a full construction cycle on vertex-only or mean-only routes unless they are changed to include the required independent cell moments.
5. Recompute scores after each route reaches E0 exact patch evidence. Re-rank again after E1 numerical families and E2 proofs; label each change with the evidence artifact.

## Decision record template

```text
DATE / REVIEWER:
ROUTE + SPEC HASH:
OLD SCORE → NEW SCORE:
CHANGED DIMENSIONS:
NEW EVIDENCE (paths, exact theorem/check names):
HARD GATES PASSED / FAILED:
UPDATED RANK AND WHY:
NEXT SINGLE GATE:
```

## Decision records

```text
DATE / REVIEWER: 2026-12-16 / coordinator (new format wave)
ROUTE + SPEC HASH: mixed RT/FVE candidate pf-rt-tri, spec sha256 056d7308b43732d6d3a9e1fc0e3acb49ded7710a6f52f64dfecdba99574a544b
OLD SCORE -> NEW SCORE: route-2 candidate-level weighted score 43/54 (D0 3, P1 3, P2 2, P3 2, B 2, P4 3, L 1, A 3)
CHANGED DIMENSIONS: D0/P1/P3/B/P4 evidence now includes full four-boundary nonhomogeneous data, affine-triangle 3 families x 5 levels, C1/C2/C3, r=1/2; P2 SPD/kernel verified on small patches but uniform condition bound open; L still open
NEW EVIDENCE (paths, exact checks): probe/energy/pf-rt-tri/{spec.md,probe.py,results.json,report.md,verdict-num.json}; py/fvm_research/adapters/pf_rt_tri.py; py/tests/test_pf_rt_tri.py (36 py tests green); exact flux reproduction all 4 boundaries (~1e-14); r=2 L2 pressure/flux observed third order (five levels; last-three fits 2.997-3.019); r=1 second order; reduced operator SPD/Dirichlet and one zero mode Neumann; gauge ~2e-16
HARD GATES PASSED / FAILED: D0/P1/P4 pass in declared scope; P2 SPD/kernel yes on patches, uniform stability unproved; P3 observed E1 only (no E2/E3 theorem); B tested all contract partitions in affine-triangle scope, general polygon/lean physical bridge open; L open
UPDATED RANK AND WHY: pf-rt-tri becomes the strongest measured candidate under route 2; the route table above is not silently re-ranked until the theorem/Lean bridge exists. Next gate = physical RT_r/Piola/formulation Lean bridge and an error theorem on the declared scope; then general non-affine polygons.
NEXT SINGLE GATE: state and prove the mixed RT_r convergence theorem (stability+approximation+consistency) without LP as an assumption, with physical mesh/DOF assembly in the clean parameter-free Lean tree.
```

```text
DATE / REVIEWER: 2026-12-16 / independent subagent polygon-general-audit
ROUTE + SPEC HASH: general-polygon extension of pf-rt-tri (no new locked candidate spec)
OLD SCORE -> NEW SCORE: no numerical rescore; scope gate records general-polygon extension as BLOCKED at E0
CHANGED DIMENSIONS: polygon-scope D0/P4; route 2 remains affine-triangle evidence only
NEW EVIDENCE (paths, exact facts): research/lean/polygon-feasibility-audit-2026-12-16.md;
  probe/energy/pf-rt-polygon/{probe.py,report.md,results.json};
  adapter raises "pf-rt-tri requires triangular cells" on affine/non-affine quads and pentagon patch;
  V_r=(P_r)^2+xH_r requires n_e<=r+3 for face moments: pentagon r=1 rank 8<10; hexagon
  r=1/r=2 rank 8<12, 15<18; all tested div maps full rank; MFD r=1 pentagon/hexagon
  local algebra closed (dimX 17/20, DIV rank 3, N^T R SPD), but free μ_E: tr(M0) and
  2tr(M0) both SPD/consistent and different => P4 conflict; triangulation fallback changes
  cell P_r DOFs and is not a polygon-cell format.
HARD GATES PASSED / FAILED: polygon D0/P4 blocked; MFD route passes local algebra but P4 open;
  no polygon E1 convergence exists; existing finite-edge V_r route only covers n_e<=r+3.
UPDATED RANK AND WHY: no rank change; general polygon should not be claimed by pf-rt-tri.
  Next route-3 candidate: lock a canonical μ rule (or another canonical lifting), prove
  uniform spectrum/stability and boundary/gauge closure, then 2-cell exact polygon patch.
NEXT SINGLE GATE: 2-cell rational polygon MFD r=1 assembly with locked μ=tr(M0);
  compare μ vs 2μ exact solutions; check Dirichlet/Neumann/mixed/pure-Neumann gauge.
```

```text
DATE / REVIEWER: 2026-12-16 / subagent polygon-quad-test + coordinator
ROUTE + SPEC HASH: tensor-product RT/FVE candidate pf-rt-quad, spec sha256
  b48b1d086a9c92217c9fa93f5e78803b173dd1e4d516ee714e49d118487da70a
OLD SCORE -> NEW SCORE: candidate-level weighted 43/54 (D0 3, P1 3, P2 2, P3 2, B 2, P4 3, L 1, A 3);
  route table not re-ranked until theorem/Lean evidence
CHANGED DIMENSIONS: genuine non-affine quadrilateral E0/E1 evidence added (kershaw/sine true quads,
  no diagonal triangulation), all four boundary partitions + pure-Neumann gauge, C1/C2/C3, r=1/2
NEW EVIDENCE (paths, exact checks): probe/energy/pf-rt-quad/{spec.md,probe.py,report.md,results.json,verdict-num.json};
  py/fvm_research/adapters/pf_rt_quad.py; py/tests/test_pf_rt_quad.py (39 py tests green);
  exact flux reproduction all boundaries (~1e-11), r=2 pressure (~5e-13), W SPD min eig >=1.36e-2,
  reduced SPD / Neumann one zero mode + gauge; five-level E1 fits r=1 2.001-2.012, r=2 3.000-3.016
HARD GATES PASSED / FAILED: D0/P1/P4 pass in straight convex quad scope; P2 SPD/kernel on patch,
  uniform stability unproved; P3 E1 only; B all four partitions in scope; L open
UPDATED RANK AND WHY: fills the true quadrilateral gap; general polygons remain blocked by the E0
  capacity/MFD-μ audit; route 2 has strong E1 quad+tri evidence but still no theorem/Lean bridge.
NEXT SINGLE GATE: prove actual tensor-product RT/Piola/P_r stability+approximation+consistency
  and convergence theorem in the clean parameter-free Lean tree; then compare with locked-μ MFD
  for general polygons.
```

```text
DATE / REVIEWER: 2026-12-16 / six-subagent compatible-local-flux research task
ROUTE + SPEC HASH: no new locked candidate; systematic local-space study (01–06 + FINAL_RECOMMENDATION)
OLD SCORE -> NEW SCORE: research decision, no route table rescore
CHANGED DIMENSIONS: polygon local flux-space feasibility evidence; P4/open-energy gate
NEW EVIDENCE: research/energy/compatible-flux-spaces/{01..06,FINAL_RECOMMENDATION}.md and
  01–05 artifacts; exact rank: classical RT fails n_e>r+3; strict H(div) enrichment saturates
  in tested pentagon/hexagon; moment-only enrichment works but degree grows and loses H(div);
  MFD local algebra closes but μ_E free; HHO not genuine FVM/strict P1; abstract minimal
  X_min (dim n_e(r+1)+n_r-1) exists but energy non-unique.
UPDATED RANK AND WHY: no existing route is ready for general polygons; recommended next
  candidate is a locked-rule MFD-inspired r=1 method (or equivalent canonical custom energy),
  starting with exact 2-cell patch and uniform (S1) proof. Do not call general polygon target met.
NEXT SINGLE GATE: lock the μ/energy rule in a new spec, then exact 2-cell convex polygon
  E0 proof (rank, SPD, boundary/gauge) + uniform S1 before global implementation.
```

```text
DATE / REVIEWER: 2026-12-15 / coordinator (literature + asset audits)
ROUTE + SPEC HASH: divmatch-rt, spec c6de7013997452b9646765cad754725a707ca225f3ab9946e976df018150754b
OLD SCORE -> NEW SCORE: 40/54 -> 40/54 (no score change; scope/evidence wording corrected)
CHANGED DIMENSIONS: none; B=1 already encoded incomplete boundaries
NEW EVIDENCE (paths, exact theorem/check names): research/energy/literature/notes/rt-divmatch.md;
  probe/energy/divmatch-rt/probe.py build_rhs/finalize_mesh; locked spec; candidate spec synced
HARD GATES PASSED / FAILED: D0/P1/P4 in tested scope; P2/P3 partial; B/L open; face-flux=dE/dy absent
UPDATED RANK AND WHY: rank 2 unchanged; boundary scope is bounded all-Dirichlet + homogeneous Neumann,
  not periodic; next decisive gate = physical RT1 reference-element Lean bridge (interface must be replaced)
NEXT SINGLE GATE: concrete physical RT1 reference-element bridge on triangle (8 flux DOFs, 3 P1 rows)
```

```text
DATE / REVIEWER: 2026-12-15 / coordinator (SM-VFVM face-flux audit)
ROUTE + SPEC HASH: SM-VFVM vertex-energy extension (reference recipe, no candidate spec hash)
OLD SCORE -> NEW SCORE: P1 3 -> 1; total 31/54 -> 25/54
CHANGED DIMENSIONS: P1 (local conservation) only
NEW EVIDENCE (paths, exact theorem/check names): research/energy/smvfvm-recipe/face-flux-audit.md and
  audit_face_flux.py: max|s1 F1 + s2 F2| is ~1.8-2.0x flux scale on triangular/sine/kershaw grids,
  for random DOFs and at the discrete solution; cell balance residual nonzero
HARD GATES PASSED / FAILED: D0=0 already blocks as target; P1 fails as implemented (vertex-balance only)
UPDATED RANK AND WHY: rank 5 unchanged; total lower; remains an energy→Hessian template only
NEXT SINGLE GATE: if reused, add cell-moment DOFs and a genuine single-valued shared face flux
```

```text
DATE / REVIEWER: 2026-12-15 / coordinator (hybrid-p1 exact screen)
ROUTE + SPEC HASH: route 1 standard HHO baseline (probe/energy/hybrid-p1, E0 exact patch)
OLD SCORE -> NEW SCORE: P1 3 -> 1; total 46/54 -> 40/54
CHANGED DIMENSIONS: P1 (strict off-solution single-flux identity)
NEW EVIDENCE (paths, exact check names): probe/energy/hybrid-p1/{report.md,hho_patch.py,results.json};
  off_solution_flux_cancellation_identity FAIL, witness e[0] -> S_K1=(6,0), S_K2=(0,0);
  hho_face_flux_equals_dE_dy_face_trace FAIL at exact solution; incidence modification checks pass
HARD GATES PASSED / FAILED: D0 genuine cell+face DOFs; P2 symmetry/SPD form; P1 strict fails for standard HHO
UPDATED RANK AND WHY: rank 1 remains (energy/structure assets strongest), but P1 design is now the decisive
  gate; incidence-coupled face-difference modification is the route-4 connection with W/load/boundary open
NEXT SINGLE GATE: lock P0 candidate spec with a canonical W rule + self-adjoint load pairing and solve
  exact consistency/load feasibility on the smallest patch (feasible witness or Farkas certificate)
```

```text
DATE / REVIEWER: 2026-12-15 / coordinator (r3g-salvage exact feasibility screen)
ROUTE + SPEC HASH: incidence-coupled cell-moment Gram (r3g-1p dual-load / r3g-3 row repair), no new locked spec
OLD SCORE -> NEW SCORE: P2 1->0, P3 2->1, B 1->0; total 31/54 -> 24/54
CHANGED DIMENSIONS: P2, P3, B
NEW EVIDENCE (paths, exact check names): probe/energy/r3g-salvage/{report.md,feas.py,results.json};
  1D n=1 dual load consistent but W[m2,m2]=0 forced by Ra(0,0) and Rb2 -> never PD, A_h nullity 1;
  2D one-square P2 dual load inconsistent rank 39/40, exact Farkas y^TA=0, y^Tb=1/6;
  red lights: raw load flips 1D inconsistent; delete Rb2(K0,m11,xy) makes 2D consistent
HARD GATES PASSED / FAILED: P1 structural identity passes; P2 fails (no PD/PSD-on-nonconstant W in 1D,
  no symmetric W at all in 2D); B fails under locked face-average Dirichlet data
UPDATED RANK AND WHY: rank 4 drops to 24/54, blocked; route rank stays 4 but only a definition repair
  (exclude constant from moments; face-moment/exact boundary pairing) can reopen it
NEXT SINGLE GATE: repair moment coordinates + 2D boundary pairing, retest smallest 1D/2D patches exactly
```

```text
DATE / REVIEWER: 2026-12-18 / coordinator (main-agent mathematical review; not independent review)
ROUTE + SPEC HASH: route-2 vertex-owned companion pf-rt-vertex-dual, spec sha256
  15873fa8728e556fe9d510f6aded379b9f8aa58bc461fb59197a93080a227a71
OLD SCORE -> NEW SCORE: candidate-level weighted 45/54 (D0 3, P1 3, P2 2, P3 2, B 2, P4 3, L 2, A 3);
  route table not re-ranked; L=2 reflects only a concrete one-primal-cell E2 bridge, not physical global operator closure
CHANGED DIMENSIONS: added genuine vertex/dual-cell conservation ownership on kershaw/sine logical quads;
  same zero-parameter RT/Piola local operator as pf-rt-quad; five-level E1 and minimal concrete Lean E2
NEW EVIDENCE: probe/energy/pf-rt-vertex-dual/{results.json,report.md,verdict-num.json,verdict-lean.json};
  HOFVM/PFRTVertexDual/CentroidDualPatch.lean; py/tests/test_pf_rt_vertex_dual.py;
  32 exact cases, 14 five-level convergence cases, 45 tests green; r=1/r=2 tail fits about 2/3;
  five concrete Lean theorems, standard axioms only, area mutation KILLED
HARD GATES PASSED / FAILED: D0/P1/P4 pass in declared scope; P2 finite-patch SPD/kernel only, no uniform bound;
  P3 E1 only; B all four partitions in scope; L partial minimal patch, general physical assembly/root theorem open
UPDATED RANK AND WHY: adds the requested vertex-centered companion without changing the route-2 family ranking;
  numerical schemeStatus=usable-in-scope and targetStatus=limited; novelty not claimed
NEXT SINGLE GATE: formalize the actual distorted centroid-dual physical RT/Piola assembly and prove mesh-uniform
  reduced stability/kernel, then approximation+consistency and the r=1/r=2 error root theorem without LP.
```

```text
DATE / REVIEWER: 2026-12-18 / multi-agent wave (Lead + queue-planner + polygon-auditor + numeric-probe + lean-macro)
ROUTE + SPEC HASH: route-2 cell-centered polygon macro companion pf-rt-polygon-macro,
  spec sha256 0c150109f5f6e422a30d8f37ce76cce202c64cbd4e4cc04d8805c340a66ae12c
OLD SCORE -> NEW SCORE: candidate-level not re-ranked (route table unchanged); targetStatus=limited,
  schemeStatus=usable-in-scope with two pre-registered target misses
CHANGED DIMENSIONS: removes fixed triangle/quad/edge-count restriction on original mesh (general straight-sided
  simple polygons; arbitrary finite edge count, nonconvex, collinear/hanging allowed); fixed ear-clipping auxiliary
  triangulation with macro P_r(K) pressure; parameter-free implementation; polynomial/mesh diagnostics
NEW EVIDENCE: probe/energy/pf-rt-polygon-macro/{probe.py,results.json,report.md,verdict-num.json,verdict-lean.json};
  py/fvm_research/adapters/pf_rt_polygon_macro.py; py/fvm_research/polygon_meshes.py;
  py/tests/test_pf_rt_polygon_macro.py (15 tests OK, expected failures=1);
  HOFVM/PFRTPolygonMacro/MacroPressureSchur.lean (20 theorems, standard axioms, build/check PASS, mutation KILLED);
  independent audit research/lean/pf-rt-polygon-macro-audit-2026-12-18.md
HARD GATES PASSED / FAILED: E0 topology/exactness(r=2)/conservation/SPD finite-patch/parameter purity pass;
  B1 r=1 quadratic-pressure flux exactness target is mathematically unattainable with macro P_1(K) pressure (24 red rows);
  B2 E1 flux order r+1 fails for r=1,2 (observed flux order r; pressure order r+1; fine RT control r+1/r+1);
  P2 only finite-patch/conditional algebraic, no mesh-uniform stability; L only conditional Schur/transfer algebra
UPDATED RANK AND WHY: route-2 remains the strongest parameter-free mixed baseline, but this candidate cannot be
  claimed as high-order flux or acceptance-ready under its locked spec; do not promote until target/spec or space is revised
NEXT SINGLE GATE: decide (i) re-specify flux exactness/order honestly (r=1 exact only for u in P_r(K); flux order r with
  consistency explanation) or redesign pressure/flux space; then discharge actual W_ff/B_f/geometry/gauge and derive
  a concrete stability+consistency+error root theorem (still without tuning parameters).
```
