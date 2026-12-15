# Feasibility assessment: high-order conservative SPD FVM/FVE

**Purpose.** Rank research routes by feasibility against the user's full technical target, not by novelty. This is a provisional planning estimate based on repository state through 2026-12-15 and the downloaded papers in `literature/`. It is not a theorem or measured probability. Update it only when a new source, exact patch, verified implementation, or proof changes a score; record the old and new score with evidence.

## Scoring rubric

Score each dimension 0–3 using the definitions in the root README §3.1. Weighted total is out of 54. Scores describe current evidence and feasibility of reaching the project goal, not just the standard method family. A 0 on a hard requirement D0, P1, P2, or B blocks that route as a primary solution until the obstacle is resolved. Novelty is assessed separately.

Dimensions, in order: `D0` real cell DOFs ×3; `P1` local conservation ×3; `P2` SPD/kernel/uniform stability ×3; `P3` target order ×2; `B` boundaries/load ×2; `P4` parameter-free canonicalization ×2; `L` Lean-to-physical-operator bridge ×2; `A` available assets/theory ×1.

| Rank | Route | D0 | P1 | P2 | P3 | B | P4 | L | A | Total | Confidence | Current reason and first decisive gate |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| 1 | Hybrid cell moments + shared face moments, HHO/FVE energy | 3 | 3 | 3 | 3 | 2 | 1 | 2 | 3 | **46/54** | Medium-high for a valid high-order method; medium for full project target | Mature local cell/face polynomial energy framework and static condensation. Gate: recover a single-valued conservative flux from the actual local energy, then show a canonical parameter-free stabilization and mixed-boundary closure. Standard HHO is a baseline, not a novelty claim. |
| 2 | Div-matched mixed RT/FVE, extended to general boundaries and energy contract | 2 | 3 | 2 | 3 | 1 | 3 | 1 | 3 | **40/54** | High for limited-scope valid FVE; medium-low for full target | Existing `divmatch-rt` has bounded structured tri/quad r=1/2 numerical evidence (weak all-Dirichlet + homogeneous pure Neumann; **not periodic**), locked spec `c6de7013…`, and abstract algebra assets. Gate: physical RT basis/Piola/assembly bridge plus nonzero Neumann/mixed boundary closure; then resolve the face-flux/energy-gradient mismatch. |
| 3 | Arbitrary-order mixed MFD / mimetic Gram | 2 | 3 | 3 | 3 | 2 | 1 | 0 | 3 | **39/54** | High as a method baseline; low-medium for this project's special certification contract | Arbitrary-order mixed MFD theory exists on polygonal/polyhedral meshes. Gate: extract exact DOFs, local product, stabilization parameter rule, and numerical flux from the paper; build an equivalent local patch and check whether cell scalar moments are genuine unknowns in the desired sense. |
| 4 | Incidence-coupled cell-moment Gram energy `z=(D ū,m)` | 3 | 2 | 1 | 2 | 1 | 2 | 1 | 1 | **31/54** | Low-medium; central hypothesis but high algebraic risk | Direct match to the proposed cell-moment concept; `r3g-1/r3g-2` expose load-duality and forced-row incompatibility. Gate: solve the smallest rational patch with correct dual load and complete boundary rows; require exact feasible witness or Farkas certificate before writing a solver. |
| 5 | SM-VFVM vertex-energy extension | 0 | 1 | 2 | 1 | 1 | 3 | 2 | 2 | **29/54** | Medium as an energy template; low fit to requested cell-moment direction | Proven second-order energy→Hessian template, but vertex-only enrichment fails D0 (no independent cell moments) and the as-implemented per-cell flux fails the P1 single-shared-face-flux gate (audit `smvfvm-recipe/face-flux-audit.md`: cell flux mismatch ~ flux scale, also at solution; only vertex-balance/telescoping holds). Gate: add cell moments as independent solution DOFs **and** change the conservation structure to a single-valued shared face flux; otherwise keep as reference only. |
| — | Mean-only wide stencil / OP-1 branch | 0 | 2 | 1 | 2 | 1 | 2 | 1 | 2 | **23/54** | Medium for narrow structured instances; not eligible as the target route | OP-1 witnesses show that some average-only P2 constructions are possible, but D0 fails the requested real-added-DOF condition. Use only as a control to measure what cell moments add. |

The totals do not automatically establish rank: a route scoring highly on common theory may have a decisive target-specific blocker. In particular, the HHO route leads as the most feasible **construction baseline**, while incidence Gram remains the most direct test of the user's original cell-moment energy hypothesis.

## Evidence ledger behind the provisional scores

- **Hybrid/HHO:** papers `di-pietro-ern-2015-hho-variable-diffusion.pdf`, `di-pietro-ern-2017-introduction-to-hho.pdf` (actual authors Di Pietro–Tittarelli), and `cockburn-di-pietro-ern-2016-hho-hdg-bridge.pdf`; extraction `research/energy/literature/notes/hho-fve.md`. Independent cell+face `P^k` DOFs, reconstruction, symmetric energy, fixed `kappa/h` scaling but non-unique stabilization form; one-sided flux/conservation only at the discrete solution; homogeneous Dirichlet only; no `dE/dy` for oriented face-difference variables. The candidate must supply canonical stabilization choice, Neumann/mixed closure, and the face-flux identity itself.
- **RT/FVE:** `research/energy/divmatch-rt-closeout.md`, `research/energy/reliable-construction.md`, `research/energy/candidates/divmatch-rt/spec.md` (synced, SHA-256 `c6de7013…`), and audit `research/energy/literature/notes/rt-divmatch.md`. Numerical scope is bounded structured triangles/parallelograms with constant coefficients and r=1/2, weak all-Dirichlet (nonhomogeneous patch/reproduction, homogeneous convergence) plus homogeneous pure Neumann; **not periodic**. Current physical-space Lean bridge (interface cardinality mismatch) and target energy-gradient identity remain open.
- **MFD:** `gyrya-lipnikov-manzini-2016-arbitrary-order-mixed-mfd.pdf`, `lipnikov-manzini-2016-mixed-formulations-polyhedral-meshes.pdf`, `research/energy/mfd-survey/report.md`, and extraction `research/energy/literature/notes/mfd.md`. Genuine cell moments D0 pass; local product has a free `mu_E` family and (S1) stability is assumed rather than proved for a canonical rule; nonhomogeneous Dirichlet only; no static condensation; no `dE/dy`.
- **Incidence Gram:** `possible-energy-definitions.md`, `candidates/r3g-1/spec.md`, `candidates/r3g-2/spec.md`, and round-3 entry in `docs/numerical-experiments.md`. Both specifications encountered force-row/load-pairing conflicts; do not treat a proposed SDP completion as an existence proof.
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
OLD SCORE -> NEW SCORE: P1 3 -> 1; total 31/54 -> 29/54
CHANGED DIMENSIONS: P1 (local conservation) only
NEW EVIDENCE (paths, exact theorem/check names): research/energy/smvfvm-recipe/face-flux-audit.md and
  audit_face_flux.py: max|s1 F1 + s2 F2| is ~1.8-2.0x flux scale on triangular/sine/kershaw grids,
  for random DOFs and at the discrete solution; cell balance residual nonzero
HARD GATES PASSED / FAILED: D0=0 already blocks as target; P1 fails as implemented (vertex-balance only)
UPDATED RANK AND WHY: rank 5 unchanged; total lower; remains an energy→Hessian template only
NEXT SINGLE GATE: if reused, add cell-moment DOFs and a genuine single-valued shared face flux
```
