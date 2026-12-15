# Feasibility assessment: high-order conservative SPD FVM/FVE

**Purpose.** Rank research routes by feasibility against the user's full technical target, not by novelty. This is a provisional planning estimate based on repository state through 2026-12-15 and the downloaded papers in `literature/`. It is not a theorem or measured probability. Update it only when a new source, exact patch, verified implementation, or proof changes a score; record the old and new score with evidence.

## Scoring rubric

Score each dimension 0–3 using the definitions in the root README §3.1. Weighted total is out of 54. Scores describe current evidence and feasibility of reaching the project goal, not just the standard method family. A 0 on a hard requirement D0, P1, P2, or B blocks that route as a primary solution until the obstacle is resolved. Novelty is assessed separately.

Dimensions, in order: `D0` real cell DOFs ×3; `P1` local conservation ×3; `P2` SPD/kernel/uniform stability ×3; `P3` target order ×2; `B` boundaries/load ×2; `P4` parameter-free canonicalization ×2; `L` Lean-to-physical-operator bridge ×2; `A` available assets/theory ×1.

| Rank | Route | D0 | P1 | P2 | P3 | B | P4 | L | A | Total | Confidence | Current reason and first decisive gate |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| 1 | Hybrid cell moments + shared face moments, HHO/FVE energy | 3 | 3 | 3 | 3 | 2 | 1 | 2 | 3 | **46/54** | Medium-high for a valid high-order method; medium for full project target | Mature local cell/face polynomial energy framework and static condensation. Gate: recover a single-valued conservative flux from the actual local energy, then show a canonical parameter-free stabilization and mixed-boundary closure. Standard HHO is a baseline, not a novelty claim. |
| 2 | Div-matched mixed RT/FVE, extended to general boundaries and energy contract | 2 | 3 | 2 | 3 | 1 | 3 | 1 | 3 | **40/54** | High for limited-scope valid FVE; medium-low for full target | Existing `divmatch-rt` has periodic tri/quad r=1/2 numerical evidence and abstract algebra assets. Gate: physical RT basis/Piola/assembly bridge plus nonperiodic boundary/load case; then resolve the face-flux/energy-gradient mismatch. |
| 3 | Arbitrary-order mixed MFD / mimetic Gram | 2 | 3 | 3 | 3 | 2 | 1 | 0 | 3 | **39/54** | High as a method baseline; low-medium for this project's special certification contract | Arbitrary-order mixed MFD theory exists on polygonal/polyhedral meshes. Gate: extract exact DOFs, local product, stabilization parameter rule, and numerical flux from the paper; build an equivalent local patch and check whether cell scalar moments are genuine unknowns in the desired sense. |
| 4 | Incidence-coupled cell-moment Gram energy `z=(D ū,m)` | 3 | 2 | 1 | 2 | 1 | 2 | 1 | 1 | **31/54** | Low-medium; central hypothesis but high algebraic risk | Direct match to the proposed cell-moment concept; `r3g-1/r3g-2` expose load-duality and forced-row incompatibility. Gate: solve the smallest rational patch with correct dual load and complete boundary rows; require exact feasible witness or Farkas certificate before writing a solver. |
| 5 | SM-VFVM vertex-energy extension | 0 | 3 | 2 | 1 | 1 | 3 | 2 | 2 | **31/54** | Medium as an energy template; low fit to requested cell-moment direction | Proven second-order template, but vertex-only enrichment does not provide the requested independent cell moments or the target order. D0 is a hard gate here. Gate: add cell moments as independent solution DOFs and show they raise the attained order; otherwise keep as reference only. |
| — | Mean-only wide stencil / OP-1 branch | 0 | 2 | 1 | 2 | 1 | 2 | 1 | 2 | **23/54** | Medium for narrow structured instances; not eligible as the target route | OP-1 witnesses show that some average-only P2 constructions are possible, but D0 fails the requested real-added-DOF condition. Use only as a control to measure what cell moments add. |

The totals do not automatically establish rank: a route scoring highly on common theory may have a decisive target-specific blocker. In particular, the HHO route leads as the most feasible **construction baseline**, while incidence Gram remains the most direct test of the user's original cell-moment energy hypothesis.

## Evidence ledger behind the provisional scores

- **Hybrid/HHO:** papers `di-pietro-ern-2015-hho-variable-diffusion.pdf`, `di-pietro-ern-2017-introduction-to-hho.pdf`, and `cockburn-di-pietro-ern-2016-hho-hdg-bridge.pdf`. Read the actual bilinear form, stabilization scaling, local flux expression, polynomial degrees, boundary treatment, and theorem hypotheses before transferring any claim.
- **RT/FVE:** `research/energy/divmatch-rt-closeout.md`, `research/energy/reliable-construction.md`, and `research/energy/candidates/divmatch-rt/spec.md`. Numerical scope is periodic triangles/quadrilaterals with constant coefficients and r=1/2; current physical-space Lean bridge and target energy-gradient identity remain open.
- **MFD:** `gyrya-lipnikov-manzini-2016-arbitrary-order-mixed-mfd.pdf`, `lipnikov-manzini-2016-mixed-formulations-polyhedral-meshes.pdf`, and `research/energy/mfd-survey/report.md`. General high-order stability and convergence in the literature do not themselves prove the project's zero-parameter canonicalization or Lean bridge.
- **Incidence Gram:** `possible-energy-definitions.md`, `candidates/r3g-1/spec.md`, `candidates/r3g-2/spec.md`, and round-3 entry in `docs/numerical-experiments.md`. Both specifications encountered force-row/load-pairing conflicts; do not treat a proposed SDP completion as an existence proof.
- **SM-VFVM vertex:** `research/energy/smvfvm-recipe/` and `research/energy/smvfvm-q3-patch-design.md`; the latter is design-only and too restrictive to define the current target.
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
