# Energy/FVM candidate archive and new-spec entry point

This directory contains versioned candidate specifications and comparison baselines. Many entries are historical proposals that were refuted, shown equivalent to an existing method, or left open. They remain here as evidence against repeating prior dead ends; **the presence of a `spec.md` does not mean that a scheme was implemented or validated**.

## Current direction

The active target is a high-order conservative SPD FV/FVE method with real added solution DOFs. Cell moments are the first design direction. Hybrid cell+face moment energy, incidence-coupled cell-moment Gram, and carefully bridged RT/MFD FVE constructions are eligible. No candidate is restricted to periodic or all-Dirichlet boundaries by default.

Before adding a candidate:

1. Read the root [`README.md`](../../../README.md), [`docs/agent-handoff.md`](../../../docs/agent-handoff.md), [`research/energy/route-assessment.md`](../route-assessment.md), and [`REGISTRY.md`](REGISTRY.md).
2. Search `probe/energy/`, `docs/numerical-experiments.md`, `docs/FAILURES-hofvm.md`, and `research/lean/proof_attempts.jsonl` for the same construction or failure.
3. Create a new versioned directory/spec rather than silently editing a refuted historical spec. Put the scope and intended difference from previous candidates at the top.

## Candidate specification minimum

Every new `spec.md` records:

- `spec_id`, version, locked SHA-256, equation/sign convention, coefficient and mesh families;
- every independent solution and flux DOF, per-cell/per-face counts, moment normalization, polynomial unisolvence, and whether DOFs are retained or condensed;
- local reconstruction, energy/bilinear form, load pairing, quadrature, boundary data for Dirichlet/Neumann/mixed cases;
- the exact shared face-flux formula and cell residual, with a proof sketch of local conservation;
- symmetry, kernel, uniform stability and reference norm claims;
- predicted approximation and solution-error orders by norm, parameter inventory, novelty/equivalence risks;
- minimum exact patch, red-light mutations, expected failure modes, and explicit stop conditions.

Math reasoning precedes Lean work. A proposed SDP or minimization rule is not an existence proof. Check exact patch feasibility and load/boundary compatibility before implementing a mesh solver.

## Evidence locations and authority

- [`REGISTRY.md`](REGISTRY.md): candidate family map and historical status notes. Some sections contain dated snapshots; for current verdicts use the latest candidate report and [`research/energy/route-assessment.md`](../route-assessment.md).
- `probe/energy/<id>/`: validation, counterexamples, logs and verdicts. Match every result to the exact spec hash.
- [`../literature/README.md`](../literature/README.md): downloaded primary papers and bibliography.
- [`../possible-energy-definitions.md`](../possible-energy-definitions.md): design menu for cell-moment energy; proposals only.
- [`../divmatch-rt-closeout.md`](../divmatch-rt-closeout.md): scope and missing bridge for the mixed RT/FVE reference.
- [`../reliable-construction.md`](../reliable-construction.md): cross-candidate lessons and construction assets.

## Status vocabulary

`usable-in-scope` means the defined method has supporting evidence in the stated scope. `conditional` means named assumptions remain open. `invalid/refuted` means a core claim for that exact spec was disproved. `open` means evidence is insufficient. `target_status` is separate: a usable baseline may still miss high order, boundary scope, zero-parameter construction, or formalization goals.
