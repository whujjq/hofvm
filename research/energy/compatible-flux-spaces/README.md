# Compatible local flux spaces for a high-order SPD FVM

Status: **completed research task** (2026-12-16); all seven deliverables are
present. This directory is the dedicated
workspace for the research question:

> Can we construct a minimal, polygon-compatible local flux space whose boundary
> normal moments are independently representable, whose divergence is compatible
> with the scalar space, and whose discrete energy produces a stable SPD
> high-order FVM?

The task is research-first: **do not modify existing implementations** before
local algebraic/mathematical validity is established.  The existing `pf-rt-tri`
and `pf-rt-quad` implementations and the `probe/energy/pf-rt-polygon/` E0 audit
are fixed inputs/evidence, not files to rewrite in this task.

## Deliverables

1. [`01_local_space_audit.md`](01_local_space_audit.md) — repository/local-space
   audit, exact definitions, exact rank/moment calculations.
2. [`02_candidate_space_constructions.md`](02_candidate_space_constructions.md)
   — enriched RT, MFD-inspired, hybrid/HHO, and custom energy-compatible local
   spaces; explicit constructions and obstructions.
3. [`03_energy_spd_analysis.md`](03_energy_spd_analysis.md) — local/global energy
   SPD, kernels, boundary conditions and assembly implications.
4. [`04_convergence_proof_strategy.md`](04_convergence_proof_strategy.md) —
   consistency/approximation/error roadmap with assumptions and open lemmas.
5. [`05_numerical_validation.md`](05_numerical_validation.md) — reproducible
   exact/numerical checks, rank certificates and (where justified) convergence.
6. [`06_lean_formalization_plan.md`](06_lean_formalization_plan.md) — staged
   Lean definitions, dependencies and milestones.
7. [`FINAL_RECOMMENDATION.md`](FINAL_RECOMMENDATION.md) — integrated decision,
   limitations, minimal viable implementation and next three tasks.

## Evidence discipline

- Distinguish E0 exact facts, E1 numerical observations, E2 discrete theorems,
  E3 convergence theorems, literature statements and design proposals.
- Every rank/SPD claim must be reproducible or have a mathematical proof.
- Do not confuse boundary-trace surjectivity with full local unisolvence; do not
  confuse local SPD with global SPD; do not confuse polynomial degree with a
  proved convergence order.
- Keep P4 zero-tuning requirement active unless a canonical closed-form rule is
  proved.

## Outcome (short)

The abstract minimal compatible space exists (`d_min = n_e(r+1)+n_r-1`), but
its energy is not unique and a canonical strongly `H(div)` polynomial realization
is not automatic. Classical RT fails the polygon boundary-moment capacity for
`n_e > r+3`; moment-only enrichment works at the price of increasing degree and
losing strong `H(div)`; MFD-inspired spaces close the local polygon algebra but
leave `μ_E` free (P4 conflict); standard HHO is hybrid and fails strict
off-solution P1. The recommended next candidate is a **locked-rule
MFD-inspired r=1 polygon method** (or an equivalent custom canonical energy),
starting with a 2-cell exact patch and a uniform `(S1)` proof. See
[`FINAL_RECOMMENDATION.md`](FINAL_RECOMMENDATION.md).

## Existing inputs to read first

- `research/energy/compatible-flux-spaces/README.md` (this file)
- `probe/energy/pf-rt-polygon/{report.md,results.json,probe.py}`
- `research/lean/polygon-feasibility-audit-2026-12-16.md`
- `py/fvm_research/adapters/pf_rt_tri.py`, `pf_rt_quad.py`
- `research/energy/candidates/pf-rt-tri/spec.md`, `pf-rt-quad/spec.md`
- `research/energy/literature/notes/mfd.md`, `rt-divmatch.md`
- `docs/theorem-tree.md`, `docs/assumption-ledger.md`, `docs/agent-handoff.md`
