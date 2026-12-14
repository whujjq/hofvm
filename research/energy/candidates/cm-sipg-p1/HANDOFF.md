# Handoff: cm-sipg-p1 cell-moment baseline

## Purpose and verdict

This folder contains a **validated small baseline**, not the target novel high-order method. `cm-sipg-p1` stores one cell mean and two first central moments on each Cartesian square, reconstructs a discontinuous affine polynomial, and uses the symmetric interior penalty energy. This is SIPG(P₁) under an invertible local basis change. It is second order in the observed study and has **no novelty claim**.

Use it to test the workflow and to screen future moment-energy proposals for equivalence to existing DG operators. Do not continue trying to make this candidate satisfy the project's high-order novelty target by renaming its moment coordinates.

## Evidence and reproduction

Specification: `spec.md`, id `cm-sipg-p1-v1`. At the time of validation its SHA-256 was
`2ea6702633ed571339e15ee2118cb022b9f01966269b0ee64531bfd7f14ae9d1`.

Run from repository root:

```sh
python3 research/energy/candidates/cm-sipg-p1/verify_patch.py
python3 research/energy/candidates/cm-sipg-p1/convergence.py
```

Exact `Fraction` assembly on the periodic 2×2 patch passed:

- local moment map determinant `1/16` per cell;
- matrix symmetric, rank 11/12, constant-only kernel;
- after deleting one constant coordinate, all 11 exact LDL pivots are positive (minimum `273/544`), proving positive semidefiniteness on this patch;
- cell-mean residual equals oriented numerical-face-flux sum on the recorded rational non-solution vector;
- reversing face orientation leaves the matrix unchanged.

With penalty 4, the manufactured periodic solution `sin(2πx)sin(2πy)` gave L² errors for n=`4,6,8,10,12,16,20` of
`0.192654, 0.120849, 0.080502, 0.056494, 0.041440, 0.024708, 0.016269`; observed rates rise from `1.15` to `1.87`. This is E1 numerical evidence for small uniform periodic Cartesian meshes, not a proof of the asymptotic rate.

Mutation: `CM_PENALTY=0 python3 research/energy/candidates/cm-sipg-p1/verify_patch.py` exits nonzero, as expected. The patch coercivity assertion detects removal of the penalty.

Detailed report and machine-readable evidence are in `report.md` and `verdict-num.json`.

## What remains open

- No Lean formalization was done.
- Penalty 4 has no proved mesh-uniform coercivity bound or canonical parameter derivation; P4 is open.
- No a priori consistency/error estimate was proved; the convergence study is only numerical.
- The exact kernel/positivity result is for one finite patch only.
- No boundaries, nonuniform or non-Cartesian meshes, variable tensors, or general polynomial degree were covered.
- The numerical study uses a dense NumPy solve and small grids, so it is a diagnostic rather than a production solver.

## Implementation pitfall discovered

The first exact patch verifier version used the same face-side sign for both cell traces and omitted the normal sign in the averaged normal derivative. Its orientation assertion failed. Correcting those two verifier signs made the exact orientation check pass. This was a verifier bug, not a scheme counterexample. Preserve the orientation-reversal assertion in future extensions.

## Suggested next action for the receiving agent

1. Read this handoff, then `spec.md` and `report.md`; do not rerun the old construction search unchanged.
2. Keep this candidate as the SIPG(P₁) reference and use exact basis-transform/operator comparison to reject equivalent proposals early.
3. For the main goal, start a **new versioned candidate** with genuinely higher-order cell moments and a specified energy-to-face-flux map. Before expensive validation, prove or disprove on the smallest patch that the operator differs from known SIPG/MFD/HDG constructions.
4. Apply the P0 specification lock and label evidence E0–E3. A polynomial reproduction test or rising observed rate alone is not a high-order convergence theorem.

The validation work was committed as `7610bc3` (`Validate cell-moment energy baseline`). This handoff was added afterward for agent continuity.
