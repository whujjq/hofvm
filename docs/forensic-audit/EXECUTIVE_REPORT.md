# Forensic Audit — Executive Report

**Repository:** `/Users/jage/AI/hofvm`  ·  **Baseline commit:** `bfe0b7f` (branch `main`)
**Working tree at start:** `paper/main.tex`, `paper/main.pdf` modified; untracked
`docs/deepseek-audit/`, `.mellos/pages/deepseek-audit.json`, `scripts/p3tri_convergence.py`.
No production code (`py/`, `paper/`, `HOFVM/`) was modified by this audit.
**Python:** `~/miniconda3/envs/py312/bin/python` (numpy 2.5.2, scipy 1.18.0).
**Audit scope:** `py/cim_fvm/` solver (scheme.py, recovery.py, quadrature.py, mesh.py,
run_experiments.py, diagnostics.py, redlights.py); paper §2–3; independent tests in
`scripts/audit/`; findings in this directory.

## Totals

| Severity | Count |
|---|---|
| Critical | 0 |
| High | 0 |
| Medium | 4 |
| Low | 6 |

No defect was found that falsifies the core numerical claims. The decisive tests
(T1/T2/T3) pass. The Medium findings are a benchmark-design weakness, a
paper-theory/measurement inconsistency, and two paper-code documentation
inaccuracies with real (if bounded) numerical consequences.

## The three decisive tests

- **T1 (exact polynomial reproduction, P1–P4, incl. boundary patches): PASS.**
  Independent Green-theorem exact cell averages fed to the production recovery;
  reconstruction error `max|p_K(x)−q(x)| ≈ 1e-14` on quad and tri meshes for all
  k=1..4. Mean-preserving correction is exact. *Caveat found:* the individual
  recovered moments are ill-conditioned (relative coefficient error grows to
  ~1e-9 for P4; design-matrix `σ_min/σ_0 ≈ 2e-4`), and the 3-ring (16-cell) patch
  is numerically singular (`σ_min/σ_0 ≈ 3e-18`), forcing 4-ring patches.

- **T2 (independent matrix assembly): PASS.**
  Independent design matrix (exact Green integration) + independent `lstsq`
  recovery matches production `B` to 1e-13; independent flux assembly from
  eq.(2.9) matches production `A` entry-for-entry to 1e-13. Flux antisymmetry is
  structural (interior-flux cancellation `|(A·1)_interior| ≈ 1e-14`), moment
  elimination is linear (superposition exact), row↔cell correspondence correct,
  permutation invariance 2e-15. `A` is genuinely nonsymmetric
  (`|A−Aᵀ|/|A| ≈ 0.12–0.16`).

- **T3 (error-source separation): the total L² error is dominated by the discrete
  (cell-average) error, not the reconstruction.**
  P2 (u1): `‖u−I_h u‖ = O(h³)` (EOC 3.2), `‖I_h u−p_h‖ = O(h²)` (EOC →2),
  cell-average error `= O(h²)`. So the order-2 L² limit is an intrinsic property
  of the cell-average test space (consistent with the paper's Theorem 2), not a
  reconstruction or error-evaluation defect. Error quadrature is converged
  (ng=4/6/8/10 give identical errors to 8 digits); sparse vs dense solve agree to
  1e-15, normalized residual 1e-17.

## u2 harmonic verdict

`u2 = eˣ sin y` is **harmonic**: `∂ₓₓ u2 = eˣ sin y`, `∂ᵧᵧ u2 = −eˣ sin y`, hence
`Δu2 = 0` and the manufactured source `f = −Δu2 = 0`. The benchmark is a
**nonhomogeneous-Dirichlet, zero-source** problem. Confirmed independently and in
the production `make_f` (`−tr(H) = −(eˣsin y − eˣsin y) = 0`).

**Consequence:** u2 exercises boundary-data handling and the homogeneous equation
but *never* the source-term integral `∫_K f dx` or the volume-residual term in the
cell balance. A defect in source integration would be invisible to u2 (but visible
to u1, whose source is `2π² sin πx sin πy ≠ 0`). It does not affect the P2/P3/P4
*order* interpretation (those are also measured on u1), but u2's smaller error
constants and mild superconvergence make it a weaker benchmark than u1.

## Most important findings

1. **[Medium, experimental-design] u2 is a zero-source benchmark** (see above).
2. **[Medium, paper-theory vs measurement] Theorem 2 states L² = O(hᵏ), and the
   remark claims the Aubin–Nitsche boost is "blocked". This is true for P2 (order
   2) but contradicted by P3, which reaches L² order ≈ 4 = O(hᵏ⁺¹).** The error
   decomposition shows the P3 discrete error itself is O(h⁴) (EOC 3.6→4.3), so the
   boost is *not* blocked for odd k. The pattern P2→2 / P3→4 / P4→3.85 matches the
   standard SIPG even–odd superconvergence. Implementation errors were ruled out
   first (T1/T2 pass, solver exact, quadrature converged).
3. **[Medium, discretization/paper-code] P4 recovery requires up to 4-ring patches;
   the 3-ring (16-cell) patch is numerically rank-deficient.** Root cause: an
   m×m tensor-product patch yields only m independent cell-averages per axis, so
   degree-4 univariate reproduction needs ≥5 intervals (5×5 = 25 cells). Patch
   sizes reach 45 (quad) / 46 (tri); nnz/row reaches 55 (quad P4) / 64 (tri P4).
   The abstract's "one-ring neighbourhood" is false for P3/P4.
4. **[Medium, paper-code] §2.4 "row K has nonzeros only on the patch N(K)" is
   inaccurate** — the stencil is N(K) ∪ (N(L) over face-neighbours), since the
   flux uses p_L's reconstruction. (nnz/row 21 > max patch 15 for P2 quad.)

Lower-severity findings: `h_K = √area` (code) vs `diam(K)` (paper), and the
paper's "h = 1/n" conflicts with its own `diam` definition; `σ_max(Λ)` is a
global centroid sample, not face-local as eq.(2.8) states; dead `sgn` variable in
assembly; the recovery `RankError` message ("3 rings") understates the actual
ring budget (5).

## Can the reported numbers be trusted?

The convergence orders (P1≈2, P2≈2 in L² and H¹; P3≈4; P4≈3.6–4.8 in L²),
conservation to machine precision, bounded P2 sparsity (nnz/row ≤21 quad, ≤25
tri), and the face-quadrature diagnosis were **independently reproduced**. The
numerical pipeline is faithful to its published flux definition. The main
qualification is *interpretive*, not numerical: the L² order for P3 is
superconvergent (O(h⁴)), which the paper's Theorem 2 and its "blocked boost"
remark do not capture. This is **not** evidence of fabricated data; it is a
theory-vs-measurement gap.

This audit is a defect hunt, not a proof of correctness: the inf–sup stability
and dual-consistency assumptions remain (as the paper itself states) unproved,
and only the constant-Λ / structured-mesh regimes were deeply exercised here.
