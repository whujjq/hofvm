# Defect Ledger

Each entry: ID, severity, category, location, math-vs-code, repro, impact, fix, status.
Status "open" = not fixed (this audit does not modify production code).

---

## F-01 — P4 recovery needs 4-ring patch; 3-ring (16-cell) patch numerically singular
- **Severity:** Medium · **Category:** numerical-stability / discretization
- **Location:** `py/cim_fvm/recovery.py::Recovery._build` (patch loop `range(min_rings,6)`),
  `patch_cells`; `scheme.py::_dof_maps`.
- **Math:** the scaled-monomial cell-average sampling matrix `A[L,α]=(1/|L|)∫_L ((x−x_K)/h_K)^α`
  must have full column rank `N_k=(k+1)(k+2)/2`. On a tensor-product m×m patch the
  x-only monomials `{1,x,x²,…,xᵏ}` produce only m distinct x-cell-averages, so
  degree-k reproduction needs m ≥ k+1. For k=4, the 4×4 (16-cell) patch has
  m=4<5 ⇒ rank ≤ 14 < 15.
- **Repro:** `structured_quad(4)`, `Recovery(..., degree="P4")` raises `RankError`;
  `patch_cells(mesh, corner, 3)` gives 16 cells with `σ_min/σ₀ = 3.04e-18`.
- **Observed vs expected:** expected a bounded "one-ring" patch (abstract); observed
  up to 4 rings / 25 cells (corner), patch sizes up to 45 cells (quad) / 46 (tri),
  nnz/row up to 55 (quad P4) / 64 (tri P4). Moment conditioning `σ_min/σ₀ ≈ 2.35e-4`
  ⇒ recovered 4th-derivative moments carry ~1e-9 relative error.
- **Impact:** larger stencil than advertised; ill-conditioned P4 moments plausibly
  contribute to P4's measured under-order (3.85 vs 4). Reproduction still exact
  (T1: 1e-14), so not a correctness bug.
- **Fix:** document the true ring budget; consider a weighted/tensor-aware patch or
  a preconditioned basis for P4; raise `RankError` only after a documented max-patch.

## F-02 — Theorem 2 (L² = O(hᵏ)) and the "blocked boost" remark contradict P3 order 4
- **Severity:** Medium · **Category:** error-measurement / paper-theory
- **Location:** `paper/main.tex` Theorem 2 (`thm:l2`), Remark `rem:scope`, Table
  `tab:high`; reproduced in `py/cim_fvm/run_experiments.py::m7`.
- **Math:** the paper bounds L² by O(hᵏ) and claims the cell-average test space
  "blocks the Aubin–Nitsche boost" (order k for all k). Measured P3 L² EOC = 3.65,
  4.33 (order ≈4 = k+1); P4 = 3.18, 3.85.
- **Repro:** `run_one("quad", n, "u1", "I", 10, degree="P3")` for n=8,16,32; T3
  decomposition (`scripts/audit/t3_decompose.py` + `stage_audit.py::p3_decompose`)
  shows the P3 *discrete* error itself is O(h⁴) (EOC 3.64→4.32), not O(h³).
- **Observed vs expected:** Theorem 2 predicts P3 ≤ O(h³); observed O(h⁴).
- **Impact:** the paper's own high-order table contradicts its stated L² estimate;
  the "blocked boost" explanation is correct only for even k. The even–odd pattern
  (P2→2, P3→4, P4→4) is the standard SIPG phenomenon; implementation errors were
  excluded first (T1/T2 pass, dense-vs-sparse 1e-15, quadrature insensitive).
- **Fix:** restate the L² result as O(hᵏ) with a note that odd-k achieves O(hᵏ⁺¹)
  (or prove the dual-consistency gain for odd k); do not claim the boost is blocked
  universally.

## F-03 — u2 = eˣ sin y is harmonic (f = 0): a zero-source benchmark
- **Severity:** Medium · **Category:** experimental-design
- **Location:** `py/cim_fvm/run_experiments.py::CASES["u2"]`, paper `eq:sols`.
- **Math:** `∂ₓₓ u2 = eˣ sin y`, `∂ᵧᵧ u2 = −eˣ sin y` ⇒ `Δu2 = 0` ⇒ `f = −Δu2 = 0`.
  The discrete RHS `b_K = ∫_K f + boundary-penalty` is driven solely by the
  nonhomogeneous Dirichlet datum.
- **Repro:** `make_f` with the production u2 Hessian returns `−tr(H)=0` everywhere;
  verified by symbolic differentiation.
- **Impact:** one of the two principal benchmarks never exercises source-term
  integration or the volume-residual term; a source-integration defect would be
  invisible to u2 (but visible to u1). It does not corrupt the P2/P3/P4 *orders*
  (also measured on u1) but weakens the benchmark suite.
- **Fix:** add genuinely nonzero-source MMS with varied boundary structure (e.g.
  `cos(πx)sin(2πy)`, a cubic) — confirmed to run and converge in this audit.

## F-04 — §2.4 "nonzeros only on the patch N(K)" is inaccurate
- **Severity:** Medium · **Category:** paper-code consistency
- **Location:** `paper/main.tex` eq. `eq:system`; `py/cim_fvm/scheme.py::_assemble`.
- **Math:** the flux across σ=K∩L couples p_K *and* p_L; p_L's reconstruction
  depends on N(L). So row K's sparsity is N(K) ∪ ⋃_{L∼K} N(L).
- **Repro:** P2 quad n=8: nnz/row max = 21 while max patch size = 15
  (`scripts/audit` sparsity probe).
- **Impact:** documentation inaccuracy; the sparsity *tables* (≤21/≤25, P2) are
  themselves correct.
- **Fix:** correct the sentence to "…nonzeros only on N(K) and the patches of its
  face-neighbours".

## F-05 — h_K = √area (code) vs diam(K) (paper); "h=1/n" conflicts with diam
- **Severity:** Low · **Category:** paper-code consistency
- **Location:** `py/cim_fvm/mesh.py::h_cell` returns `sqrt(areas[k])`; paper §2.1
  defines `h_K = diam(K)`, `h = max h_K = 1/n`.
- **Math:** a square of side s has diam √2·s ≠ √area = s; so `h = √2/n`, not 1/n.
- **Impact:** the length scale enters η_σ = η₀σ_max/h_σ and the recovery scaling;
  the discrepancy is absorbed into the free parameter η₀, so no order change, but
  the definitions are mutually inconsistent.
- **Fix:** align code and paper on one definition (diam or √area).

## F-06 — σ_max(Λ) is a global centroid sample, not face-local
- **Severity:** Low · **Category:** paper-code consistency
- **Location:** `py/cim_fvm/scheme.py::Scheme.__init__` (`self.smag` = max over
  cell centroids); paper eq. `eq:flux` says "σ_max(Λ) … on σ".
- **Impact:** identical for constant Λ; for spatially varying Λ the penalty uses a
  global bound, which is conservative but differs from the stated definition.
- **Fix:** sample σ_max(Λ) on each face, or state the global-sup convention.

## F-07 — dead `sgn` variable in the assembly loop
- **Severity:** Low · **Category:** implementation
- **Location:** `py/cim_fvm/scheme.py::_assemble` (`for (K, L, sgn) in ...`; `sgn`
  never used).
- **Impact:** none (the normal flip is handled separately); cosmetic.

## F-08 — eliminated operator symmetric part is indefinite (no coercivity)
- **Severity:** Low (informational) · **Category:** linear-algebra / stability
- **Location:** `scheme.py` (assembly); measured in `scripts/audit/stage_audit.py::solver_check`.
- **Observed:** `λ_min(sym A) < 0` for P3 (quad −0.12, tri −82.7); `|A−Aᵀ|/|A| ≈ 0.12–0.16`.
- **Impact:** confirms the paper's choice of inf–sup (not coercivity) is the correct
  stability notion for the non-SIPG penalty structure; the method is *not* coercive.
- **Fix:** none (correct as stated); keep the inf–sup assumption explicit.

## F-09 — recovery `RankError` message understates the ring budget
- **Severity:** Low · **Category:** reproducibility / robustness
- **Location:** `py/cim_fvm/recovery.py::_build` — the loop tries `range(1,6)`
  (5 rings) but the message says "even at 3 rings".
- **Impact:** misleading diagnostics; P4 on n=4 quad fails hard (RankError) rather
  than reporting "mesh too coarse".
- **Fix:** correct the message; optionally a friendlier "mesh too small for degree k".

---
**Status:** all open (no production-code modifications made, per audit rules).
