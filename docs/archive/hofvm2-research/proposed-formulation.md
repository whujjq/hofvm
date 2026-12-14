# HOFVM-2 Research — Proposed Formulation (recommended next method)

Recommended: **Direction C — certified adaptive mean-preserving recovery, keeping the single-valued SIPG flux and the cell-average-only global unknown.** This is the only direction whose novelty survives contact with Blanc et al. 2024. It is an *upgrade* (it does not remove W3/W4/W7); it turns the recovery spectral bound A3 from a numerical assumption into a proven theorem, and thereby makes the cell-average-only template **provably** convergent for the first time.

Notation follows `docs/operator-equivalence-audit.md` and `docs/numerical-scheme-spec.md`.

---

## 1. Continuous problem
−∇·(Λ∇u) = f in Ω=(0,1)², u = u_b on ∂Ω. Λ symmetric positive definite; **constant Λ for the first theorem** (variable/interface Λ is a separate extension, as in the current audit §3.4).

## 2. Discrete space (unchanged from HOFVM)
Global unknown: cell averages **ū = (ū_K)_{K∈T_h}** only.
Per-cell internal DOF (P_k, k=2 shown): moment vector m_K ∈ R², symmetric Hessian H_K ∈ R^{2×2}_sym, recovered from ū (never independent unknowns).

## 3. Recovery operator — the only changed ingredient
Replace HOFVM's open "Recovery + A3 spectral bound" by a **certified** recovery. For each cell K:

1. **Patch selection (certified, deterministic).** Start with ring-0 (K) ∪ ring-1 (edge neighbors). Compute the scaled sampling matrix
   M_K (rows = stencil cells L, columns = monomials {1, ξ₁/h_K, ξ₂/h_K, ξ₁²/h_K², ξ₁ξ₂/h_K², ξ₂²/h_K², …}).
   If σ_min(M_K) < θ (fixed threshold), add ring-2, then ring-3, up to R₀(k) rings. **If σ_min < θ at radius R₀(k): fail loudly** (never silently give a low-rank recovery — repo red line). Selection is fully deterministic (geometric rings, no heuristic shifting as in Blanc §3.3).

2. **Mean-preserving LS fit.** Weighted normal equations with the diagonal scale G (Blanc's G; HOFVM's scaled basis):
   (M_Kᵀ W_K M_K) a_K = M_Kᵀ W_K ū|_stencil,
   solved by QR/SVD (pinv), not by inverting M_KᵀM_K.

3. **Certification theorem (the contribution, replaces A3).**
   **Target.** On mesh class M = {shape-regular polygons, patch radius ≤ R₀(k)}, prove
   c₀ I ≤ M_Kᵀ W_K M_K ≤ C₀ I,  with c₀, C₀ independent of h, K, and patch geometry.
   This is the *falsifiable* core (see novelty-assessment.md, statement C). It is exactly what Blanc et al. 2024 do not prove, and what HOFVM currently assumes (A3) with only numerical σmin evidence.

## 4. Reconstruction polynomial (unchanged, mean-preserving)
p_K(x) = (ū_K − ½ tr(H_K Σ_K)) + m_K·ξ + ½ ξᵀ H_K ξ,  ξ = x − x_K,  Σ_K = (1/|K|)∫_K ξξᵀ dx,
so that (1/|K|)∫_K p_K = ū_K exactly. Gradient ∇p_K(x) = m_K + H_K ξ.

## 5. Single-valued face flux (unchanged SIPG, canonical operator)
Interior face σ=K∩L, unit normal n_σ, h_σ = max(h_K,h_L), η_σ = η₀ σ_max(Λ)/h_σ:
F̂_{K,σ}(p_h) = −∫_σ {{Λ∇p_h}}·n_σ ds + ∫_σ η_σ [p_h] ds,
{{Λ∇p_h}} = ½(Λ∇p_K + Λ∇p_L),  [p_h] = p_K − p_L.
Boundary face: F̂_{K,σ} = −∫_σ Λ∇p_K·n ds + ∫_σ η_σ (p_K − g) ds.
Conservation: F̂_{K,σ} + F̂_{L,σ} = 0 exactly (n_L = −n_K).

## 6. Discrete problem (unchanged conservative update)
Σ_{σ⊂∂K} F̂_{K,σ}(p_h) = |K| f_K,  f_K = (1/|K|)∫_K f.
Recovery is linear in ū ⇒ single linear system A_h ū_h = b_h.

## 7. Assembly and quadrature (unchanged, but stated precisely)
- Face integrals: 3-point Gauss–Legendre, exact for the degree-≤4 integrands at k≤4 (audit §3.2).
- Normal: true edge normal n_A (rot90 of edge vector, normalized) — NOT the Lean `nstar` simplification.
- Recovery: scaled basis + QR/SVD.

## 8. Stabilization / coercivity (kept honest)
The eliminated operator A_h remains **non-symmetric** (this direction does not remove W3). Coercivity is interval η₀∈{1,4} (W4) — accepted, not removed. The *added* guarantee is the recovery spectral bound (step 3), which closes the W1/W2/W9 gap and makes the convergence theorem unconditional on A3.

## 9. Convergence claim (the new, provable statement)
**Theorem (target).** Let u ∈ W^{k+1,∞}(Ω), Λ constant SPD, T_h ∈ M (shape-regular, patch ≤ R₀(k)), recovery satisfying c₀I ≤ M_KᵀW_KM_K ≤ C₀I, and A_h coercive at η₀∈{1,4}. Then
‖u − p_h‖_{1,h} ≤ C h^k ‖u‖_{W^{k+1,∞}},
with C independent of h. L² remains O(h^k) (duality still blocked; W7 not claimed away).

## 10. What this explicitly does NOT do (kept in the record)
- Does not remove W3 (non-symmetric) or W7 (L² blocked) — those require Direction B (non-novel) or a false OP-1.
- Does not handle discontinuous/variable Λ (still the open W8; quadrature/σmax caveats of audit §3.4 remain).
- Does not give positivity (unlike Blanc; could be bolted on via their nonlinear split, but that would break the linear theorem).

## 11. Fallback (if OP-1 trichotomy turns out *false*)
Then a symmetric cell-average-only locally-conservative scheme exists; its formulation is the symmetric energy form A_h = R_hᵀ K_h R_h + S_h with a *proven* single-valued face flux F_σ satisfying Σ_σ F_σ = (A_h ū)_K. The reconstruction R_h and stabilization S_h would need a new discrete integration-by-parts identity (the missing step of Direction A). This is a separate, higher-risk track, deferred until the OP-1 counterexample search concludes.

## 12. Verification plan (falsifiable gates, in order)
1. **G-C1.** Build the certified patch selector; on Kershaw n=128 confirm σ_min ≥ θ at bounded radius (reproduce HOFVM's 2.108e-4) and *certify* the radius ≤ R₀(k).
2. **G-C2.** Mutation test: a deliberately under-sampled patch must trigger the σ_min threshold and expand, and must fail loudly at R₀(k) if still ill-conditioned (assertion turns red).
3. **G-C3.** Prove (Lean target) the spectral bound c₀I ≤ MᵀWM ≤ C₀I on a first explicit mesh class (regular polygons, ring-1), then generalize to R₀(k).
4. **G-C4.** Reproduce P2/P3/P4 convergence with the certified recovery; verify P2≈2, P3≈4, P4≈3.5–3.9 are preserved and the L² order stays at k (not silently upgraded).
