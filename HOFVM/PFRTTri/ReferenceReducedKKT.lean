/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.KktBijective

/-!
# Reduced KKT systems on a flux subspace

A Dirichlet/mixed flux space is parametrized by a matrix `F` whose columns map
free flux parameters into coefficient vectors.  If `F` is injective and the
reduced constraint `Fᵀ B` is injective, the reduced KKT system is bijective.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

theorem reduced_kkt_bijective {nq nu nf : ℕ}
    {W : Matrix (Fin nq) (Fin nq) ℝ} {B : Matrix (Fin nq) (Fin nu) ℝ}
    {F : Matrix (Fin nq) (Fin nf) ℝ}
    (hW : QuadPosDef W) (hF : Function.Injective F.mulVec)
    (hBF : Function.Injective ((Fᵀ * B).mulVec)) :
    Function.Bijective (kktMap (Fᵀ * W * F) (Fᵀ * B)) := by
  have hWF : QuadPosDef (Fᵀ * W * F) := by
    refine ⟨?_, ?_⟩
    · simp [Matrix.transpose_mul, hW.1, Matrix.mul_assoc]
    · intro x hx
      have hFx : F.mulVec x ≠ 0 := by
        intro h0
        exact hx (hF (by simpa using h0))
      have hquad : dotProduct x ((Fᵀ * W * F).mulVec x) =
          dotProduct (F.mulVec x) (W.mulVec (F.mulVec x)) := by
        rw [show Fᵀ * W * F = Fᵀ * (W * F) by rw [Matrix.mul_assoc],
          ← Matrix.mulVec_mulVec]
        have htw : dotProduct x (Fᵀ.mulVec ((W * F).mulVec x)) =
            dotProduct (F.mulVec x) ((W * F).mulVec x) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [htw, ← Matrix.mulVec_mulVec]
      rw [hquad]
      exact hW.2 (F.mulVec x) hFx
  exact kktMap_bijective hWF hBF

theorem reduced_kkt_exists_unique {nq nu nf : ℕ}
    {W : Matrix (Fin nq) (Fin nq) ℝ} {B : Matrix (Fin nq) (Fin nu) ℝ}
    {F : Matrix (Fin nq) (Fin nf) ℝ}
    (hW : QuadPosDef W) (hF : Function.Injective F.mulVec)
    (hBF : Function.Injective ((Fᵀ * B).mulVec))
    (rhs : (Fin nf → ℝ) × (Fin nu → ℝ)) :
    ∃! z : (Fin nf → ℝ) × (Fin nu → ℝ),
      kktMap (Fᵀ * W * F) (Fᵀ * B) z = rhs := by
  have hb := reduced_kkt_bijective hW hF hBF
  obtain ⟨z, hz⟩ := hb.2 rhs
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hb.1 (by rw [hw, hz])

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.reduced_kkt_bijective
#print axioms HOFVM.PFRTTri.reduced_kkt_exists_unique
