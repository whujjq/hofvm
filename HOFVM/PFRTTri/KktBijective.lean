/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.KktAlgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite-dimensional KKT bijectivity

For any SPD `W` and injective `B.mulVec`, the abstract mixed KKT map is
injective; since it is a linear endomorphism of a finite-dimensional real
vector space, it is bijective.  Thus every right-hand side admits a unique
abstract KKT solution.  Concrete global/boundary/gauge instances remain later
obligations.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def kktLinear {nq nu : ℕ}
    (W : Matrix (Fin nq) (Fin nq) ℝ) (B : Matrix (Fin nq) (Fin nu) ℝ) :
    ((Fin nq → ℝ) × (Fin nu → ℝ)) →ₗ[ℝ]
      ((Fin nq → ℝ) × (Fin nu → ℝ)) where
  toFun := kktMap W B
  map_add' := by
    intro z w
    apply Prod.ext
    · funext i
      simp [kktMap, Matrix.mulVec_add, add_assoc, add_left_comm, add_comm]
      abel
    · funext i
      simp [kktMap, Matrix.mulVec_add]
      abel
  map_smul' := by
    intro s z
    apply Prod.ext
    · funext i
      simp [kktMap, Matrix.mulVec_smul]
      ring
    · funext i
      simp [kktMap, Matrix.mulVec_smul]

theorem kktMap_bijective {nq nu : ℕ}
    {W : Matrix (Fin nq) (Fin nq) ℝ} {B : Matrix (Fin nq) (Fin nu) ℝ}
    (hW : QuadPosDef W) (hB : Function.Injective B.mulVec) :
    Function.Bijective (kktMap W B) := by
  refine ⟨kktMap_injective hW hB, ?_⟩
  have hinj : Function.Injective (kktLinear W B) := kktMap_injective hW hB
  exact LinearMap.injective_iff_surjective.mp hinj

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.kktMap_bijective
