/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceTriangleSubdivision

/-!
# Recursive dyadic cell maps

A depth `n` cell is a word `Fin n → Fin 4`; each word composes the four
homothetic reference sub-triangle maps.  Each cell map is represented as a
single `affineMapFin`.
-/

namespace HOFVM.PFRTTri

open MeasureTheory
open scoped BigOperators

noncomputable def dyadicChildJ : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  | 1 => (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  | 2 => (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  | 3 => triMMatrix

noncomputable def dyadicChildV : Fin 4 → Fin 2 → ℝ
  | 0 => 0
  | 1 => fun j : Fin 2 => if j = 0 then (1 / 2 : ℝ) else 0
  | 2 => fun j : Fin 2 => if j = 0 then (0 : ℝ) else 1 / 2
  | 3 => fun _ : Fin 2 => (1 / 2 : ℝ)

noncomputable def dyadicChildMap (i : Fin 4) : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  affineMapFin (dyadicChildJ i) (dyadicChildV i)

lemma dyadicChildMap_zero : dyadicChildMap 0 = triHalfMap := rfl
lemma dyadicChildMap_one : dyadicChildMap 1 = triQMap := rfl
lemma dyadicChildMap_two : dyadicChildMap 2 = triRMap := rfl
lemma dyadicChildMap_three : dyadicChildMap 3 = triMMap := rfl

lemma affineMapFin_comp (J1 J2 : Matrix (Fin 2) (Fin 2) ℝ)
    (v1 v2 x : Fin 2 → ℝ) :
    affineMapFin J1 v1 (affineMapFin J2 v2 x)
      = affineMapFin (J1 * J2) (v1 + J1.mulVec v2) x := by
  simp [affineMapFin, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

noncomputable def dyadicJ : (n : ℕ) → (Fin n → Fin 4) → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 1
  | n + 1, c => dyadicChildJ (c 0) * dyadicJ n (Fin.tail c)

noncomputable def dyadicV : (n : ℕ) → (Fin n → Fin 4) → Fin 2 → ℝ
  | 0, _ => 0
  | n + 1, c => dyadicChildV (c 0) + (dyadicChildJ (c 0)).mulVec (dyadicV n (Fin.tail c))

noncomputable def dyadicMap (n : ℕ) (c : Fin n → Fin 4) : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  affineMapFin (dyadicJ n c) (dyadicV n c)

lemma dyadicMap_succ (n : ℕ) (c : Fin (n + 1) → Fin 4) :
    dyadicMap (n + 1) c
      = fun x => dyadicChildMap (c 0) (dyadicMap n (Fin.tail c) x) := by
  funext x
  unfold dyadicMap dyadicChildMap
  rw [affineMapFin_comp]
  rfl

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.dyadicMap_succ
