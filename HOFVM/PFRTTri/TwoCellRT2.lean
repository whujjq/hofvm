/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2Energy

/-!
# Product-cell `r=2` flux energy

The product of two reference `RT_2` cells with the constant-tensor mass matrix
has positive definite flux energy.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

theorem twoCellRT2Energy_pos {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) (v0 v1 : Fin 15 → ℝ)
    (hv : v0 ≠ 0 ∨ v1 ≠ 0) :
    0 < dotProduct v0 ((rt2MassMatrix a b c).mulVec v0)
      + dotProduct v1 ((rt2MassMatrix a b c).mulVec v1) := by
  have hW : QuadPosDef (rt2MassMatrix a b c) :=
    rt2MassMatrix_quadPosDef ha hdet
  have hnonneg : 0 ≤ dotProduct v0 ((rt2MassMatrix a b c).mulVec v0) ∧
      0 ≤ dotProduct v1 ((rt2MassMatrix a b c).mulVec v1) := by
    constructor
    · by_cases h0 : v0 = 0
      · simp [h0]
      · exact le_of_lt (hW.2 v0 h0)
    · by_cases h1 : v1 = 0
      · simp [h1]
      · exact le_of_lt (hW.2 v1 h1)
  rcases hv with h0 | h1
  · have hpos := hW.2 v0 h0
    linarith
  · have hpos := hW.2 v1 h1
    linarith

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.twoCellRT2Energy_pos
