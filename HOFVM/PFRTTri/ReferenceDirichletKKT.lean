/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceDirichletRT1
import HOFVM.PFRTTri.ReferenceDirichletRT2
import HOFVM.PFRTTri.ReferencePureNeumannGauge

/-!
# Local Dirichlet-face KKT systems

Prescribed face-moment data is lifted to a flux vector, shifted out of the
free-interior mass equation, and solved through the proved pure-Neumann gauge
KKT bijection.  This is a local reference-cell statement.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

theorem rt1_dirichlet_local_kkt_exists_unique
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (g : Fin 6 → ℝ) (rhs0 : Fin 2 → ℝ) (rhs1 : Fin 3 → ℝ) (rhs2 : ℝ) :
    ∃! z : ((Fin 2 → ℝ) × (Fin 3 → ℝ)) × ℝ,
      gaugeSquareKKT (freeMassMatrixRT1 a b c) freeWeakConstraintMatrixRT1
        constantPressureVec3 z =
        ((rhs0 - freeFluxNᵀ.mulVec
            ((rt1MassMatrix a b c).mulVec (rt1FaceLift g)), rhs1), rhs2) := by
  exact referenceRT1_pureNeumann_gauge_exists_unique ha hdet
    ((rhs0 - freeFluxNᵀ.mulVec
      ((rt1MassMatrix a b c).mulVec (rt1FaceLift g)), rhs1), rhs2)

theorem rt2_dirichlet_local_kkt_exists_unique
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (g : Fin 9 → ℝ) (rhs0 : Fin 6 → ℝ) (rhs1 : Fin 6 → ℝ) (rhs2 : ℝ) :
    ∃! z : ((Fin 6 → ℝ) × (Fin 6 → ℝ)) × ℝ,
      gaugeSquareKKT (freeMassMatrixRT2 a b c) freeWeakConstraintMatrixRT2
        constantPressureVec6 z =
        ((rhs0 - freeFluxNRT2ᵀ.mulVec
            ((rt2MassMatrix a b c).mulVec (rt2FaceLift g)), rhs1), rhs2) := by
  exact referenceRT2_pureNeumann_gauge_exists_unique ha hdet
    ((rhs0 - freeFluxNRT2ᵀ.mulVec
      ((rt2MassMatrix a b c).mulVec (rt2FaceLift g)), rhs1), rhs2)

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.rt1_dirichlet_local_kkt_exists_unique
#print axioms HOFVM.PFRTTri.rt2_dirichlet_local_kkt_exists_unique
