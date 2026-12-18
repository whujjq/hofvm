/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceMixedBoundaryData
import HOFVM.PFRTTri.ReferenceWeakConstraintBridge

/-!
# Local weak-Dirichlet boundary load

For the mixed spaces with edge 0 fixed (essential/Neumann) and edges 1,2 free
(weak Dirichlet), this file defines the Dirichlet boundary functional `G_D`
on the free flux tests from reference face-moment rows, and shifts it into the
weak reduced KKT right-hand side.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def weakDirichletLoadRT1 (e : Fin 3) (g : Fin 2 → ℝ) : Fin 8 → ℝ :=
  fun i => ∑ j : Fin 2,
    g j * ((dofMatrix ⟨2 * (e : ℕ) + (j : ℕ), by
      have := e.isLt; have := j.isLt; omega⟩ i : ℚ) : ℝ)

noncomputable def weakDirichletLoadRT2 (e : Fin 3) (g : Fin 3 → ℝ) : Fin 15 → ℝ :=
  fun i => ∑ j : Fin 3,
    g j * ((dofMatrixRT2 ⟨3 * (e : ℕ) + (j : ℕ), by
      have := e.isLt; have := j.isLt; omega⟩ i : ℚ) : ℝ)

noncomputable def weakDirichletLoadMixedRT1 (g1 g2 : Fin 2 → ℝ) : Fin 8 → ℝ :=
  weakDirichletLoadRT1 1 g1 + weakDirichletLoadRT1 2 g2

noncomputable def weakDirichletLoadMixedRT2 (g1 g2 : Fin 3 → ℝ) : Fin 15 → ℝ :=
  weakDirichletLoadRT2 1 g1 + weakDirichletLoadRT2 2 g2

theorem mixed_rt1_weak_dirichlet_neumann_exists_unique (a b c : ℝ)
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (gN : Fin 2 → ℝ) (gD1 gD2 : Fin 2 → ℝ)
    (rhs0 : Fin 6 → ℝ) (rhs1 : Fin 3 → ℝ) :
    ∃! z : (Fin 6 → ℝ) × (Fin 3 → ℝ),
      kktMap (Fᵀ * rt1MassMatrix a b c * F)
          (Fᵀ * weakConstraintMatrixRT1) z =
        ((rhs0 - Fᵀ.mulVec ((rt1MassMatrix a b c).mulVec (edge0FaceLiftRT1 gN))
            - Fᵀ.mulVec (weakDirichletLoadMixedRT1 gD1 gD2), rhs1)) ∧
      ∀ j : Fin 2,
        (dofMatrixRT1R.mulVec (mixedRT1FluxWithData gN z.1))
          ⟨(j : ℕ), by have := j.isLt; omega⟩ = gN j := by
  have hb := mixed_rt1_kkt_weak_exists_unique a b c ha hdet
    ((rhs0 - Fᵀ.mulVec ((rt1MassMatrix a b c).mulVec (edge0FaceLiftRT1 gN))
      - Fᵀ.mulVec (weakDirichletLoadMixedRT1 gD1 gD2), rhs1))
  obtain ⟨z, hz, huniq⟩ := hb
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · intro j
    exact mixedRT1FluxWithData_faceMoment gN z.1 j
  · intro w hw
    exact huniq w hw.1

theorem mixed_rt2_weak_dirichlet_neumann_exists_unique (a b c : ℝ)
    (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (gN : Fin 3 → ℝ) (gD1 gD2 : Fin 3 → ℝ)
    (rhs0 : Fin 12 → ℝ) (rhs1 : Fin 6 → ℝ) :
    ∃! z : (Fin 12 → ℝ) × (Fin 6 → ℝ),
      kktMap (FRT2ᵀ * rt2MassMatrix a b c * FRT2)
          (FRT2ᵀ * weakConstraintMatrixRT2) z =
        ((rhs0 - FRT2ᵀ.mulVec ((rt2MassMatrix a b c).mulVec (edge0FaceLiftRT2 gN))
            - FRT2ᵀ.mulVec (weakDirichletLoadMixedRT2 gD1 gD2), rhs1)) ∧
      ∀ j : Fin 3,
        (dofMatrixRT2R.mulVec (mixedRT2FluxWithData gN z.1))
          ⟨(j : ℕ), by have := j.isLt; omega⟩ = gN j := by
  have hb := mixed_rt2_kkt_weak_exists_unique a b c ha hdet
    ((rhs0 - FRT2ᵀ.mulVec ((rt2MassMatrix a b c).mulVec (edge0FaceLiftRT2 gN))
      - FRT2ᵀ.mulVec (weakDirichletLoadMixedRT2 gD1 gD2), rhs1))
  obtain ⟨z, hz, huniq⟩ := hb
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · intro j
    exact mixedRT2FluxWithData_faceMoment gN z.1 j
  · intro w hw
    exact huniq w hw.1

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.mixed_rt1_weak_dirichlet_neumann_exists_unique
#print axioms HOFVM.PFRTTri.mixed_rt2_weak_dirichlet_neumann_exists_unique
