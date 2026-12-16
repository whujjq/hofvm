/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.PFRTTri.ReferenceRT2
import HOFVM.PFRTTri.ReferenceMonomialMass3

/-!
# Reference `r=2` constant-tensor vector energy

The two component coefficient vectors of a reference `RT_2` flux are embedded
in the ten-dimensional scalar monomial space of degree at most three.  Using
the explicit degree-3 scalar Gram factorization, this file proves positivity of
the constant-tensor energy

`a <q_x,q_x> + b (<q_x,q_y> + <q_y,q_x>) + c <q_y,q_y>`

for `a>0`, `a*c-b²>0`, and a nonzero `RT_2` coefficient vector.  The explicit
15×15 mass matrix and its `QuadPosDef` statement are the next layer.
-/

namespace HOFVM.PFRTTri

open Matrix
open scoped BigOperators

noncomputable def rt2XVec (c : Fin 15 → ℝ) : Fin 10 → ℝ :=
  ![c 0, c 1, c 2, c 3, c 4, c 5, c 12, c 13, c 14, 0]

noncomputable def rt2YVec (c : Fin 15 → ℝ) : Fin 10 → ℝ :=
  ![c 6, c 7, c 8, c 9, c 10, c 11, 0, c 12, c 13, c 14]

noncomputable def rt2Energy (a b c : ℝ) (v : Fin 15 → ℝ) : ℝ :=
  a * dotProduct (rt2XVec v) (monomialMassMatrix3.mulVec (rt2XVec v))
    + b * (dotProduct (rt2XVec v) (monomialMassMatrix3.mulVec (rt2YVec v))
        + dotProduct (rt2YVec v) (monomialMassMatrix3.mulVec (rt2XVec v)))
    + c * dotProduct (rt2YVec v) (monomialMassMatrix3.mulVec (rt2YVec v))

lemma quadForm3_cross (u v : Fin 10 → ℝ) :
    dotProduct u (monomialMassMatrix3.mulVec v) =
      ∑ i : Fin 10,
        monoScalar3D i * (monoScalar3Lᵀ.mulVec u i) *
          (monoScalar3Lᵀ.mulVec v i) := by
  have hW : monomialMassMatrix3.mulVec v =
      monoScalar3L.mulVec
        ((Matrix.diagonal monoScalar3D).mulVec (monoScalar3Lᵀ.mulVec v)) := by
    rw [monoScalar3_decomp]
    change ((monoScalar3L * Matrix.diagonal monoScalar3D) * monoScalar3Lᵀ).mulVec v =
      monoScalar3L.mulVec
        ((Matrix.diagonal monoScalar3D).mulVec (monoScalar3Lᵀ.mulVec v))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hW, Matrix.dotProduct_mulVec]
  have hvec : u ᵥ* monoScalar3L = monoScalar3Lᵀ.mulVec u := by
    simpa using (Matrix.vecMul_transpose monoScalar3Lᵀ u)
  rw [hvec]
  simp [Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum, mul_assoc,
    mul_left_comm, mul_comm]

lemma rt2_component_zero {c : Fin 15 → ℝ} (hx : rt2XVec c = 0)
    (hy : rt2YVec c = 0) : c = 0 := by
  ext i
  fin_cases i <;> simp_all [rt2XVec, rt2YVec]

private lemma sum_add_sum_eq {α : Type*} [Fintype α] (f g : α → ℝ) :
    (∑ i, f i) + (∑ i, g i) = ∑ i, (f i + g i) := by
  simpa using (Finset.sum_add_distrib (s := Finset.univ) (f := f) (g := g)).symm

theorem rt2Energy_pos {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    {v : Fin 15 → ℝ} (hv : v ≠ 0) :
    0 < rt2Energy a b c v := by
  let u : Fin 10 → ℝ := rt2XVec v
  let w : Fin 10 → ℝ := rt2YVec v
  let y : Fin 10 → ℝ := monoScalar3Lᵀ.mulVec u
  let z : Fin 10 → ℝ := monoScalar3Lᵀ.mulVec w
  have hcross : ∀ r s : Fin 10 → ℝ,
      dotProduct r (monomialMassMatrix3.mulVec s) =
        ∑ i : Fin 10, monoScalar3D i *
          (monoScalar3Lᵀ.mulVec r i) * (monoScalar3Lᵀ.mulVec s i) :=
    quadForm3_cross
  have henergy : rt2Energy a b c v =
      ∑ i : Fin 10, monoScalar3D i *
        (a * (y i) ^ 2 + b * (y i * z i + z i * y i) + c * (z i) ^ 2) := by
    have hE : rt2Energy a b c v =
        a * dotProduct u (monomialMassMatrix3.mulVec u)
          + b * (dotProduct u (monomialMassMatrix3.mulVec w)
              + dotProduct w (monomialMassMatrix3.mulVec u))
          + c * dotProduct w (monomialMassMatrix3.mulVec w) := by
      simp [rt2Energy, u, w]
    rw [hE, hcross u u, hcross u w, hcross w u, hcross w w]
    simp only [y, z, Finset.mul_sum, mul_add]
    repeat rw [sum_add_sum_eq]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hyz : ∃ i : Fin 10, y i ≠ 0 ∨ z i ≠ 0 := by
    by_contra h
    push_neg at h
    have hx0 : u = 0 := by
      have hleft : monoScalar3Linvᵀ * monoScalar3Lᵀ = 1 := by
        rw [← Matrix.transpose_mul, monoScalar3L_mul_linv]
        simp
      have hu : monoScalar3Lᵀ.mulVec u = 0 := by
        funext i
        exact (h i).1
      apply_fun (fun t => monoScalar3Linvᵀ.mulVec t) at hu
      simpa [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec] using hu
    have hw0 : w = 0 := by
      have hleft : monoScalar3Linvᵀ * monoScalar3Lᵀ = 1 := by
        rw [← Matrix.transpose_mul, monoScalar3L_mul_linv]
        simp
      have hw : monoScalar3Lᵀ.mulVec w = 0 := by
        funext i
        exact (h i).2
      apply_fun (fun t => monoScalar3Linvᵀ.mulVec t) at hw
      simpa [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec] using hw
    have hx' : rt2XVec v = 0 := by simpa [u] using hx0
    have hy' : rt2YVec v = 0 := by simpa [w] using hw0
    exact hv (rt2_component_zero hx' hy')
  obtain ⟨i, hi⟩ := hyz
  have hquad_pos : ∀ p q : ℝ, p ≠ 0 ∨ q ≠ 0 →
      0 < a * p ^ 2 + b * (p * q + q * p) + c * q ^ 2 := by
    intro p q hpq
    have hform : a * p ^ 2 + b * (p * q + q * p) + c * q ^ 2 =
        a * (p + (b / a) * q) ^ 2 + ((a * c - b ^ 2) / a) * q ^ 2 := by
      field_simp [ne_of_gt ha]
      ring
    by_cases hq0 : q = 0
    · have hp : p ≠ 0 := by
        rcases hpq with hp | hp
        · exact hp
        · exact (hp hq0).elim
      have hsq : 0 < p ^ 2 := sq_pos_of_ne_zero hp
      have hfirst : 0 < a * (p + (b / a) * q) ^ 2 := by
        simpa [hq0] using mul_pos ha hsq
      have hsecond : 0 ≤ ((a * c - b ^ 2) / a) * q ^ 2 := by
        simp [hq0]
      have hpos : 0 < a * (p + (b / a) * q) ^ 2
          + ((a * c - b ^ 2) / a) * q ^ 2 := by linarith
      rw [hform]
      exact hpos
    · have hsq : 0 < q ^ 2 := sq_pos_of_ne_zero hq0
      have hcoef : 0 < (a * c - b ^ 2) / a := div_pos hdet ha
      have hsecond : 0 < ((a * c - b ^ 2) / a) * q ^ 2 := mul_pos hcoef hsq
      have hfirst : 0 ≤ a * (p + (b / a) * q) ^ 2 :=
        mul_nonneg (le_of_lt ha) (sq_nonneg _)
      have hpos : 0 < a * (p + (b / a) * q) ^ 2
          + ((a * c - b ^ 2) / a) * q ^ 2 := by linarith
      rw [hform]
      exact hpos
  have hterm : 0 < a * (y i) ^ 2 + b * (y i * z i + z i * y i) + c * (z i) ^ 2 :=
    hquad_pos (y i) (z i) hi
  have hsum : 0 < ∑ j : Fin 10, monoScalar3D j *
      (a * (y j) ^ 2 + b * (y j * z j + z j * y j) + c * (z j) ^ 2) := by
    apply Finset.sum_pos'
    · intro j _
      by_cases hzero : y j = 0 ∧ z j = 0
      · simp [hzero.1, hzero.2]
      · have hp : y j ≠ 0 ∨ z j ≠ 0 := by
          by_contra h
          push_neg at h
          exact hzero ⟨h.1, h.2⟩
        exact mul_nonneg (le_of_lt (monoScalar3D_pos j))
          (le_of_lt (hquad_pos (y j) (z j) hp))
    · exact ⟨i, Finset.mem_univ i, mul_pos (monoScalar3D_pos i) hterm⟩
  rw [henergy]
  exact hsum
noncomputable def rt2XMap : Matrix (Fin 10) (Fin 15) ℝ :=
  !![
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
  ]

noncomputable def rt2YMap : Matrix (Fin 10) (Fin 15) ℝ :=
  !![
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1
  ]

lemma rt2XMap_mulVec (v : Fin 15 → ℝ) :
    rt2XMap.mulVec v = rt2XVec v := by
  ext i
  fin_cases i <;>
    simp [rt2XMap, rt2XVec, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ]

lemma rt2YMap_mulVec (v : Fin 15 → ℝ) :
    rt2YMap.mulVec v = rt2YVec v := by
  ext i
  fin_cases i <;>
    simp [rt2YMap, rt2YVec, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ]

lemma dotProduct_transpose_mulVec {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (w : Fin m → ℝ) :
    dotProduct v (Aᵀ.mulVec w) = dotProduct (A.mulVec v) w := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

noncomputable def rt2MassMatrix (a b c : ℝ) : Matrix (Fin 15) (Fin 15) ℝ :=
  a • (rt2XMapᵀ * monomialMassMatrix3 * rt2XMap)
    + b • (rt2XMapᵀ * monomialMassMatrix3 * rt2YMap
        + rt2YMapᵀ * monomialMassMatrix3 * rt2XMap)
    + c • (rt2YMapᵀ * monomialMassMatrix3 * rt2YMap)

lemma monomial_mass_dotProduct_mul
    (A B : Matrix (Fin 10) (Fin 15) ℝ) (v : Fin 15 → ℝ) :
    dotProduct v (((Aᵀ * monomialMassMatrix3) * B).mulVec v) =
      dotProduct (A.mulVec v) (monomialMassMatrix3.mulVec (B.mulVec v)) := by
  calc
    dotProduct v (((Aᵀ * monomialMassMatrix3) * B).mulVec v)
        = dotProduct v ((Aᵀ * monomialMassMatrix3).mulVec (B.mulVec v)) := by
          rw [← Matrix.mulVec_mulVec]
    _ = dotProduct v (Aᵀ.mulVec (monomialMassMatrix3.mulVec (B.mulVec v))) := by
          rw [← Matrix.mulVec_mulVec]
    _ = dotProduct (A.mulVec v) (monomialMassMatrix3.mulVec (B.mulVec v)) := by
          rw [dotProduct_transpose_mulVec]

lemma rt2MassMatrix_dotProduct (a b c : ℝ) (v : Fin 15 → ℝ) :
    dotProduct v ((rt2MassMatrix a b c).mulVec v) = rt2Energy a b c v := by
  have hXX := monomial_mass_dotProduct_mul rt2XMap rt2XMap v
  have hXY := monomial_mass_dotProduct_mul rt2XMap rt2YMap v
  have hYX := monomial_mass_dotProduct_mul rt2YMap rt2XMap v
  have hYY := monomial_mass_dotProduct_mul rt2YMap rt2YMap v
  simp only [rt2MassMatrix, rt2Energy, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hXX, hXY, hYX, hYY, rt2XMap_mulVec, rt2YMap_mulVec]

lemma rt2MassMatrix_symm (a b c : ℝ) :
    (rt2MassMatrix a b c)ᵀ = rt2MassMatrix a b c := by
  simp [rt2MassMatrix, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.mul_assoc, monoScalar3_symm, add_comm,
    add_left_comm, add_assoc]

theorem rt2MassMatrix_quadPosDef {a b c : ℝ} (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    QuadPosDef (rt2MassMatrix a b c) := by
  refine ⟨rt2MassMatrix_symm a b c, ?_⟩
  intro v hv
  rw [rt2MassMatrix_dotProduct]
  exact rt2Energy_pos ha hdet hv

theorem rt2MassMatrix_scale (s a b c : ℝ) :
    s • rt2MassMatrix a b c = rt2MassMatrix (s * a) (s * b) (s * c) := by
  simp [rt2MassMatrix, smul_add, smul_smul, add_assoc, add_left_comm, add_comm]

end HOFVM.PFRTTri

-- 红灯断言：应仅标准三公理（propext, Classical.choice, Quot.sound），无 sorryAx
#print axioms HOFVM.PFRTTri.rt2Energy_pos
#print axioms HOFVM.PFRTTri.rt2MassMatrix_quadPosDef
