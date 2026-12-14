import Mathlib

open scoped Matrix

-- scratch 2: prove the helper lemmas and probe remaining names

-- A. sum over Sum type
lemma sum_sum_type' {α β : Type} [Fintype α] [Fintype β] (g : α ⊕ β → ℝ) :
    ∑ s, g s = (∑ a, g (Sum.inl a)) + (∑ b, g (Sum.inr b)) := by
  exact Fintype.sum_sum_type g

-- B. sum over product type
lemma sum_prod_type' {α β : Type} [Fintype α] [Fintype β] (g : α × β → ℝ) :
    ∑ s, g s = ∑ a, ∑ b, g (a, b) := by
  exact Fintype.sum_prod_type g

-- C. ite collapse (test-on-right form)
lemma sum_ite' {α : Type} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    ∑ x, (if x = a then f x else 0) = f a := by
  have h : (fun x : α => (if x = a then f x else 0)) = fun x => (if a = x then f x else 0) := by
    funext x; by_cases hx : x = a <;> simp [hx]
  rw [h, Finset.sum_ite_eq]
  simp

-- D. shift sums on ZMod
lemma sum_shift {n : ℕ} [NeZero n] (f : ZMod n → ℝ) : ∑ i, f (i - 1) = ∑ i, f i := by
  refine Fintype.sum_equiv (Equiv.addRight (-1 : ZMod n)) (fun i => f (i - 1)) f ?_
  intro x
  simp [sub_eq_add_neg]

-- E. Fin induction lemma candidates
example (n : ℕ) (P : Fin (n+1) → Prop) (h0 : P 0) (hs : ∀ i : Fin n, P i.castSucc → P i.succ) :
    ∀ i, P i := Fin.induction h0 hs

example (n : ℕ) [NeZero n] (i : Fin n) : (i.castSucc : Fin (n+1)) + 1 = i.succ := by
  sorry

example (n : ℕ) (i : Fin (n+1)) : i + 1 = i := by
  sorry

-- F. intervalIntegral names
example (a b c : ℝ) : ∫ x in a..b, c = (b - a) * c := by
  sorry

example (f g : ℝ → ℝ) (a b : ℝ) (hf : Continuous f) (hg : Continuous g) :
    ∫ x in a..b, f x + g x = (∫ x in a..b, f x) + ∫ x in a..b, g x := by
  sorry

example (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) (hf : Continuous f) :
    ∫ x in a..b, c * f x = c * ∫ x in a..b, f x := by
  sorry

-- G. matrix names
example {m : Type} [Fintype m] (x y : m → ℝ) : x ⬝ᵥ y = y ⬝ᵥ x := by
  sorry

example {m m' : Type} [Fintype m] [Fintype m'] (M : Matrix m m' ℝ) (x : m' → ℝ) (y : m → ℝ) :
    y ⬝ᵥ (Mᵀ *ᵥ x) = (M *ᵥ y) ⬝ᵥ x := by
  sorry

-- H. PosDef kernel step
example {m : Type} [Fintype m] [DecidableEq m] (W : Matrix m m ℝ) (hW : W.PosDef)
    (g : m → ℝ) (hg : g ⬝ᵥ (W *ᵥ g) = 0) : g = 0 := by
  sorry

#check @Finset.sum_ite_eq'
#check @Fin.add_sub_cancel
#check @Fin.sub_add_cancel
#check @Fin.castSucc_add_one
#check @Fin.succ_eq_add_one
#check @intervalIntegral.integral_const
#check @intervalIntegral.integral_add
#check @intervalIntegral.integral_mul_left
#check @intervalIntegral.integral_const_mul
#check @Matrix.dotProduct_comm
#check @Finset.sum_mul
#check @Finset.mul_sum
#check @Matrix.vecMul
#check @Matrix.dotProduct
#check @Matrix.mulVec_mulVec
#check @Matrix.sub_mulVec
#check @Matrix.mulVec_add
