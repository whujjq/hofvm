import Mathlib

-- scratch: pin down Mathlib v4.35 lemma names for anq-1 probe. NOT part of deliverable.

-- sums over Sum type
example (α β : Type) [Fintype α] [Fintype β] (g : α ⊕ β → ℝ) :
    ∑ s, g s = (∑ a, g (Sum.inl a)) + (∑ b, g (Sum.inr b)) := by
  sorry

-- sums over product type
example (α β : Type) [Fintype α] [Fintype β] (g : α × β → ℝ) :
    ∑ s, g s = ∑ a, ∑ b, g (a, b) := by
  sorry

-- ite collapse
example {α : Type} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    ∑ x, (if x = a then f x else 0) = f a := by
  sorry

-- shift sums on Fin / ZMod
example (n : ℕ) [NeZero n] (f : Fin n → ℝ) : ∑ i, f (i - 1) = ∑ i, f i := by
  sorry

example (n : ℕ) [NeZero n] (f : ZMod n → ℝ) : ∑ i, f (i - 1) = ∑ i, f i := by
  sorry

-- intervalIntegral pow
example (a b : ℝ) (k : ℕ) : ∫ t in a..b, t ^ (k : ℕ) = (b ^ (k+1) - a ^ (k+1)) / (k+1) := by
  sorry

-- PosDef helper
example {m : Type} [Fintype m] [DecidableEq m] (W : Matrix m m ℝ) (hW : W.PosDef) (v : m → ℝ)
    (hv : v ≠ 0) : 0 < v ⬝ᵥ (W *ᵥ v) := by
  sorry

-- dotProduct / mulVec transpose lemma
example {m m' : Type} [Fintype m] [Fintype m'] (M : Matrix m m' ℝ) (x : m' → ℝ) (y : m → ℝ) :
    x ⬝ᵥ (Mᵀ *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  sorry

-- Finset.sum over univ as Fintype.sum
example {α : Type} [Fintype α] (f : α → ℝ) : ∑ x, f x = ∑ x ∈ Finset.univ, f x := by
  sorry

-- Fin add one literal
example (n : ℕ) [NeZero n] (i : Fin n) : (i + 1 : Fin n) = ⟨(i.val + 1) % n, by omega⟩ := by
  sorry

-- matrix neg / transpose neg names
example {m m' : Type} [Fintype m] [Fintype m'] (M : Matrix m m' ℝ) :
    (-M)ᵀ = -(Mᵀ) := by
  sorry

example {m m' : Type} [Fintype m] [Fintype m'] (M : Matrix m m' ℝ) (v : m' → ℝ) :
    (-M) *ᵥ v = -(M *ᵥ v) := by
  sorry

example {m m' : Type} [Fintype m] [Fintype m'] (M : Matrix m m' ℝ) (v : m' → ℝ) :
    Mᵀ *ᵥ (-v) = -(Mᵀ *ᵥ v) := by
  sorry

-- PosSemidef
example {m : Type} [Fintype m] [DecidableEq m] (W : Matrix m m ℝ) (hW : W.PosSemidef) (v : m → ℝ) :
    0 ≤ v ⬝ᵥ (W *ᵥ v) := by
  sorry

-- intervalIntegral comp sub
example (f : ℝ → ℝ) (c a b : ℝ) :
    ∫ x in a..b, f (x - c) = ∫ x in (a - c)..(b - c), f x := by
  sorry

-- Fintype.sum_equiv name
example (n : ℕ) [NeZero n] (f : ZMod n → ℝ) : ∑ i, f (i + 1) = ∑ i, f i := by
  sorry

#check @Finset.sum_ite_eq
#check @Fintype.sum_equiv
#check @Equiv.addRight
#check @intervalIntegral.integral_pow
#check @Matrix.PosDef.dotProduct_mulVec_pos
#check @Matrix.dotProduct_mulVec
#check @Matrix.mulVec_transpose
#check @Finset.sum_product
#check @Matrix.mulVec_apply
#check @Matrix.mulVec_sub
#check @Matrix.mulVec_neg
#check @Matrix.neg_mulVec
#check @Matrix.transpose_neg
