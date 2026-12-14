import Mathlib

open scoped Matrix

-- inverse / Invertible
#check @Matrix.invOf_mulVec_cancel
#check @Matrix.mulVec_invOf_mulVec_cancel
#check @Matrix.mul_invOf_mulVec_cancel
#check @Matrix.invOf_mul_self
#check @Matrix.mulVec_mulVec
#check @Matrix.mulVec_add
#check @Matrix.mulVec_smul
#check @Matrix.mulVec_zero

-- sums
#check @Fintype.sum_prod_type
#check @Finset.sum_ite_eq
#check @Finset.sum_ite_eq'
#check @Finset.sum_product'
#check @Finset.sum_comm

-- dotProduct
#check @dotProduct_add
#check @dotProduct_smul
#check @Matrix.dotProduct_mulVec
#check @Matrix.dotProduct_mulVec_transpose
#check @Matrix.mulVec_transpose
#check @dotProduct_comm

-- positivity
#check @Matrix.PosSemidef.dotProduct_nonneg
#check @Matrix.PosDef.dotProduct_mulVec_pos
#check @Matrix.PosDef.dotProduct_eq_zero
#check @Matrix.PosSemidef.dotProduct_pos_iff
#check @Matrix.PosDef.dotProduct_pos

-- sum of nonneg terms
#check @Finset.sum_eq_zero
#check @Finset.sum_eq_zero_iff_of_nonneg

-- basis expansion helpers
#check @Pi.single
#check @Finset.sum_apply
#check @Matrix.mulVec_apply
#check @Matrix.transpose_apply
