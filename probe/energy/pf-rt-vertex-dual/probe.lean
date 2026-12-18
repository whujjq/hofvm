import HOFVM.PFRTVertexDual.CentroidDualPatch

-- Concrete one-primal-cell E2 evidence only.  No general-mesh SPD,
-- inf-sup, approximation, or convergence root theorem is asserted here.
#check HOFVM.PFRTVertexDual.dualCell_signedArea
#check HOFVM.PFRTVertexDual.dualPatch_total_signedArea
#check HOFVM.PFRTVertexDual.dualPatch_sharedFaces_opposite
#check HOFVM.PFRTVertexDual.dualPatch_global_balance
#check HOFVM.PFRTVertexDual.dualPatch_conservative_solution

#print axioms HOFVM.PFRTVertexDual.dualCell_signedArea
#print axioms HOFVM.PFRTVertexDual.dualPatch_total_signedArea
#print axioms HOFVM.PFRTVertexDual.dualPatch_sharedFaces_opposite
#print axioms HOFVM.PFRTVertexDual.dualPatch_global_balance
#print axioms HOFVM.PFRTVertexDual.dualPatch_conservative_solution
