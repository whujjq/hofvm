/-
Copyright (c) 2026 Jage. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HOFVM.BrambleHilbert
import HOFVM.LineRestriction
import HOFVM.PFRTPolygonMacro.MacroPressureSchur
import HOFVM.PFRTTri.AffinePiolaEnergy
import HOFVM.PFRTTri.AffinePiolaMeasure
import HOFVM.PFRTTri.KktAlgebra
import HOFVM.PFRTTri.ReferenceActualNorms
import HOFVM.PFRTTri.ReferenceAffineChange
import HOFVM.PFRTTri.ReferenceAffineDerivative
import HOFVM.PFRTTri.ReferenceAffinePullback
import HOFVM.PFRTTri.ReferenceBetaIntegral
import HOFVM.PFRTTri.ReferenceEdgeIntegral
import HOFVM.PFRTTri.ReferenceEnergyMeasure
import HOFVM.PFRTTri.ReferenceEvalIntegral
import HOFVM.PFRTTri.ReferenceIntegralCast
import HOFVM.PFRTTri.ReferenceLebesgueTriangle
import HOFVM.PFRTTri.ReferenceMixedConvergenceInterface
import HOFVM.PFRTTri.ReferenceMonomialMass
import HOFVM.PFRTTri.ReferenceMonomialMass3
import HOFVM.PFRTTri.ReferenceMonomialMass3Bridge
import HOFVM.PFRTTri.ReferencePiolaAlgebra
import HOFVM.PFRTTri.ReferencePiolaDivergence
import HOFVM.PFRTTri.ReferencePiolaWeakDivergence
import HOFVM.PFRTTri.ReferenceRT1
import HOFVM.PFRTTri.ReferenceRT1DOF
import HOFVM.PFRTTri.ReferenceRT1Integrals
import HOFVM.PFRTTri.ReferenceRT1Mass
import HOFVM.PFRTTri.ReferenceRT1Taylor
import HOFVM.PFRTTri.ReferenceRT2
import HOFVM.PFRTTri.ReferenceRT2DOF
import HOFVM.PFRTTri.ReferenceRT2Energy
import HOFVM.PFRTTri.ReferenceRT2EnergyMeasure
import HOFVM.PFRTTri.ReferenceRT2Moments
import HOFVM.PFRTTri.ReferenceRT2Reproduction
import HOFVM.PFRTTri.ReferenceRT2Taylor
import HOFVM.PFRTTri.ReferenceReproduction
import HOFVM.PFRTTri.ReferenceReproductionNorms
import HOFVM.PFRTTri.ReferenceTaylorTriangle
import HOFVM.PFRTTri.ReferenceTensorEnergy
import HOFVM.PFRTTri.ReferenceTriangleIntegral
import HOFVM.PFRTTri.ReferenceTriangleVolume
import HOFVM.PFRTTri.ScalarMonomialEnergy
import HOFVM.Taylor
import HOFVM.TaylorGeneric

/-!
# Draft import boundary for `pf-rt-polygon-macro` direct convergence

**Draft only (2026-12-19).**  This file selects the 44 existing HOFVM modules
that the direct convergence proof is expected to need.  It contains no
convergence theorem and no `sorry`; it is a compilable import boundary so the
proof can be developed without dragging in the 125-module legacy closure.

The proposed new modules are under `HOFVM/PFRTPolygonMacro/`:

* `MacroMesh.lean` -- finite polygon macro mesh, incidence, admissibility, h_n;
* `MacroSpaces.lean` -- P_r(K), auxiliary RT_r, T, B_macro, f_macro, W;
* `MacroErrorEquation.lean` -- actual KKT error equation and residuals;
* `MacroStability.lean` -- uniform Schur/inf-sup or energy coercivity (main open step);
* `MacroApproximation.lean` -- macro pressure and auxiliary RT approximation;
* `MacroConsistency.lean` -- weak-divergence/load residual bounds;
* `MacroConvergence.lean` -- root R1 (h^r) and R2 (pressure L2 h^{r+1}, duality).

See `research/lean/pf-rt-polygon-macro-convergence-draft-2026-12-19.md` for the
root statement draft and the keep/drop rationale.  The 125 dropped modules are
listed in `research/lean/pf-rt-polygon-macro-convergence-keep-2026-12-19.json`;
they are not deleted and nothing in this file imports them.
-/

namespace HOFVM.PFRTPolygonMacro.ConvergenceDraft

-- Draft only: root definitions/theorems are not stated here yet.
-- No `sorry`, `axiom`, or placeholder is introduced by this import boundary.

end HOFVM.PFRTPolygonMacro.ConvergenceDraft
