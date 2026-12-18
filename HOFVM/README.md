# Current HOFVM Lean library (parameter-free tools only)

This directory is the **current** Lean library root (`lake build HOFVM`).
It contains only parameter-free generic mathematical tools that are useful
for constructing and proving new parameter-free finite-volume/FVE schemes.

## Separation from the archived tree

- The former 67-module LS-recovery + penalty-SIPG proof tree (including its
  penalty parameters `ηs`, `η0`, `hbig`, `hηle`, and the conditional roots
  `fvm_end_to_end_energy*`, `l2_end_to_end_k3/k4`,
  `hofvm_energy_convergence`) is archived at
  `archive/lean-penalty-sipg/` and is **not** built or imported here.
- The legacy `CMath/` tree is archived at `archive/lean-legacy/`.
- Do not import anything from those archives into this library.

## Modules currently included

| Module | Contents / role |
|---|---|
| `EnergyInfSup` | Abstract Strang template: `Approximates`, `InfSup`, `DualConsistent`, `ErrorEquation`; `energy_error_of_infsup`. No symmetry/coercivity/linearity-preservation assumption; all analytic inputs are explicit binders. |
| `CoerciveInfSup` | `Coercive a_h α`; `infSup_of_coercive`; `energy_error_of_coercive`. |
| `P2Energy` | `k=2` specializations of the abstract error template. |
| `BoundaryFace` | Abstract boundary-face / interior-antisymmetry model; `conservation_telescoping` with boundary sum. |
| `GlobalConsistency` | Global residual pairing identity with boundary terms; cell-average difference bound. |
| `EnergyGram` | Symmetry and positive-definiteness template for energy Gram forms. |
| `MomentCancellation` | Polynomial shift/moment cancellation identities (useful if a new format chooses moments). |
| `Recovery` | Generic least-squares recovery algebra. |
| `Lagrange1D` | 1D Lagrange/dual-basis machinery. |
| `RecoverySpectral` | Uniform spectral bound template for stable polynomial recovery; moment remainder bridge. |
| `PkReconstruction` | Polynomial reconstruction basis/unisolvence helpers. |
| `Taylor`, `LineRestriction`, `TaylorGeneric`, `BrambleHilbert` | Taylor remainder and Bramble–Hilbert-style approximation tools. |
| `GaussQuadrature` | Exact three-point Gauss–Legendre quadrature for degree ≤ 5 on [-1,1]. |
| `PFRTTri/KktAlgebra` | **P0 algebra (2026-12-16):** symmetric PD `W` + injective `B` ⇒ `A=BᵀW⁻¹B` symmetric PD; KKT map kernel zero. `W` PD and `B` injectivity are still explicit future obligations, not discharged geometry. |
| `PFRTTri/KktBijective` | **P0 finite-dimensional KKT bijectivity (2026-12-16):** SPD `W` and injective `B` give a bijective abstract KKT map and thus a unique solution for every right-hand side. Concrete global/boundary/gauge matrices remain open. |
| `PFRTTri/ReferenceRT1` | **P1a algebra (2026-12-16):** reference `RT_1=(P_1)^2+xH_1` scaled monomial basis, divergence linear map, explicit surjectivity onto `P_1`; DOF unisolvence and local `W` SPD are still next obligations. |
| `PFRTTri/ReferenceRT1DOF` | **P1b partial (2026-12-16):** explicit exact 8×8 reference DOF matrix and left inverse; matrix unit proven by kernel-checked arithmetic (no `native_decide`). Link to symbolic face/cell moment functionals and local `W` SPD are next. |
| `PFRTTri/ReferenceRT1Mass` | **P1b partial (2026-12-16):** explicit reference `RT_1` mass matrix for `Λ=I`, rational `L D Lᵀ` certificate, SPD proof (`massMatrixRT1_quadPosDef`); symbolic functional/integral link and general coefficient `W` are next. |
| `PFRTTri/ReferenceRT1Integrals` | **P1b integral/matrix link and reference unisolvence (2026-12-16):** symbolic reference moment functionals equal `dofMatrix`/`massMatrixRT1`, and the standard reference moments are injective on `RT_1` coefficient vectors. Measure-theoretic integral identity, Piola/geometry and P2–P5 remain. |
| `PFRTTri/ReferenceMonomialMass` | **P2 energy ingredient (2026-12-16):** explicit 6×6 reference mass matrix for `{1,x,y,x²,xy,y²}` with rational `L D Lᵀ` certificate and `monomialMassMatrix_quadPosDef`; general tensor/affine `W_K` still open. |
| `PFRTTri/ReferenceMonomialMass3` | **r=2 scalar Gram ingredient (2026-12-16):** explicit size-10 reference mass matrix for all scalar monomials degree ≤3, rational `L D Lᵀ` certificate and SPD proof. |
| `PFRTTri/ReferenceRT2Energy` | **r=2 constant-tensor mass matrix (2026-12-16):** explicit 15×15 `rt2MassMatrix`, equality of its quadratic form with the component energy, and `rt2MassMatrix_quadPosDef` for `a>0, ac-b²>0`. DOF/unisolvence, Piola and global assembly remain open. |
| `PFRTTri/ReferenceRT2KKT` | **r=2 reference local mixed KKT (2026-12-16):** real 15×6 constraint matrix full column rank and bijectivity of the local r=2 KKT map for `a>0, ac-b²>0`. r=2 DOF/unisolvence, Piola and global assembly remain open. |
| `PFRTTri/AffinePiolaRT2` | **r=2 affine-Piola local KKT (2026-12-16):** physical r=2 mass matrix from transformed SPD tensor entries is SPD and its local KKT map with the reference r=2 constraint matrix is bijective. Constraint transform, DOF/unisolvence and global assembly remain open. |
| `PFRTTri/ReferenceRT2DOF` | **r=2 DOF matrix (2026-12-16):** explicit 15×15 reference moment/DOF matrix and explicit left inverse, with invertibility proved. The entry-by-entry link to symbolic face/interior moment functionals and r=2 unisolvence remain open. |
| `PFRTTri/ReferenceRT2Moments` | **r=2 symbolic moments and unisolvence (2026-12-16):** r=2 face/interior moment functionals, equality with the explicit DOF matrix, injectivity of the moment map, and `basisLinRT2_injective`. Analytic moment-integral link and global/P3–P5 remain open. |
| `PFRTTri/ReferenceRT2AnalyticMoments` | **r=2 analytic face/interior moments (2026-12-16):** Mathlib 1D/iterated integral identifications of the r=2 face `L0,L1,L2` and interior `1,x,y` weights on monomials. Arbitrary polynomial eval face moments, Piola and global assembly remain open. |
| `PFRTTri/ReferenceRT2PolynomialEdge` | **r=2 polynomial face moments (2026-12-16):** lifts diagonal, bottom and left edge monomial identities to all real reference polynomials via monomial expansion and finite-sum integration. Interior polynomial eval moments and Piola remain open. |
| `PFRTTri/ReferenceRT2PolynomialInterior` | **r=2 polynomial interior moments (2026-12-16):** lifts the interior `1,x,y` monomial identities to all real reference polynomials via `triIntegralR`, `X0`/`X1` multiplication and iterated eval integrals. Piola and global assembly remain open. |
| `PFRTTri/TwoCellRT2` | **r=2 two-cell product energy (2026-12-16):** positive product-cell flux energy for two reference r=2 cells with the actual constant-tensor mass matrix. Shared constraints/global assembly remain open. |
| `PFRTTri/ReferenceRT1PolynomialAnalytic` | **r=1 polynomial moment analytic realization (2026-12-16):** transports the r=2 polynomial-level identities and proves `faceMoment_cast_eq_actual` and `interiorMoment_cast_eq_actual` for whole vector-polynomial moments. Full 2D measure/Fubini, Piola and global assembly remain open. |
| `PFRTTri/ReferenceRT2Conservation` | **r=2 reference local/two-cell conservation (2026-12-16):** basis and arbitrary-coefficient local flux balance plus two-cell shared diagonal-face balance. Real mesh incidence, Piola, boundary/gauge and P3–P5 remain open. |
| `PFRTTri/TwoCellRT2KKT` | **r=2 two-cell full shared-moment KKT (2026-12-16):** two reference RT_2 cells sharing L0/L1/L2 diagonal moments; zero kernel, injectivity and finite-dimensional bijectivity. Real mesh incidence, Piola and boundary remain open. |
| `PFRTTri/ReferenceRT2PolynomialMoments` | **r=2 whole face/interior moment package (2026-12-16):** `faceMomentRT2_cast_eq_actual` and `interiorMomentRT2_cast_eq_actual` for vector polynomials. Mathlib 2D Lebesgue/Fubini, Piola and global assembly remain open. |
| `PFRTTri/ReferenceRT2Reproduction` | **r=2 exact reproduction (2026-12-16):** unique RT_2 coefficient vector for each P2 vector field and surjectivity of reference RT_2 divergence onto P2. No global error estimate or convergence theorem yet. |
| `PFRTTri/FinitePatchConservation` | **finite-patch conservation (2026-12-17):** abstract finite cells with an involution pairing internal face slots and opposite paired fluxes; includes a real-valued version and a measure-level r=2 conservation statement. Still not a geometric mesh incidence. |
| `PFRTTri/ReferenceLebesgueTriangle` | **2D Lebesgue bridge (2026-12-17):** for every scalar real polynomial, the two-dimensional Lebesgue integral over the reference triangle equals the iterated interval integral and `triIntegralR`. This closes the scalar polynomial measure bridge. |
| `PFRTTri/ReferenceMeasureConservation` | **measure-level local conservation (2026-12-17):** r=1/r=2 reference-cell divergence integrals as two-dimensional Lebesgue integrals equal sums of actual face moments. No global mesh or Piola bridge yet. |
| `PFRTTri/ReferenceEnergyMeasure` | **measure-level reference energy (2026-12-17):** the constant-tensor r=1 reference energy equals the actual 2D Lebesgue integral of the associated quadratic polynomial over the reference triangle. Piola/variable-coefficient/global assembly remain open. |
| `PFRTTri/ReferenceAffineChange` | **affine change of variables (2026-12-17):** `referenceTriangleSetFin` and `affine_change_of_variables`; an invertible affine map changes the 2D Lebesgue integral by `|det J|`. Concrete Piola physical energy and global assembly remain open. |
| `PFRTTri/AffinePiolaMeasure` | **r=1 affine-Piola physical energy bridge (2026-12-17):** `affinePiolaEnergy_eq_physical_integral` identifies the constant-tensor reference energy with the actual 2D Lebesgue integral of the Piola-transformed density over the image triangle. Pressure/divergence constraints, r=2, variable coefficients and global assembly remain open. |
| `PFRTTri/ReferenceMeasureMoments` | **measure-level interior moments (2026-12-17):** `interiorMoment_volume_eval`, r=1/r=2 interior moment functionals as 2D Lebesgue integrals of polynomial times the `1,x,y` tests. |
| `PFRTTri/ReferenceMonomialMass3Bridge` | **degree-3 scalar Gram bridge (2026-12-17):** the symbolic Gram matrix of the ten degree≤3 scalar monomials equals the explicit SPD-certified `monomialMassMatrix3`. |
| `PFRTTri/ReferenceRT2EnergyMeasure` | **r=2 measure-level reference energy (2026-12-17):** `rt2Energy_eq_fin_integral` identifies the constant-tensor r=2 energy with the 2D Lebesgue integral of its cubic-component quadratic expression. Affine-Piola physical energy and global assembly remain open. |
| `PFRTTri/AffinePiolaRT2Measure` | **r=2 affine-Piola physical energy bridge (2026-12-17):** image-triangle Lebesgue integral representation, equality with the explicit Piola mass quadratic form, and positivity. Pressure/divergence constraints, variable coefficients, boundary/gauge and global assembly remain open. |
| `PFRTTri/ReferenceActualNorms` | **reference L2 norm positivity (2026-12-17):** actual two-dimensional L2 square integrals of nonzero RT_1/RT_2 coefficient fields and nonzero degree≤2/3 scalar polynomials are positive. No error estimate or convergence theorem yet. |
| `PFRTTri/FinitePatchEnergy` | **finite-patch affine-Piola energy (2026-12-17):** mass-matrix and actual physical-Lebesgue energies over any finite cell collection are positive if some local flux vector is nonzero. Global constraints, boundary/gauge and convergence remain open. |
| `PFRTTri/ReferenceReproductionNorms` | **actual L2 reproduction exactness (2026-12-17):** real P1/P2 vector fields and P1/P2 pressures are reproduced with zero actual 2D L2 error. Error-order estimates and convergence remain open. |
| `PFRTTri/ReferenceAffinePullback` | **affine pressure pullback (2026-12-17):** `affinePullback` and `eval_affinePullback` give the scalar polynomial substitution `p(v+Jx)` and its evaluation. Weak-divergence/constraint transform and global assembly remain open. |
| `PFRTTri/ReferenceAffineDerivative` | **affine pullback chain rule (2026-12-17):** `pderiv_affinePullback` gives the polynomial derivative chain rule under `p ↦ p ∘ (v+J·)`. |
| `PFRTTri/ReferencePiolaDivergence` | **Piola divergence pullback (2026-12-17):** `affinePullback_divVec` identifies the pulled-back divergence under the affine Piola transformation using the polynomial chain rule and matrix adjugate/trace identities. |
| `PFRTTri/ReferencePiolaWeakDivergence` | **Piola weak divergence (2026-12-17):** single-cell and finite-patch weak-divergence pairings, plus pointwise evaluation formulas for the constructed Piola flux and pressure fields. |
| `PFRTTri/ReferenceWeakNeumannKernel` | **weak RT1 divergence kernel (2026-12-17):** with zero face moments, the free weak-divergence constraint has kernel exactly the constant-pressure line and the free flux mass matrix is SPD. |
| `PFRTTri/ReferencePureNeumannGauge` | **reference pure-Neumann gauge (2026-12-17):** for r=1/r=2 the square gauge-augmented KKT system is bijective and uniquely solvable for every right-hand side. |
| `PFRTTri/ReferenceWeakNeumannKernelRT2` | **RT2 weak divergence kernel (2026-12-17):** with zero face moments, the free weak-divergence constraint has the constant-pressure kernel and the free interior flux mass matrix is SPD. |
| `PFRTTri/ReferenceAffineTaylorApprox` | **affine-image P1/P2 Taylor approximation (2026-12-17):** actual-L2 error bounds for the physical first/second-order Taylor pressures transported by `piolaPressure`. |
| `PFRTTri/ReferenceMatrixNorm` | **2×2 matrix norm estimate (2026-12-17):** a Frobenius-norm-squared bound for the squared Euclidean norm of a 2×2 matrix-vector product. |
| `PFRTTri/ReferenceAffineRT1Taylor` | **affine-image RT1 flux Taylor approximation (2026-12-17):** actual-L2 physical error bounds for the Piola-transformed RT1 Taylor field, plus a simplified metric-factor form. |
| `PFRTTri/ReferenceAffineRT2Taylor` | **affine-image RT2 flux Taylor approximation (2026-12-17):** corresponding second-order actual-L2 physical error bounds and simplified factor form. |
| `PFRTTri/ReferenceFinitePatchTaylor` | **finite-patch Taylor error sums (2026-12-17):** local affine RT1/RT2 flux and P1/P2 pressure Taylor L2 bounds sum over any finite cell collection. |
| `PFRTTri/ReferenceUniformScaling` | **uniform-scaling local convergence rate (2026-12-17):** for Jacobian `hI`, RT1/P1 errors are `O(h^6)`, RT2/P2 errors are `O(h^8)`, and all tend to zero as `h→0`. |
| `PFRTTri/ReferencePhysicalConservation` | **physical local conservation (2026-12-17):** local physical Piola divergence, finite-patch cancellation, and explicit two-cell shared-face conservation for RT1/RT2. |
| `PFRTTri/ReferencePiolaAlgebra` | **Piola algebra (2026-12-17):** additivity and homogeneity of affine pullbacks, Piola pressure/flux, and polynomial divergence, plus constant-pressure and zero-flux rules. |
| `PFRTTri/ReferencePhysicalFaceMoment` | **physical face moments (2026-12-17):** edgewise Piola normal flux equals the actual reference face moment, yielding local, two-cell, and finite-patch physical boundary-flux conservation. |
| `PFRTTri/ReferenceLineMeasure` | **line measure zero (2026-12-17):** affine lines/edge images have zero measure, affine maps preserve null sets, affine images are measurable, and triangle-minus-edge measures are `1/2` and `|det J|/2`. |
| `PFRTTri/ReferenceSquareMesh` | **two-triangle unit square mesh (2026-12-17):** exact diagonal overlap, zero-measure edges/diagonal, area 1 after removing edges or diagonal, and integral decomposition. |
| `PFRTTri/ReferenceSquareRT1Error` | **two-cell RT1 global squared-L2 bound (2026-12-17):** combines the two affine RT1 Taylor local bounds over the unit square; local error continuity and compact-node integrability are proved. |
| `PFRTTri/ReferenceSquareP1Error` | **two-cell P1 pressure global squared-L2 bound (2026-12-17):** combines the two affine P1 Taylor bounds over the unit square and proves local error integrability. |
| `PFRTTri/ReferenceSquareP2Error` | **two-cell P2 pressure global squared-L2 bound (2026-12-17):** combines the two affine P2 Taylor bounds over the unit square and proves local error integrability. |
| `PFRTTri/ReferenceSquareRT2Error` | **two-cell RT2 global squared-L2 bound (2026-12-17):** combines the two affine RT2 Taylor local bounds over the unit square and proves local error integrability. |
| `PFRTTri/ReferenceSquareConservation` | **two-cell square physical conservation (2026-12-17):** boundary face-moment balances for RT1/RT2, with explicit conservation theorems for nonzero coefficient pairs having opposite shared moments `+1/2`/`-1/2`. |
| `PFRTTri/ReferenceSquareRTPhysicalError` | **coupled physical-field RT bounds (2026-12-17):** one physical smooth field controls both square cells via the pulled-back lower reference field, with global squared-L2 RT1/RT2 Taylor bounds. |
| `PFRTTri/ReferenceSquarePPhysicalError` | **coupled physical-field pressure bounds (2026-12-17):** one global pressure derivative bound controls both square cells, with P1/P2 global squared-L2 Taylor bounds. |
| `PFRTTri/ReferenceTriangleSubdivision` | **first dyadic subdivision (2026-12-17):** four affine children have area `1/8`, cover the reference triangle, and have pairwise zero-measure overlaps; homothetic corner maps have the same images as the B/C children. |
| `PFRTTri/ReferenceDyadicMesh` | **recursive dyadic cell maps (2026-12-18):** depth-`n` cells form an a.e. partition, and every cell Jacobian is `sign · (1/2)^n · I`. |
| `PFRTTri/ReferenceFinitePartition` | **finite a.e. partition integral decomposition (2026-12-18):** integrals over a finite union of measurable sets with null pairwise intersections split as a sum of piece integrals. |
| `PFRTTri/ReferenceDyadicScaling` | **dyadic scaling estimates (2026-12-18):** scalar affine pullback derivative formulas and the dyadic pullback derivative bound `((1/2)^d)^n M`. |
| `PFRTTri/ReferenceDyadicTaylor` | **dyadic P1 pressure sum bound (2026-12-18):** sums cell-wise P1 pressure squared Taylor errors over all depth-`d` dyadic cells with explicit scaling. |
| `PFRTTri/ReferenceDyadicGlobalP1` | **global dyadic P1 pressure error (2026-12-18):** piecewise error integral bound and convergence, including an unconditional `ContDiff` version (derivative bound on the compact reference triangle). |
| `PFRTTri/ReferenceDyadicGlobalP2` | **global dyadic P2 pressure error (2026-12-18):** piecewise error integral bound and `ContDiff` convergence without a global derivative-bound assumption. |
| `PFRTTri/ReferenceDyadicRT1` | **global dyadic RT1 flux error (2026-12-18):** scalar-flux continuity and convergence, including an unconditional `ContDiff` version. |
| `PFRTTri/ReferenceDyadicRT2` | **global dyadic RT2 flux error (2026-12-18):** global error bound and `ContDiff` convergence without a global derivative-bound assumption. |
| `PFRTTri/ReferenceVariableEnergyRT1` | **variable-coefficient RT1 energy and mass SPD (2026-12-18):** uniform coercivity and symmetry give positive reference energy and a positive-definite variable-coefficient RT1 mass matrix. |
| `PFRTTri/ReferenceVariableEnergyRT2` | **variable-coefficient RT2 energy and mass SPD (2026-12-18):** continuous coefficient entries with uniform coercivity and symmetry give a positive-definite reference RT2 mass matrix. |
| `PFRTTri/ReferencePointwiseCoercivity` | **pointwise SPD coercivity (2026-12-18):** continuous pointwise-positive quadratic coefficients on the compact reference triangle admit a uniform lower bound, yielding variable RT1/RT2 mass SPD directly from pointwise SPD. |
| `PFRTTri/ReferenceVariableFinitePatch` | **finite-patch variable-coefficient mass energy (2026-12-18):** sums pointwise-SPD variable RT1/RT2 mass energies over any finite patch and proves positivity for a nonzero flux vector. |
| `PFRTTri/ReferenceGlobalBlockAssembly` | **block-diagonal global assembly (2026-12-18):** block mass symmetry/positive quadratic form, block constraint injectivity, and product KKT bijectivity, including concrete variable RT1/RT2 product KKT systems. |
| `PFRTTri/ReferenceDyadicIncidence` | **first-level dyadic face incidence (2026-12-18):** child edge sets, faceMate involution, six boundary faces, three shared interior face equalities, and boundary-subset property. |
| `PFRTTri/ReferenceDyadicFirstPatchConservation` | **first-level dyadic physical conservation (2026-12-18):** under the shared-face anti-symmetric moment gluing hypothesis, RT1/RT2 four-child physical balances telescope to the six boundary face moments. |
| `PFRTTri/ReferenceDyadicFirstPatchWitness` | **explicit nonzero first-level dyadic physical balance (2026-12-18):** a concrete rational coefficient assignment satisfies the face-moment anti-symmetry gluing condition and yields boundary value `1`. |
| `PFRTTri/ReferenceRTDofReal` | **real RT1/RT2 moment bijection (2026-12-18):** cast DOF matrices are bijective; every real face/interior moment vector has a unique coefficient vector. |
| `PFRTTri/ReferenceDirichletRT1` | **RT1 all-face essential flux-moment parametrization (2026-12-18):** prescribed six face moments plus free interior flux parametrize every RT1 coefficient vector. File name retained; under the locked spec fixing flux moments is the Neumann/essential rule, not weak Dirichlet. |
| `PFRTTri/ReferenceDirichletRT2` | **RT2 all-face essential flux-moment parametrization (2026-12-18):** prescribed nine face moments plus free interior flux parametrize every RT2 coefficient vector. Same naming caveat as RT1. |
| `PFRTTri/ReferenceDirichletKKT` | **local all-face essential flux-moment gauge KKT (2026-12-18):** lifted face-moment data is shifted into the free-interior mass RHS, yielding unique RT1/RT2 local gauge KKT solutions for arbitrary RHS. No weak-Dirichlet boundary functional `G_D` is formalized. |
| `PFRTTri/ReferencePureNeumannCompatibility` | **local pure-Neumann compatibility (2026-12-18):** the forward implication is proved: when the pressure RHS is orthogonal to the constant kernel vector, the gauge multiplier is zero; homogeneous zero-boundary-flux local RT1/RT2 compatible solutions follow. The Lean gauge is `u_0 = 0`, not `∫u_h = 0`; the converse is not a separate theorem. |
| `PFRTTri/ReferenceReducedKKT` | **reduced KKT on a flux subspace (2026-12-18):** if `F` and `FᵀB` are injective, `FᵀWF` is SPD and the reduced KKT map is bijective. |
| `PFRTTri/ReferenceMixedRT1` | **concrete RT1 mixed boundary instance (2026-12-18):** edge 0 face moments are fixed (essential/Neumann side) and edges 1,2 face moments are free (homogeneous weak-Dirichlet side). Uses unweighted `constraintMatrixRT1 = Dᵀ`; reduced KKT bijective. |
| `PFRTTri/ReferenceMixedRT2` | **concrete RT2 mixed boundary instance (2026-12-18):** same partition as RT1 (edge 0 fixed, edges 1,2 free), using unweighted `constraintMatrixRT2R = Dᵀ`; reduced KKT bijective. |
| `PFRTTri/ReferenceMixedBoundaryData` | **inhomogeneous mixed boundary shifts (2026-12-18):** RT1/RT2 edge0 essential flux-moment data lifts, face moments, and mass-RHS shift with unique reduced KKT solution. Uses unweighted `Dᵀ`; the constraint-RHS shift is absorbable into arbitrary `rhs1` and is not separately stated. |
| `PFRTTri/ReferenceWeakConstraintBridge` | **weak-constraint bridge (2026-12-18):** proves pressure mass P1/P2 injectivity and reduces mixed RT1/RT2 KKT bijectivity to the weak constraint `Dᵀ M_p` convention. |
| `PFRTTri/ReferenceWeakDirichletLoad` | **local weak-Dirichlet load (2026-12-18):** defines `G_D` on edges1,2 from reference face-moment rows and combines it with essential-Neumann edge0 data and weak KKT constraints. |
| `PFRTTri/ReferenceMixedSpecWeakDirichlet` | **spec-aligned mixed partition (2026-12-18):** weak-Dirichlet edge0 free moments + essential-Neumann edges1,2 fixed moments, for both RT1/RT2 with unweighted and weak constraints. |
| `PFRTTri/ReferenceMixedSpecData` | **spec-aligned mixed data interface (2026-12-18):** fixed essential-Neumann moments on edges1,2, weak-Dirichlet load on edge0, and reduced weak KKT RHS shifts for RT1/RT2. |
| `PFRTTri/ReferenceDyadicIncidenceDepth2` | **depth-2 dyadic face incidence (2026-12-18):** 16 cells / 48 faces, `faceMate2` involution, boundary characterization, and full shared-face image equalities. |
| `PFRTTri/ReferenceMixedEdge2RT1` | **RT1 weak-Dirichlet edge2 / essential-Neumann edges0,1 (2026-12-18):** concrete reduced KKT and boundary data interface. |
| `PFRTTri/ReferenceMixedEdge2RT2` | **RT2 weak-Dirichlet edge2 / essential-Neumann edges0,1 (2026-12-18):** concrete reduced KKT and boundary data interface. |
| `PFRTTri/ReferenceDyadicDepth2PhysicalConservation` | **depth-2 dyadic physical conservation (2026-12-18):** depth-2 affine data, 16-cell conservation under zeroth-moment hanti, and explicit nonzero RT1/RT2 witnesses with boundary value 1. |
| `PFRTTri/ReferenceGlobalCoupledAssembly` | **global coupled assembly first step (2026-12-18):** generic finite-index KKT, block-diagonal global mass SPD, stacked local-pressure/continuity constraints, and a concrete 2-cell RT1 continuity instance. |
| `PFRTTri/ReferenceGlobalContinuityRT1` | **all-moment absolute continuity instance (RT1, 2-cell, 2026-12-18):** two shared-edge face-moment rows built from `dofMatrixRT1R`; C full-rank and stacked Bstack injective, yielding bijective global coupled KKT. |
| `PFRTTri/ReferenceRealMomentFunctional` | **real analytic RT1/RT2 moment functionals (2026-12-18):** real polynomial basis and moment/integral functionals with linearity, real-cast DOF bridge, and rational compatibility. |
| `PFRTTri/ReferenceGlobalContinuityRT2` | **RT2 two-cell all-three-moment continuity (2026-12-18):** shared-edge continuity C from `dofMatrixRT2R` rows3..5; C full rank, Bstack injective, coupled KKT bijective. |
| `PFRTTri/ReferencePhysicalLoad` | **reference physical load moments (2026-12-18):** pressure bases P1/P2, real load functionals, mass/weak-constraint compatibility, and reference load KKT existence-uniqueness. |
| `PFRTTri/ReferenceInterpolationRT1` | **reference RT1 interpolation (2026-12-18):** real moment interpolation, moment reproduction, RT1 reproduction, and local flux/divergence bridge. |
| `PFRTTri/ReferenceInterpolationRT2` | **reference RT2 interpolation (2026-12-18):** all 15 moments, RT2 reproduction, local flux/divergence and Lebesgue volume divergence integral. |
| `PFRTTri/ReferencePressureProjection` | **reference pressure P1/P2 projection (2026-12-18):** symbolic Galerkin normal equations, orthogonality, idempotence and linearity. |
| `PFRTTri/ReferenceGlobalLoadAssembly` | **global cell load/RHS assembly (2026-12-18):** cellwise load vectors, global source RHS, block/reduced RT1/RT2 load KKT existence-uniqueness. |
| `PFRTTri/ReferenceDiscreteErrorEquation` | **algebraic mixed error equation (2026-12-18):** residual/error definitions and exact KKT error equation; componentwise and global block-diag RT1/RT2 source-RHS instantiations. |
| `PFRTTri/ReferenceMixedConvergenceInterface` | **mixed convergence interface (2026-12-18):** explicit stability/approximation/consistency/data bounds imply declared-order error bound without LP. |
| `PFRTTri/ReferenceGlobalContinuityFirstLevelRT1` | **first-level 4-cell RT1 all-moment continuity (2026-12-18):** six-row C from three shared faces, full rank, Bstack injective, coupled KKT bijective. |
| `PFRTTri/ReferencePressureProjectionLebesgue` | **P1/P2 pressure projection Lebesgue bridge (2026-12-18):** polynomial L2 pairing equals triIntegralR, and Galerkin/orthogonality transfer to the actual L2 pairing. |
| `PFRTTri/ReferenceInterpolationResidual` | **reference RT1/RT2 interpolation residual (2026-12-18):** flux interpolant + pressure projection residual components and concrete reference-cell error equations. |
| `PFRTTri/ReferenceGlobalContinuityFirstLevelRT2` | **first-level 4-cell RT2 all-moment continuity (2026-12-18):** 9-row C from three shared faces, full rank, Bstack injective, coupled KKT bijective. |
| `PFRTTri/ReferenceGlobalBoundary` | **global boundary partition interface (2026-12-18):** first-level/depth2 face classification, exhaustive/disjoint boundary partitions, named spec mixed partition and Neumann/weak-Dirichlet selectors. |
| `PFRTTri/ReferenceGlobalPressureProjection` | **global block P1/P2 pressure projection (2026-12-18):** block mass equivalence, projection coefficients, global Galerkin/orthogonality/linearity/idempotence. |
| `PFRTTri/ReferenceGlobalBoundaryRHS` | **global boundary data/RHS assembly (2026-12-18):** gathered Neumann/weak-Dirichlet boundary laws, flux lifts/shifts, coupled RHS and existence-uniqueness on two concrete patches. |
| `PFRTTri/ReferenceGlobalPressureProjectionPhysical` | **physical affine L2 pressure bridge (2026-12-18):** physical cell pairing, `|det J|` change of measure, physical basis mass and Galerkin/orthogonality transfer. |
| `PFRTTri/ReferenceGlobalCoupledRHS` | **global coupled RHS shift (2026-12-18):** stacked flux/pressure/continuity lift shift, lifted KKT equivalence, lifted residual/error equation and concrete RT1/RT2 instances. |
| `PFRTTri/ReferencePhysicalInterpolationRT1` | **physical affine RT1 interpolation (2026-12-18):** contravariant Piola pullback, cofactor face moments, moment reproduction and local divergence identity. |
| `PFRTTri/ReferencePhysicalInterpolationRT2` | **physical affine RT2 interpolation (2026-12-18):** inverse Piola pullback, physical RT2 interpolant, moment reproduction, idempotence and local divergence. |
| `PFRTTri/ReferenceDivergenceConsistency` | **local weak-divergence consistency (2026-12-18):** RT1/RT2 interpolant divergence residual, weak moments, RT-span vanishing and local boundary flux identities. |
| `PFRTTri/ReferenceGlobalInterpolation` | **global piecewise physical RT1/RT2 interpolation (2026-12-18):** cellwise moment reproduction, local divergence transport, summed weak-divergence/flux balance, conditional boundary balance. |
| `PFRTTri/ReferenceGlobalKKTStability` | **fixed-system KKT residual-to-error stability (2026-12-18):** finite-dimensional inverse bound for `kktMapGen`, positive stability constant, global coupled/two-cell specializations. |
| `PFRTTri/ReferenceGlobalResidualConsistency` | **global weak-divergence/load residual assembly (2026-12-18):** cell-summed residual formulas, load/constraint block expressions, joint linearity and RT-span vanishing. |
| `PFRTTri/ReferenceDyadicFirstPatchWitnessRT2` | **explicit nonzero RT2 first-level dyadic physical balance (2026-12-18):** RT2 face-moment matrix bridge, concrete rational coefficients, and boundary value `1`. |
| `PFRTTri/ReferenceDyadicFirstPatchWitnessNonzeroGluing` | **nonzero shared-face gluing witness (2026-12-18):** RT1 A/M diagonal shared-face moments `+1/-1` with physical balance boundary value `1`. |
| `PFRTTri/ReferenceDyadicFirstPatchWitnessRT2NonzeroGluing` | **nonzero shared-face gluing witness (RT2, 2026-12-18):** RT2 A/M shared-face moments `+1/-1` with boundary value `1`. |
| `PFRTTri/ReferenceTranslatedScaling` | **translated scaling finite-patch convergence (2026-12-17):** shrinking a fixed finite family of cells around arbitrary centers makes the RT1 and RT2 physical squared L2 errors tend to zero. |
| `PFRTTri/ReferenceTranslatedPressureScaling` | **translated-scaling pressure convergence (2026-12-17):** P1 `O(h^6)` and P2 `O(h^8)` bounds and finite-patch convergence around arbitrary translation centers. |
| `PFRTTri/ReferenceFinitePatchConvergence` | **combined finite-patch convergence (2026-12-17):** RT1/RT2 flux and P1/P2 pressure errors tend to zero simultaneously on a fixed finite family of shrinking translated cells. |
| `PFRTTri/ReferenceGrowingPatchConvergence` | **growing-patch convergence (2026-12-17):** under a mesh-count bound `N_n h_n² ≤ C`, the sum of RT1 physical squared L2 errors tends to zero. |
| `PFRTTri/ReferenceGrowingPatchTotalConvergence` | **growing-patch total convergence (2026-12-17):** under the same mesh-count bound, all six RT1/RT2 flux and P1/P2 pressure component errors tend to zero together. |
| `PFRTTri/AffinePiolaMeasure` / `AffinePiolaRT2Measure` | **Piola energy densities (2026-12-17):** pointwise formulas at affine images are exported alongside the integral and mass-matrix identities. |
| `PFRTTri/ReferenceTriangleVolume` | **reference triangle volume (2026-12-17):** the reference triangle is compact with measure `1/2` and finite measure, and its affine image has measure `|det J|/2`. |
| `PFRTTri/ReferenceTaylorTriangle` | **reference triangle Taylor remainder (2026-12-17):** pointwise, scalar-L2 and vector-L2 `C^{k+1}` Taylor remainder bounds, plus the first-order linearization `taylorPolyAt_one_eq_linear`. RT interpolation and global estimates remain open. |
| `PFRTTri/ReferenceRT1Taylor` | **reference RT1 Taylor approximation (2026-12-17):** the first-order Taylor polynomial is represented exactly by an RT1 coefficient vector and the actual L2 approximation error is bounded. R=2 and global estimates remain open. |
| `PFRTTri/ReferenceRT2Taylor` | **reference RT2 Taylor approximation (2026-12-17):** second-order Taylor quadratic form, Hessian basis expansion, an RT2 coefficient field representing it, and an actual-L2 approximation bound. Global scaling and convergence remain open. |
| `PFRTTri/ScalarMonomialEnergy` | **P2 scalar energy link (2026-12-16):** real symbolic monomial moments, square expansion `triIntegralR (p*p)=dᵀGd`, strict positivity for nonzero coefficient vectors, and link to the SPD-certified `monomialMassMatrix`; vector constant-tensor/affine assembly remains open. |
| `PFRTTri/ReferenceTensorEnergy` | **P2 constant-tensor vector energy SPD (2026-12-16):** `RT_1` coefficient-to-scalar component maps, scalar bilinear form, and proof that `a∫q_x²+2b∫q_xq_y+c∫q_y²` is strictly positive for every nonzero coefficient vector when `a>0` and `ac-b²>0`. Reference cell/constant tensor only. |
| `PFRTTri/ReferenceTensorEnergy` (update) | **actual reference mass matrix (2026-12-16):** `rt1MassMatrix`, proof that its quadratic form equals `rt1Energy`, and `rt1MassMatrix_quadPosDef` (SPD under `a>0, ac-b²>0`). |
| `PFRTTri/AffinePiolaEnergy` | **P2 affine-Piola constant-tensor pullback (2026-12-16):** `M=JᵀΛ⁻¹J` is SPD when `det J>0` and `Λ⁻¹` is SPD, and the pulled-back energy `(1/detJ)*rt1Energy(M₀₀,M₀₁,M₁₁,v)` is positive on nonzero reference coefficients. Measure-theoretic change of variables and global assembly remain later layers. |
| `PFRTTri/AffinePiolaEnergy` (update) | **physical local mass matrix (2026-12-16):** `affinePiolaMassMatrix = (1/J.det) • rt1MassMatrix(M₀₀,M₀₁,M₁₁)` and `affinePiolaMassMatrix_quadPosDef`; measure-theoretic change of variables and global assembly remain open. |
| `PFRTTri/LocalConstraintRT1` | **P2 reference constraint matrix + concrete W KKT (2026-12-16):** `B` full column rank, and for `W = rt1MassMatrix a b c` with `a>0, ac-b²>0`, the Schur complement is SPD, the mixed KKT map is injective, and the finite-dimensional local KKT map is bijective. Global assembly and boundary/gauge remain next. |
| `PFRTTri/ReferenceConservation` | **P1 reference local conservation (2026-12-16):** total constant outward face flux equals the reference divergence integral for every scaled `RT_1` basis vector and every coefficient vector. Global shared-face cancellation and boundary conditions remain next. |
| `PFRTTri/ReferenceConservation` (update) | **two-cell global conservation:** with shared face moments anti-cancelling, the sum of local balances gives the two-cell global divergence balance; actual mesh incidence and boundary conditions remain next. |
| `PFRTTri/ReferenceReproduction` | **P3 local vector polynomial reproduction (2026-12-16):** unique `RT_1` reproduction of linear vector fields, exact divergence of reproduced linear fields, and `P_1` pressure reproduction; no error estimate or global convergence theorem yet. |
| `PFRTTri/ReferenceDivergenceCompatibility` | **P2 reference differential compatibility (2026-12-16):** realified `divRT1` on the scaled `RT_1` basis is exactly the linear combination prescribed by `divergenceMatrixRT1` in the `(1,x,y)` pressure basis. Physical Piola/global layers remain open. |
| `PFRTTri/TwoCellKKT` | **P2 two-cell KKT assembly test (2026-12-16):** two reference `RT_1` cells sharing the full `r=1` pair of face moments; homogeneous kernel zero, injectivity, finite-dimensional bijectivity, and positive product-cell flux energy for `a>0, ac-b²>0`. Real mesh incidence, physical Piola and boundary/gauge remain open. |
| `PFRTTri/GaugeAlgebra` | **P2 pure-Neumann gauge algebra (2026-12-16):** gauge-augmented KKT with `g ⬝ u = 0` has trivial kernel when `W` is SPD, `ker B = span{1}`, and `g ⬝ 1 ≠ 0`. This is abstract; concrete global `B`/boundary data remain next. |
| `PFRTTri/GaugeBijective` | **P2 square pure-Neumann gauge KKT bijectivity (2026-12-16):** with scalar gauge multiplier, the square KKT system `(Wc-Bu, -Bᵀc+λg, g·u)` is bijective under the abstract kernel/gauge assumptions. Concrete global `B`/boundary data remain open. |
| `PFRTTri/AffinePiolaKKT` | **P2 affine physical local KKT solvability (2026-12-16):** for `detJ>0` and SPD `LamInv`, the local KKT map with the physical affine-Piola mass matrix and reference constraint matrix is bijective. The physical constraint transform and global assembly remain open. |
| `PFRTTri/ReferenceRT2` | **r=2 reference start (2026-12-16):** explicit 15-dimensional `RT_2` basis, divergence surjectivity onto `P_2`, vector `P_2` reproduction, and exact divergence of reproduced quadratic vector fields. No r=2 DOF/mass/SPD or global verification yet. |
| `PFRTTri/ReferenceRT2Constraint` | **r=2 reference constraint matrix (2026-12-16):** explicit 6×15 divergence matrix and 15×6 constraint matrix, analytic alignment, and full column rank. r=2 mass/DOF/SPD and global assembly remain open. |
| `PFRTTri/ReferenceEdgeIntegral` | **analytic edge-integral bridge (2026-12-16):** Mathlib `intervalIntegral` proofs of the exact `L0,L1` monomial moment formulas on the reference bottom/left edges. Diagonal beta integral, 2D triangle measure and physical Piola remain open. |
| `PFRTTri/ReferenceBetaIntegral` | **diagonal beta/L2 integral (2026-12-16):** beta integral and exact diagonal/bottom/left `L2` edge moment formulas in addition to `L0,L1`. 2D triangle measure and Piola remain open. |
| `PFRTTri/ReferenceTriangleIntegral` | **iterated reference triangle integral (2026-12-16):** Mathlib iterated integral formula for monomials and coefficient-level equality of the symbolic `triIntegralR` with actual iterated monomial integrals. Full Mathlib 2D measure/Fubini, eval-integral and Piola remain open. |
| `PFRTTri/ReferenceIntegralCast` | **rational-to-real symbolic integral cast (2026-12-16):** polynomial coefficient map and `triIntegralR (mapRatToReal p) = (triIntegral p : ℝ)`. Semantic 2D eval integral and Piola remain open. |
| `PFRTTri/ReferenceEvalIntegral` | **evaluated-polynomial iterated integral (2026-12-16):** `iteratedEvalIntegral p = triIntegralR p` for Mathlib iterated `intervalIntegral` of `eval` on the reference triangle. Full 2D Lebesgue/Fubini and Piola remain open. |

| `PFRTVertexDual/CentroidDualPatch` | **concrete vertex-owned centroid-dual patch (2026-12-18):** explicit one-primal-cell Cartesian four-dual-cell geometry; area `1/4`, total area 1, shared-face opposite incidence and arbitrary-state boundary balance. Standard axioms only; this is E2 patch evidence, not general-mesh SPD or convergence. |

All modules are imported by `HOFVM.lean`.  There is **no root theorem for a
concrete new scheme yet**, and no penalty/tuning parameter is permitted in any
new theorem statement (P4 hard rule).

Study note: `research/lean/paramfree-tree-assumptions-study-2026-12-16.md`.

## Target for the next Lean work

For the chosen parameter-free scheme:

1. define the actual DOFs (cell moments are optional; any valid added solution
   DOFs/mechanism is allowed), geometry, loads, boundary rows and assembled
   operator;
2. prove SPD / kernel / uniform stability (or inf–sup) without tuning
   parameters;
3. prove approximation and consistency/error-equation bounds directly;
4. derive the claimed convergence order **directly**, without requiring
   linearity preservation as a hypothesis (linearity preservation may be a
   derived diagnostic/corollary only);
5. audit `#print axioms` (standard three only), no `sorry`/`admit`/custom
   `axiom`, and verify the physical operator bridge matches the locked spec.

Use `lake build HOFVM` and `lake env lean HOFVM/<File>.lean` for checks.

Build status (2026-12-18): `lake build` succeeds with 9215 jobs. The
recursive gate scanned 168 files and 1772 theorems and found 0 placeholders,
but its batch axiom sweep checked 0 theorems because the pre-existing untracked
`HOFVM/PFRTTri/ReferenceGlobalMeanZeroGauge.lean` had no built `.olean`.
Therefore the full gate is **not passed** and no new all-tree axiom claim is
made. The new `PFRTVertexDual/CentroidDualPatch` single-file check separately
passed five theorems with standard axioms only. See
`probe/energy/pf-rt-vertex-dual/{lean-gate.log,lean-gate.json}`.
The PFRTTri work now includes local reference/affine Taylor estimates,
finite-patch and growing-count convergence, physical face moments and
finite-patch/closed-patch physical conservation, planar line/triangle
measure-zero geometry, a two-cell unit-square mesh with coupled physical
RT1/RT2/P1/P2 bounds, a recursive dyadic a.e. partition, and global dyadic
P1/P2 pressure and RT1/RT2 flux convergence (including `ContDiff` versions
without global derivative-bound assumptions). Real mesh incidence, full
boundary/gauge assembly, variable coefficient `Λ(x)`, and a global P3/P4/P5
root theorem remain open and are not claimed complete.
