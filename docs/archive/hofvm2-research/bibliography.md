# HOFVM-2 Research — Verified Bibliography

Each entry has a verified identifier (DOI / arXiv / HAL) and a one-line relevance statement.
Status legend: `FULL` = full text read in this study; `ABSTRACT` = abstract + secondary sources only; `PAYWALL` = full text inaccessible (flagged).

## Seed references (verified in repo `fvm-literature-comparison.md`)

1. Long Chen, "A New Class of High Order Finite Volume Methods for Second Order Elliptic Equations", *SIAM J. Numer. Anal.* **47**(6), 4021–4043 (2010). DOI `10.1137/080720164`. — High-order FVM by combining high-order conforming FEM (trial) with linear FVM (test) on triangles/rectangles; locally conservative, optimal H¹/L². `ABSTRACT` (SIAM paywall; zbMATH/Scopus verified).

2. Daniele A. Di Pietro, Alexandre Ern, "Hybrid High-Order methods for variable-diffusion problems on general meshes", *C. R. Math. Acad. Sci. Paris* **353**(1), 31–34 (2015). DOI `10.1016/j.crma.2014.10.013`. HAL `hal-01023302`. — HHO for heterogeneous/anisotropic diffusion; local discrete gradient reconstruction + LS stabilization; optimal energy/L². `FULL`.

3. Ruben Sevilla, Matteo Giacomini, Antonio Huerta, "A face-centred finite volume method for second-order elliptic problems", *Int. J. Numer. Methods Eng.* **115**(8), 986–1014 (2018). DOI `10.1002/nme.5833`. arXiv `1712.06173`. — FCFV: solution on faces (piecewise constant), mixed form, element-by-element solve, locally conservative. `ABSTRACT`.

4. L. Beirão da Veiga, K. Lipnikov, G. Manzini, "Arbitrary-Order Nodal Mimetic Discretizations of Elliptic Problems on Polygonal Meshes", *SIAM J. Numer. Anal.* **49**(5), 1737–1760 (2011). DOI `10.1137/100807764`. — Nodal MFD: DOFs = Gauss–Lobatto edge-node values + interior moments; local consistency exact for degree m≥1; optimal mesh-dependent-energy error. `ABSTRACT`.

5. Michael Plexousakis, Georgios E. Zouraris, "On the Construction and Analysis of High Order Locally Conservative Finite Volume-Type Methods for One-Dimensional Elliptic Problems", *SIAM J. Numer. Anal.* **42**(3), 1226–1260 (2004). DOI `10.1137/S0036142902406302`. — 1D high-order locally conservative FV (piecewise r≥2 continuous); L²/H¹/L∞ a priori + superconvergence + residual a posteriori. `ABSTRACT`.

6. Jiming Wu, Zhiming Gao, Zihuan Dai, "A stabilized linearity-preserving scheme for the heterogeneous and anisotropic diffusion problems on polygonal meshes", *J. Comput. Phys.* **231**(21), 7152–7169 (2012). DOI `10.1016/j.jcp.2012.06.042`. — Stabilized linearity-preserving cell-centred scheme, harmonic averaging points at interfaces; H¹-stability + error on general polygons. `ABSTRACT` (ScienceDirect paywall).

7. Xavier Blanc, François Hermeline, Emmanuel Labourasse, Julie Patela, "Arbitrary order positivity preserving finite-volume schemes for 2D elliptic problems", *J. Comput. Phys.* **518**, 113325 (2024). DOI `10.1016/j.jcp.2024.113325`. HAL `cea-04211874v2`. — **Closest prior art to HOFVM's template**: cell-average-only unknowns + LS polynomial recovery + conservative flux; positivity via nonlinear two-point splitting; discontinuous/tensor κ. `FULL`.

8. Xiaoxin Wu, Yufeng Xu, Kejia Pan, "A quadratic finite volume element method for anisotropic diffusion problems on polygonal meshes", *J. Comput. Phys.* **562**, 115009 (2026). DOI `10.1016/j.jcp.2026.115009`. — Quadratic FVEM, enriched cubic trial space + relaxed test space (dual partition with edge duplication) removing mesh-shape constraints. `ABSTRACT` (ScienceDirect paywall).

## Additional references discovered in this study (verified)

9. Daniele A. Di Pietro, Alexandre Ern, Simon Lemaire, "An arbitrary-order and compact-stencil discretization of diffusion on general meshes based on local reconstruction operators", *Comput. Methods Appl. Math.* **14**(4), 461–472 (2014). DOI `10.1515/cmam-2014-0018`. HAL `hal-00978198`. — Foundational HHO (Poisson); potential reconstruction (6) + stabilization (10); equilibrated H(div) flux ⇒ local conservation. `ABSTRACT`.

10. Daniele A. Di Pietro, Alexandre Ern, Simon Lemaire, "A review of Hybrid High-Order methods: formulations, computational aspects, comparison with other methods", in *Building Bridges*, LNCSE **114**, 205–236, Springer (2016). HAL `hal-01163569v3`. Zbl `1357.65258`. — HHO survey incl. local conservation, static condensation, links to HDG/MFD. `FULL`.

11. Bernardo Cockburn, Jayadeep Gopalakrishnan, Raytcho Lazarov, "Unified Hybridization of Discontinuous Galerkin, Mixed, and Continuous Galerkin Methods for Second Order Elliptic Problems", *SIAM J. Numer. Anal.* **47**(2), 1319–1365 (2009). DOI `10.1137/070706616`. — HDG: face traces as sole global unknowns after static condensation; local solvers. `ABSTRACT`.

12. L. Beirão da Veiga, F. Brezzi, A. Cangiani, G. Manzini, L. D. Marini, A. Russo, "Basic principles of Virtual Element Methods", *Math. Models Methods Appl. Sci.* **23**(1), 199–214 (2013). DOI `10.1142/S0218202512500492`. — VEM: polytopal, H¹-conforming, computable polynomial projections. `ABSTRACT`.

13. Jérôme Breil, Pierre-Henri Maire, "A cell-centered diffusion scheme on two-dimensional unstructured meshes", *J. Comput. Phys.* **224**(2), 785–823 (2007). DOI `10.1016/j.jcp.2006.10.025`. — Cell-centred, two normal fluxes + two temperatures per edge, corner variational formulation; **non-symmetric**; ICF motivation. `ABSTRACT`.

14. L. M. Vieira, M. Giacomini, R. Sevilla, A. Huerta, "A second-order face-centred finite volume method for elliptic problems", arXiv `1908.03087` (2019). — Second-order FCFV (mixed, independent gradient). `ABSTRACT`.

15. Joubine Aghili, Daniele A. Di Pietro, Berardo Ruffini, "An hp-Hybrid High-Order Method for Variable Diffusion on General Meshes", *Comput. Methods Appl. Math.* **17**(3), 359–376 (2017). DOI `10.1515/cmam-2017-0009`. — hp-HHO; variable-degree robustness. `ABSTRACT`.

16. Will Thacher, Hans Johansen, Daniel Martin, "A high order Cartesian grid, finite volume method for elliptic interface problems", *J. Comput. Phys.* (2023). DOI `10.1016/j.jcp.2023.112351`. — 4th/6th-order Cartesian FV for interface problems via cell-centred Taylor stencils. `ABSTRACT`.

17. Cheng Dong, Tong Kang, "A linearity-preserving technique for finite volume schemes of anisotropic diffusion problems on polygonal meshes", *Math. Comput. Simulation* **203**, 44–58 (2022/2023). DOI `10.1016/j.matcom.2022.05.011`. — Linearity-preserving cell-centred + vertex interpolation; near-optimal on Kershaw/distorted meshes. `ABSTRACT`.

18. Long Chen, Ming Wang, "Cell Conservative Flux Recovery and A Posteriori Error Estimate of Vertex-Centered Finite Volume Methods", *Adv. Appl. Math. Mech.* **7**(3), 358–377 (2015). DOI `10.4208/aamm.2013.m480` (AAMM). — Conservative flux recovery from FEM/FV solutions via local mixed Neumann problems (cf. equilibrated fluxes). `ABSTRACT`.

19. S. Cochez-Dhondt, S. Nicaise, "A posteriori error estimators based on equilibrated fluxes", *Comput. Methods Appl. Math.* **10**(1), 49–68 (2010). DOI `10.2478/cmam-2010-0002`. — H(div)-conforming equilibrated flux reconstruction for reaction–diffusion; constant-one upper bound. `ABSTRACT`.

## Not-yet-inspected (flagged for follow-up; do not cite as read)
- Nishikawa "hyperbolic diffusion" cell-centred k-exact reconstruction family (advection–diffusion reformulation), node/cell-centred, no clean single DOI.
- DDFV (discrete duality FV) surveys: Hermeline; Domelevo–Omnes; Andréianov–Boyer–Hubert. Primary DOIs not yet pinned in this pass.
- MPFA (multi-point flux approximation) O-scheme literature (Aavatsmark et al.) — non-symmetric, cell-centred, anisotropic.
