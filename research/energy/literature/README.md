# Literature for high-order cell-moment FVM/FVE research

The PDFs below are open versions downloaded for local research use. The papers are primary baselines and comparison points; their existence does not establish that a project candidate is novel or meets the project's energy-gradient contract.

| Local PDF | Reference | Source |
|---|---|---|
| [`papers/di-pietro-ern-2015-hho-variable-diffusion.pdf`](papers/di-pietro-ern-2015-hho-variable-diffusion.pdf) | D. A. Di Pietro and A. Ern, “Hybrid high-order methods for variable-diffusion problems on general meshes,” *Comptes Rendus Mathématique* 353 (2015), 31–34. DOI: 10.1016/j.crma.2014.10.013. | [Numdam open PDF](https://www.numdam.org/item/10.1016/j.crma.2014.10.013.pdf) |
| [`papers/cockburn-di-pietro-ern-2016-hho-hdg-bridge.pdf`](papers/cockburn-di-pietro-ern-2016-hho-hdg-bridge.pdf) | B. Cockburn, D. A. Di Pietro, and A. Ern, “Bridging the Hybrid High-Order and Hybridizable Discontinuous Galerkin methods,” *ESAIM: M2AN* 50 (2016), 635–650. DOI: 10.1051/m2an/2015051. | [Numdam open PDF](https://www.numdam.org/item/10.1051/m2an/2015051.pdf) |
| [`papers/gyrya-lipnikov-manzini-2016-arbitrary-order-mixed-mfd.pdf`](papers/gyrya-lipnikov-manzini-2016-arbitrary-order-mixed-mfd.pdf) | V. Gyrya, K. Lipnikov, and G. Manzini, “The arbitrary order mixed mimetic finite difference method for the diffusion equation,” *ESAIM: M2AN* 50 (2016), 851–877. DOI: 10.1051/m2an/2015088. | [Numdam open PDF](https://www.numdam.org/item/10.1051/m2an/2015088.pdf) |
| [`papers/lipnikov-manzini-2016-mixed-formulations-polyhedral-meshes.pdf`](papers/lipnikov-manzini-2016-mixed-formulations-polyhedral-meshes.pdf) | K. Lipnikov and G. Manzini, “Discretization of mixed formulations of elliptic problems on polyhedral meshes,” *Lecture Notes in Computational Science and Engineering* 114 (2016), 309–340. arXiv:1610.05850. | [arXiv abstract and PDF](https://arxiv.org/abs/1610.05850) |
| [`papers/di-pietro-ern-2017-introduction-to-hho.pdf`](papers/di-pietro-ern-2017-introduction-to-hho.pdf) | D. A. Di Pietro and R. Tittarelli, “An introduction to Hybrid High-Order methods,” arXiv:1703.05136 (2017). | [arXiv abstract and PDF](https://arxiv.org/abs/1703.05136) |

Note: the file name `di-pietro-ern-2017-introduction-to-hho.pdf` is historical; the paper's
actual authors are Di Pietro and Tittarelli (see the extraction notes §0).

## SHA-256

```text
fe52c0f2b595bfd6a4910bee8483faff44684045f6a6fef0f7a41760f0b4294e  papers/lipnikov-manzini-2016-mixed-formulations-polyhedral-meshes.pdf
d605aec38787ffd113eff9cfd46756d3c4ec5b3a74ff6a04ad1c0a0d6bd47  papers/cockburn-di-pietro-ern-2016-hho-hdg-bridge.pdf
644580a4bc43e16b12aea73e4ebe6ed2e556196210618d03232e5212d94fa7d0  papers/di-pietro-ern-2015-hho-variable-diffusion.pdf
74ecbdaefcd9634aeedf0c587f9169dedd36571c49a2c79ffec1b0a867f40c49  papers/di-pietro-ern-2017-introduction-to-hho.pdf
dae298c486ac8b39ffc0bc154906f4900f34c956b3f2b4e4424c97856920289a  papers/gyrya-lipnikov-manzini-2016-arbitrary-order-mixed-mfd.pdf
```

## Reading questions

For each method extract: (1) actual independent cell and face unknowns, (2) how cell moments enter the global or locally condensed system, (3) the numerical flux and proof of local conservation, (4) the discrete energy/stiffness matrix and kernel, (5) boundary and load treatment, (6) stabilization and parameter choices, (7) polynomial exactness and mesh hypotheses, and (8) relation to the project's `face flux = energy gradient` contract. Record findings in a comparison table before implementing a variant.

## Extraction notes (M2, 2026-12-15)

Primary-source extraction with page/equation/theorem locators (paper statements separated from
reviewer inference; full-text searches recorded for absent items):

| Note | Covers | Key findings for the project contract |
|---|---|---|
| [`notes/hho-fve.md`](notes/hho-fve.md) | Di Pietro–Ern 2015; Cockburn–Di Pietro–Ern 2016; Di Pietro–Tittarelli 2017 | Independent cell `P^k(T)` + single-valued face `P^k(F)` DOFs (2016: `P^l(T) x P^k(F)`); local reconstruction; symmetric energy form with fixed `kappa_F/h_F` (or `kappa_TF/h_F`, `h^{-2}`, `h^{-1}`) stabilization; no free bulk tuning parameter but the stabilization *form* is not unique; one-sided numerical flux and local balance/flux continuity are derived **at the discrete solution** (2016 Prop. 3.1 pp. 643–644; 2017 Lemma 3 pp. 20–21), not as an off-solution identity; only homogeneous Dirichlet in these three papers (2017 §5.1 weak Dirichlet with user parameter `zeta`); no `face_flux = dE/dy` for oriented face-difference variables. |
| [`notes/mfd.md`](notes/mfd.md) | Gyrya–Lipnikov–Manzini 2016; Lipnikov–Manzini 2016 | Genuine scalar cell moments (`P_k`) and shared face normal-flux moments **D0 pass**; local product (2.29) p. 861 contains a free scalar `mu_E` ("usually the trace of M_0"); stability (S1) is assumed, no canonical parameter-free rule or explicit uniform spectral bound; error theorems `h^{k+2}` in flux/scalar (Thms 4.1/5.1) under `p in H^{k+3}`, `K in W^{k+2,inf}`; no static condensation; nonhomogeneous Dirichlet only (Paper B homogeneous Dirichlet, one Marshak example mentions Neumann); saddle-point formulation, no `dE/dy` or `dE/dx` energy functional. |
| [`notes/rt-divmatch.md`](notes/rt-divmatch.md) | `divmatch-rt` spec/probe/Lean assets (not a paper) | Verified on disk: bounded structured parallelogram/triangle grids, `r=1,2`, constant `Lambda`, shared RT face-flux moments, cell multiplier moments `Q_K = div RT_r(K)`, conservative flux antisymmetry for arbitrary states; weak all-boundary Dirichlet + homogeneous pure Neumann only; **not periodic** (scope wording corrected across ledgers); no `y`/`dE/dy`; Lean abstract `r=1` kernel has no physical RT/Piola bridge and its interface counts (7/9 flux, 2 multiplier rows) do not match physical RT1 (8/12, 3/4); fresh Lean gate timed out. |

### Cross-method failure/feature map

| Contract item | HHO baseline | MFD baseline | `divmatch-rt` reference |
|---|---|---|---|
| D0: genuine added cell DOFs | cell `P^k` (mean + moments) + face `P^k` traces, retained then exactly condensed | scalar cell moments `P_k`, retained in mixed system | cell multiplier moments `Q_K`, retained (condensed after flux elimination) |
| P1: single-valued face flux | at discrete solution only (face equation); off-solution one-sided | structural shared normal-flux moments + discrete divergence balance | structural shared face moments + `chi=1` constraint row |
| P2: kernel/SPD | energy form SPD on Dirichlet-zero space (no boundary kernel discussion) | local SPD product; global kernel/boundary not treated | `ker B` constants in scope; Dirichlet SPD eigenvalue test absent; uniform bound open |
| P3: high order | L2 `h^{k+2}` (elliptic regularity), energy `h^{k+1}` | `h^{k+2}` in `X_h`/`Q_h` (flux+scalar), assumptions `p in H^{k+3}`, `K in W^{k+2,inf}` | reproduction P2/P3, L2 rates `r+1` on bounded structured grids |
| P4: parameter-free canonicalization | coefficient scaling fixed, but stabilization form non-unique | `mu_E` free family; canonical rule and uniform bound must be proved by candidate | empty parameter registry in tested scope |
| B: boundary completeness | homogeneous Dirichlet only in the three papers | nonhomogeneous Dirichlet only (Paper A) | all-Dirichlet weak + homogeneous pure Neumann; no nonzero Neumann/mixed |
| `face_flux = dE/dy` with orientation differences | not formulated | not formulated | structurally absent (`nabla_q E = Wq = Bu` is not physical `q`) |

**Implication for the next candidate (hybrid cell+face moment, route 1).** The literature
supplies the cell+face DOF organization, reconstruction, symmetric energy, and static
condensation, but **not** the project's full contract: the candidate spec must itself supply
(a) a canonical parameter-free stabilization rule (or prove the chosen one is the unique
geometry/material rule), (b) Neumann/mixed boundary closure with load pairing and pure-Neumann
kernel/gauge, (c) the exact relation between its energy variables, cell residual, and single
out-of-solution face flux (or an honest documented alternative pairing), and (d) the physical
operator Lean bridge. Any claim of novelty beyond an HHO/MFD/RT baseline requires a separate
literature comparison. See the locked common contract `../problem-contract.md` and M1 harness
`py/fvm_research/` for how these obligations are tested.
