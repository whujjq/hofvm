# Literature for high-order cell-moment FVM/FVE research

The PDFs below are open versions downloaded for local research use. The papers are primary baselines and comparison points; their existence does not establish that a project candidate is novel or meets the project's energy-gradient contract.

| Local PDF | Reference | Source |
|---|---|---|
| [`papers/di-pietro-ern-2015-hho-variable-diffusion.pdf`](papers/di-pietro-ern-2015-hho-variable-diffusion.pdf) | D. A. Di Pietro and A. Ern, “Hybrid high-order methods for variable-diffusion problems on general meshes,” *Comptes Rendus Mathématique* 353 (2015), 31–34. DOI: 10.1016/j.crma.2014.10.013. | [Numdam open PDF](https://www.numdam.org/item/10.1016/j.crma.2014.10.013.pdf) |
| [`papers/cockburn-di-pietro-ern-2016-hho-hdg-bridge.pdf`](papers/cockburn-di-pietro-ern-2016-hho-hdg-bridge.pdf) | B. Cockburn, D. A. Di Pietro, and A. Ern, “Bridging the Hybrid High-Order and Hybridizable Discontinuous Galerkin methods,” *ESAIM: M2AN* 50 (2016), 635–650. DOI: 10.1051/m2an/2015051. | [Numdam open PDF](https://www.numdam.org/item/10.1051/m2an/2015051.pdf) |
| [`papers/gyrya-lipnikov-manzini-2016-arbitrary-order-mixed-mfd.pdf`](papers/gyrya-lipnikov-manzini-2016-arbitrary-order-mixed-mfd.pdf) | V. Gyrya, K. Lipnikov, and G. Manzini, “The arbitrary order mixed mimetic finite difference method for the diffusion equation,” *ESAIM: M2AN* 50 (2016), 851–877. DOI: 10.1051/m2an/2015088. | [Numdam open PDF](https://www.numdam.org/item/10.1051/m2an/2015088.pdf) |
| [`papers/lipnikov-manzini-2016-mixed-formulations-polyhedral-meshes.pdf`](papers/lipnikov-manzini-2016-mixed-formulations-polyhedral-meshes.pdf) | K. Lipnikov and G. Manzini, “Discretization of mixed formulations of elliptic problems on polyhedral meshes,” *Lecture Notes in Computational Science and Engineering* 114 (2016), 309–340. arXiv:1610.05850. | [arXiv abstract and PDF](https://arxiv.org/abs/1610.05850) |
| [`papers/di-pietro-ern-2017-introduction-to-hho.pdf`](papers/di-pietro-ern-2017-introduction-to-hho.pdf) | D. A. Di Pietro and R. Tittarelli, “An introduction to Hybrid High-Order methods,” arXiv:1703.05136 (2017). | [arXiv abstract and PDF](https://arxiv.org/abs/1703.05136) |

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
