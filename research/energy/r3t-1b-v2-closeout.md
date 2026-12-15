# r3t-1b-v2 numerical closeout

Date: 2026-12-15

## Decision

Keep `r3t-1b-v2` as a useful periodic Cartesian energy prototype, but close it as the current route to the requested complete scheme. Its periodic r=2 instance shows second-order numerical behavior and its local energy / sampled kernel / spectral checks are strong. The authorized B1 boundary route does not preserve the strict `flux = energy gradient` contract, and its Dirichlet rates miss the registered second-order target. The B2 energy-boundary route has no unique parameter-free stencil in the tested patches. These results leave the full target open; they do not prove that every boundary-energy extension is impossible.

## Run and evidence

- Locked spec: `r3t-1b-v2`, SHA-256 `08e1fd0da8738e4d9d4dab478c192c07112afabb7755d03f932d91f473509e86`.
- Command: `/Users/jage/miniconda3/envs/py312/bin/python probe/energy/r3t-1/probe.py`.
- The full run completed in about 26 seconds and wrote `verdict-num.json`, `results.csv`, and `probe.log`. Raw aggregate: 53 green, 19 red.
- Harness repairs made during this run: preserve/extend the locked spec hash check; replace mutable-matrix writes that crashed; test polynomial flux on a non-periodic patch with ghost-cell values included. The periodic seam and omitted affine boundary data made the earlier flux diagnostic invalid.

## Findings that survive the harness audit

| Obligation | Result | Evidence scope |
|---|---|---|
| P1 interior energy derivative / incidence identity | Algebraic identity passes | Exact finite assembled patches |
| P1 Dirichlet boundary, strict energy-gradient contract | B1 supplies a separately reconstructed boundary flux; it is not the boundary component of the energy gradient | By definition of B1 in the locked spec; target contract not met |
| P2 symmetry / kernel / stability | Sampled checks pass | Periodic 3×3, 4×3, 4×4 and Dirichlet 3×3; tested tensor and mesh scalings, not a general theorem |
| P3a local energy exactness | Passes | Q₂ basis, three tensors, interior/boundary/corner windows, exact rational arithmetic |
| P3 periodic convergence | L² 2.007, energy 2.004, flux 1.998 | Manufactured solution, N=8–64; E1 only |
| P3 Dirichlet convergence | L² 0.845, energy 0.830, flux 0.662 at final refinement | Manufactured solution, N=8–32; misses the preregistered 2nd-order target |
| P3c patch flux | Residual defects remain after fixing periodic-seam and ghost-data omissions | Exact patch check; do not use the old spec's `5/6, 15/2` defect anchors as validated |
| P4 | No free tuning knob in the registered formula | Construction-level inventory; boundary B1 is uniquely fitted to Q₂ data |
| B2 exact-energy boundary repair | 1D minimal support is inconsistent; larger 1D and tested 2D supports are underdetermined (nullities 5 and 168) | Exact rational linear systems; this does not rule out other supports or constraints |

The aggregate JSON includes checks that still need repair before individual red rows can be treated as mathematical counterexamples (for example, `binder-hXhY-*` and `M9` report contradictions with their own setup). The Dirichlet rate failure and B1's change of boundary flux definition are independently visible and sufficient to close this candidate as the requested complete method.

## Next move

Do not relax the energy-gradient boundary requirement to make B1 pass. Continue the primary construction from the SM-VFVM / finite-volume-element energy route, and keep this candidate as a periodic prototype and boundary obstruction record. The next candidate must state the boundary DOFs and load pairing before any P3 claim, then prove the shared-face flux from the same energy and re-run a small exact boundary patch before full convergence tests.
