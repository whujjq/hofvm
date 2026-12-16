# pf-rt-tri — parameter-free mixed RT/FVE on affine triangles (2026-12-16)

`spec_id`: `pf-rt-tri-v1`; common contract: `hofvm-problem-contract-v2`.  
Locked spec: [`spec.md`](spec.md) (mirror `probe/energy/pf-rt-tri/spec.md`, SHA-256
`056d7308b43732d6d3a9e1fc0e3acb49ded7710a6f52f64dfecdba99574a544b`)

## One-line summary

A **parameter-free** complementary-energy FVE: shared `RT_r` face-flux moments,
cell pressure `P_r` moments, hard div-match constraints `(div q, chi)_K = (f, chi)_K`,
canonical inverse-diffusion mass `W_K = ∫_K Λ^{-1} φ_i·φ_j`, and no penalty,
stabilization, weight or threshold. It targets `r=1` (second order) and `r=2`
(third order) on affine triangular meshes, including all four contract boundary
partitions and nonhomogeneous data.

## Declared scope (v1)

- Contract meshes: `triangular`, plus diagonal triangulations of `kershaw` and
  `sine` quad meshes (`kershaw-tri`, `sine-tri`), five levels `n=4,8,16,32,64`.
- Coefficients: C1 constant isotropic, C2 constant rotated anisotropic, C3 smooth
  uniformly elliptic SPD. C4 and general non-affine quadrilateral/polygonal cells
  are **not** covered.
- Boundary: `dirichlet`, `neumann` (nonhomogeneous, compatibility + zero-mean gauge),
  `mixed_lr`, `mixed_bl`.
- Unknowns: flux `RT_r` face moments (shared) + local interior flux moments, and
  pressure `Q_K = P_r` cell monomial coefficients. Counts are stated in the spec.

## Verified results (E0+E1; not a convergence theorem)

Probe: [`probe/energy/pf-rt-tri/`](../../../../probe/energy/pf-rt-tri/report.md)
(`probe.py`, `results.json`, `report.md`, `verdict-num.json`).

- **Exactness (E0 patch, all four boundary partitions, `r=1,2`):**
  `poly2_iso` and `poly2_aniso` flux `L2` errors are `~1e-14`–`~1.5e-13`;
  `r=2` pressure errors are `~2e-15`–`~7e-15`; `r=1` pressure is the expected
  `P_1` projection error, not an exactness failure.
- **Conservation / symmetry:** cell balance residuals `<=2.3e-13` on exact patch
  cases; arbitrary-DOF harness balance identity `~7e-15`; KKT symmetry `0.0`.
- **SPD / kernel (small patch, mass-normalized reduction):** Dirichlet and mixed
  reduced operators have positive smallest eigenvalues; pure Neumann has exactly
  one zero mode, and the zero-mean gauge residual is `~2e-16`. Observed
  non-zero condition numbers on the level-0 patch: 78.8 (r=1 Dirichlet), 326.8
  (r=1 Neumann), 215.1 (r=2 Dirichlet), 897.7 (r=2 Neumann). No mesh-uniform
  condition bound is proved.
- **Convergence (five levels, all three meshes; `trig_aniso` C2, smooth variable
  C3, and all boundary partitions):**
  - `r=1`: pressure and flux `L2` pairwise rates approach `2.00`;
    last-three-level fits range `1.985–2.008`.
  - `r=2`: pressure and flux `L2` pairwise rates approach `3.00`;
    last-three-level fits range `2.997–3.019`.
  - This includes nonhomogeneous `neumann`, `mixed_lr`, `mixed_bl` (5 levels on
    `kershaw-tri`) and C3 `smooth_var` (5 levels on `triangular`/`kershaw-tri`).
- **Solver:** sparse direct saddle solve; maximum relative KKT residual
  `1.42e-13`; maximum convergence-run cell-balance residual `2.42e-9` (quadrature
  order 8 in the harness balance check).
- **Red-light mutations:** a `1e-2` pressure perturbation raises flux error from
  `1.5e-13` to `3.0e-2`; flipping one boundary face flux sign raises max balance
  from `2.3e-13` to `3.1e-1`.

## Verdict

- `schemeStatus`: **usable-in-scope** (declared affine-triangle scope).
- `targetStatus`: **limited** — no general non-affine polygon/quadrilateral scope,
  no proved error theorem (E1 only), no mesh-uniform stability/condition proof,
  no physical-operator Lean bridge; novelty is not claimed (standard mixed RT/FVE
  complementary-energy construction).
- **General-polygon E0 audit (2026-12-16):** the adapter rejects non-triangles by
  an arity gate; classical polynomial `V_r` face moments require `n_e <= r+3`
  (pentagon r=1 rank 8<10; hexagon r=1/r=2 rank 8<12, 15<18). MFD local algebra
  closes on pentagon/hexagon but has a free `μ_E` conflicting with P4
  (`tr(M0)` and `2tr(M0)` both SPD/consistent but different). Triangulating
  polygons is a triangle-grid fallback, not a polygon-cell `P_r` format.
  See `research/lean/polygon-feasibility-audit-2026-12-16.md` and
  `probe/energy/pf-rt-polygon/report.md`.
- Energy pairing: mixed complementary energy `Wq = Bu`; physical flux
  `q = W^{-1}Bu`; **not** `face_flux = dE/dy`. Single-valued total face flux is
  `q_sigma^0`.
- A true non-affine quadrilateral extension without triangulation is now tested
  as separate candidate `pf-rt-quad` (tensor-product RT/Piola, r=1/2; E1 third
  order at r=2); see `research/energy/candidates/pf-rt-quad/README.md`.

## Reproduce

```sh
cd /Users/jage/AI/hofvm
~/miniconda3/envs/py312/bin/python probe/energy/pf-rt-tri/probe.py
cd py && ~/miniconda3/envs/py312/bin/python -m unittest discover -s tests -v
```

The probe writes `results.json`, `report.md`, `verdict-num.json`, `probe.log`;
the Python suite (now 39 tests, including 4 pf-rt-tri adapter tests) is green.
