# pf-rt-quad — parameter-free mixed RT/FVE on true quadrilateral meshes (2026-12-16)

`spec_id`: `pf-rt-quad-v1`; common contract: `hofvm-problem-contract-v2`.  
Locked spec: [`spec.md`](spec.md) (mirror `probe/energy/pf-rt-quad/spec.md`,
SHA-256 `b48b1d086a9c92217c9fa93f5e78803b173dd1e4d516ee714e49d118487da70a`).

## One-line summary

Extension of `pf-rt-tri` to **genuine (non-affine) quadrilateral meshes** without
diagonal triangulation: tensor-product RT `RT_r(Q)=Q_{r+1,r}×Q_{r,r+1}` and
pressure `Q_r=Q_{r,r}`, bilinear map with contravariant Piola, canonical
inverse-diffusion mass `W_K=∫Λ⁻¹φ_i·φ_j`, hard div-match constraints, weak
Dirichlet / essential Neumann / mixed / pure-Neumann gauge. No tuning parameters.

## Scope (v1)

- Contract `kershaw`/`sine` **true quads** (no triangulation), five levels
  `n=4,8,16,32,64`; affine square-quad control. Every cell is a straight-sided
  strictly convex quadrilateral.
- Coefficients C1/C2/C3; boundaries `dirichlet`, `neumann` (nonhomogeneous,
  compatibility + zero-mean gauge), `mixed_lr`, `mixed_bl`.
- `r=1,2`; tensor-product RT spaces and `Q_r` pressure. `r=2` is target degree.
- General polygons, curved cells, 3D and C4 are **not** covered.

## Verified results (E0+E1; not a convergence theorem)

Probe: [`probe/energy/pf-rt-quad/report.md`](../../../../probe/energy/pf-rt-quad/report.md)
(`probe.py`, `results.json`, `report.md`, `verdict-num.json`, `probe.log`).

- **Non-affine check:** kershaw/sine have `max |V0−V1+V2−V3|/h` up to 0.2857;
  affine square control is 0.
- **Exact patch (3 patches × 4 boundaries × r=1,2 × poly2_iso/aniso):**
  flux `L2` ≤ `1.38e-11`; r=2 pressure `L2` ≤ `4.97e-13`; r=1 pressure
  `5.63e-3–8.53e-3` is the allowed `Q_1` projection error (flux still exact).
  Conservation, KKT symmetry (`0`), arbitrary-DOF balance identity all pass.
- **SPD/kernel:** local W SPD on all tested cells (min eig ≥ `1.36e-2`);
  Dirichlet/mixed reduced operators SPD; pure Neumann exactly one zero mode,
  gauge residual `3.19e-16` (r=1) / `1.92e-13` (r=2). Observed patch condition
  numbers `98.98–1009.08` (no mesh-uniform proof).
- **Five-level E1 convergence (kershaw/sine, all 4 boundaries, C2; C3 smooth_var):**
  r=1 fitted last-three pressure/flux orders `2.001–2.012`; r=2 `3.000–3.016`.
  Example r=2 kershaw trig Dirichlet: pressure `2.378e-3→6.874e-7`, flux
  `1.144e-2→3.402e-6`; sine fitted `3.001/3.005`.
- **Quadrature sensitivity (n vs n+4):** differences ≤ `5.44e-14`.
  On non-affine quads the Piola integrand contains `1/detJ` (rational), so the
  fixed tensor Gauss rule is not exact; sensitivity is reported as diagnostic.
- **Solver/mutations:** max KKT relative residual `8.71e-13`; max convergence-run
  cell balance `7.43e-9` (harness source quadrature difference); both red-light
  mutations (`pressure perturbation`, `flipped boundary face sign`) red.

## Verdict

- `schemeStatus=usable-in-scope`; `targetStatus=limited`.
- Numerically meets target L2 order ≥3 at `r=2` on straight-sided convex
  quadrilateral meshes (E1 only); no proved error/inf-sup/condition theorem,
  no physical-operator Lean bridge, no C4/curved/3D/general-polygon scope,
  novelty not claimed (standard tensor-product RT/Piola mixed method).
- Energy pairing is mixed complementary energy `Wq=Bu`; physical flux is the
  Piola pullback `q=W^{-1}(Bu−G)`; not `face_flux=dE/dy`.

## Reproduce

```sh
cd /Users/jage/AI/hofvm
~/miniconda3/envs/py312/bin/python probe/energy/pf-rt-quad/probe.py
```

Probe runtime is ~247s; the Python regression tests for the adapter are in
`py/tests/test_pf_rt_quad.py`.
