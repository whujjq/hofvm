# 03_artifacts — exact rational certificates for `03_energy_spd_analysis.md`

All files here are self-contained E0 artifacts owned by the energy/SPD analysis
task. No existing implementation, spec, README or ledger was modified.

Run (Python with SymPy; both scripts are pure exact rational, no floating-point
decision is made):

```sh
cd /Users/jage/AI/hofvm
python3 research/energy/compatible-flux-spaces/03_artifacts/rt1_patch_exact.py
python3 research/energy/compatible-flux-spaces/03_artifacts/mfd_square_mu_exact.py
```

## `rt1_patch_exact.py` / `.json`

Unit square split into two triangles, `r=1`, `Lambda=I`, pressure `P_1`,
contravariant/Gram energy `W_K = int_K phi_i . phi_j`. It assembles the
canonical inverse-diffusion Gram, the divergence constraint `B^T c = f_r`,
and checks by exact SymPy rationals:

- local `D` invertible (`det D = 1/216`), local `W` SPD, local Schur SPD;
- assembled `W` symmetric SPD;
- Dirichlet/all-free Schur SPD (`rank B=6`);
- `mixed_lr` and `mixed_bl` Schur SPD;
- pure Neumann Schur rank 5 of 6, one-dimensional kernel = cellwise constants;
- exact compatibility for `f=1`, `g_N=1/4`: `int f - int g_N = 0`; for `f=2`
  the exact compatibility residual is `1`;
- gauge functional `∫ u = 0` is nonzero on the constant mode (`=1`), and the
  Schur restriction to the gauge subspace is exactly SPD;
- the gauge-augmented saddle KKT matrix of size 13 has rank 13 (nonsingular)
  but is symmetric indefinite, not SPD.

## `mfd_square_mu_exact.py` / `.json`

Exact rational `r=1` MFD on the unit square following Gyrya–Lipnikov–Manzini
(2016) / `probe/energy/pf-rt-polygon/probe.py`:

- `dim X_E = 4*3 + 2 = 14`, `dim Q_E = 3`, `rank(DIV)=3`, `dim ker(DIV)=11`;
- consistency matrix `N` has rank 9; `N^T R` is symmetric SPD;
- `M_E(mu) = R (N^T R)^{-1} R^T + mu (I - N (N^T N)^{-1} N^T)`;
- `mu = 1`, `mu = tr(M_0) = 193/30`, and `mu = 2 tr(M_0) = 193/15` all give
  exactly SPD matrices satisfying `M_E(mu) N = R`;
- the metrics differ; an explicit exact quadratic difference is
  `1351/780 > 0` at basis index 1.

The two metrics produce different discrete energies for the same DOF vector, so
the local consistency condition `M N = R` alone does not determine `M_E`.
Any locked `mu` rule (for example `tr(M_0)`) is a new spec convention and still
owes a proof of mesh-uniform (S1) spectral bounds and discrete inf-sup.
