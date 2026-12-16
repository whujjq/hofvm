# Archived Lean tree: LS recovery + penalty-SIPG (parameter-dependent, frozen)

This directory preserves the former `HOFVM/` Lean proof tree (67 modules plus its
root `HOFVM.lean`) as **audit evidence only**.  It is **not** part of the
current Lean library, is **not** built by `lake build`, and must not be cited as
the current theorem tree or as evidence for a parameter-free scheme.

## Why it was archived (2026-12-16)

The old tree belongs to the superseded least-squares-recovery + penalty-SIPG
route.  Its root theorems and many definitions depend on a penalty/tuning
parameter:

- `EndToEnd.lean` / `EndToEndHigh.lean`: `ηs : Fin F → ℚ`, `hηs`, `hbig :
  4 * C_grad < ηs`, `hηle : ηs ≤ η0 / h`, `hηmin`, `ηmin`;
- `EnergyEndToEnd.lean`: even the abstract inf–sup wrapper instantiates
  `a_h` through the penalty operator `aH Λ ηs faces ...`;
- `Basic.lean`, `Coercivity*`, `NormBridge.lean`, `InfSupStability.lean`,
  `Consistency*`, `Assembly*`, `HrowBridge.lean`, `G1Wire.lean`, and related
  modules carry the same penalty-SIPG structure.

The project has separated two incomparable directions:

1. **parameter-dependent** methods (including this archived SIPG tree), and
2. **parameter-free** methods (current target; no hand-tuned penalty,
   stabilization amplitude, weight, or threshold).

The old tree also depends on the legacy `CMath/` tree, which is archived under
`archive/lean-legacy/`.

## What was kept in the current library

Only generic, parameter-free mathematical tools were migrated to the new
`HOFVM/` library (see `HOFVM/README.md`):
`EnergyInfSup`, `CoerciveInfSup`, `P2Energy`, `BoundaryFace`,
`GlobalConsistency`, `EnergyGram`, `MomentCancellation`, `Recovery`,
`Lagrange1D`, `RecoverySpectral`, `PkReconstruction`, `Taylor`,
`LineRestriction`, `TaylorGeneric`, `BrambleHilbert`, `GaussQuadrature`.

Everything else in this archive remains frozen as historical evidence.

## Root-theorem status of the archive

The archived roots `fvm_end_to_end_energy`, `fvm_end_to_end_energy_k3/k4`,
`l2_end_to_end_k3/k4`, and `hofvm_energy_convergence` were **conditional**
theorems: they carried explicit binders for approximation, inf–sup/coercivity,
consistency/defect identities (`hrow`, `hDface`, `hmatch`), jump bounds,
dual regularity, and (in the SIPG roots) penalty-parameter bounds.  They are
not unconditional convergence theorems for a physical parameter-free FVM.

The old theorem-tree and assumption-ledger snapshots are preserved here as
`theorem-tree-legacy.md` and `assumption-ledger-legacy.md`.

## Build / citation policy

- Do not import modules from this directory into the current `HOFVM/` library.
- Do not use these files as the current theorem tree, route score, or report
  evidence for parameter-free methods.
- When reading historical docs that mention `HOFVM/<file>.lean`, interpret the
  path as the corresponding file under `archive/lean-penalty-sipg/HOFVM/`
  unless a matching clean file exists in the current `HOFVM/`.
