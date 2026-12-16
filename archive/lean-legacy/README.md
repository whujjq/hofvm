# Archived legacy CMath tree (frozen)

`CMath/` and `CMath.lean` from the early CMath/HighOrder/CIMFVM era were moved
here on 2026-12-16.  This tree is not part of the current parameter-free Lean
library and is not built by the default `lake build`.

Reasons:

- it is a legacy second-order/superconvergence attempt unrelated to the current
  parameter-free format-construction direction;
- the archived review `docs/archive/LEGACY-CMath.md` records `sorry`
  placeholders, unsupported "proved" claims, and two false superconvergence
  statements;
- the old `HOFVM/` penalty-SIPG tree (also archived under
  `archive/lean-penalty-sipg/`) was its only current consumer.

Keep this directory only as historical/audit evidence.  Do not import it from
the current `HOFVM/` library or cite it as current proof.
