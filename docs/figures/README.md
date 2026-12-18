# pf-rt-tri dependency figures (source-derived)

Date: 2026-12-18

## Provenance

The earlier `pf-rt-tri-theorem-overview.*` figure is a **conceptual overview** of theorem clusters and open obligations. It is not a source-level dependency graph.

The following figures are derived from the actual Lean code:

- `pf-rt-tri-imports.json` — every direct import statement of all **125** files in `HOFVM/PFRTTri/` (125 modules, **237** intra-PFRTTri import edges). External Mathlib/Lean imports are also recorded per file.
- `pf-rt-tri-imports-full.drawio` (`.png`, `.svg`) — visual DAG of all 125 files and 237 intra-PFRTTri import edges.
- `pf-rt-tri-global-coupled-imports.drawio` (`.png`) — focused **actual file import closure** of `ReferenceGlobalCoupledAssembly`: 29 files, 43 direct PFRTTri import edges.
- `pf-rt-tri-global-coupled-decl-deps.json` — declaration dependency closure of `global_coupled_kkt_exists_unique`, extracted from the loaded Lean environment: 23 declarations, 40 declaration edges.
- `research/lean/pf-rt-tri-decl-deps-2026-12-18.tsv` — full declaration dependency table for all 125 PFRTTri modules (2291 declarations, 9985 intra-PFRTTri edges; `D` rows list module/name/kind, `E` rows list direct dependency edges).
- `pf-rt-tri-global-coupled-decls.drawio` (`.png`) — visual **actual Lean declaration dependency DAG** for that closure. Green = theorem; blue = definition; gray dashed = compiler-generated helper/internal declaration.

## Declaration extraction

The declaration graph is produced by `scripts/lean_decl_deps.lean`, which imports `HOFVM` and walks the loaded Lean environment. For each declaration in modules under `HOFVM.PFRTTri`, it records `ConstantInfo.getUsedConstantsAsSet` (type plus proof/value) and filters dependencies to the `HOFVM.PFRTTri` namespace.

This captures theorem-to-theorem, theorem-to-definition, definition-to-definition, and assumption-predicate dependencies (for example `QuadPosDefGen`, `blockDiagMatrix`, `stackedConstraint`) directly from Lean, not from documentation prose.

## Automated rebuild

Run from the repository root:

```sh
python3 scripts/make_pfrt_tri_lean_graphs.py
```

The script parses all `HOFVM/PFRTTri/*.lean` imports, runs
`scripts/lean_decl_deps.lean` through `lake env lean` to extract declaration
dependencies from the loaded Lean environment, computes the selected-root
closures, and calls the draw.io desktop CLI to regenerate `.drawio` plus
PNG/SVG exports. Use `--skip-extraction` to reuse the existing declaration TSV
or `--skip-render` to regenerate only data/JSON. Set `DRAWIO_CLI` if draw.io is
not at the default macOS path.

## Proof-obligation graph tool

`research/lean/pf-rt-tri-proof-obligations.json` is the machine-readable
root-to-leaf obligation graph. `scripts/proof_obligation_tool.py` manages it:

```sh
python3 scripts/proof_obligation_tool.py validate
python3 scripts/proof_obligation_tool.py report \
  --out research/lean/pf-rt-tri-obligation-report.md
python3 scripts/proof_obligation_tool.py next --limit 8
python3 scripts/proof_obligation_tool.py queue --limit 5
python3 scripts/proof_obligation_tool.py packet --link E_global_P2
python3 scripts/proof_obligation_tool.py mermaid \
  --out docs/figures/pf-rt-tri-proof-obligations.mmd
```

The graph records roots (format/model/mesh/spec assumptions), intermediate
bridges, quality leaves, and individual proof links with status, priority,
evidence files, next step, and acceptance criteria. Work packets are written to
`research/lean/obligation-packets/` for bounded subagent delegation.

## Scope caveat

- File import closure is **transitive for the selected root file**; the full 125-file import DAG is in `pf-rt-tri-imports-full.*` and `pf-rt-tri-imports.json`.
- The declaration dependency figure is a **selected-root closure**. It includes compiler-generated internal helpers by default; the machine-readable JSON preserves them.
- The declaration closure is about a specific theorem (`global_coupled_kkt_exists_unique`), not the complete open scheme root obligation. Open P3/P4/P5 obligations are listed in the separate closure audit.
