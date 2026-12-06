# Refined Pi-Agent Lean 4 Mathematics Verification Workflow

> **Author / Attribution**: Designed and created by **Gemini (2026-12-06)** to replace ad-hoc shell/grep/temp-file checks in pi-agent sessions with a reproducible, machine-verifiable Lean 4 verification pipeline.

---

## 1. Why the Old Pi-Agent Workflow Needed Refinement

Based on the archived pi-agent goal ledgers (`.pi/goals/archived/`) and `docs/FAILURES-hofvm.md`, the previous verification workflow had four recurring failure modes:

1. **Incomplete `#print axioms` coverage**: Relying on manually written `#print axioms` lines at the bottom of each file meant newly added theorems could escape axiom checks unless someone remembered to list them.
2. **Truncated build logs & brittle `grep`**: Parsing `lake build` stdout manually made it easy to miss warnings or skip `#print axioms` inspection.
3. **Vacuous / conditional claims ("hidden binders" & orphan theorems)**: Theorems like `reconPk_eq_eval` (0 downstream references) or `sipgFlux_conservation` (carrying `hn : nstar w τ = -nstar v σ` as a binder) were initially mistaken for unconditional results.
4. **Ad-hoc mutation tests**: Redlight mutation checks (confirming that breaking a construction causes Lean to reject the proof) were run via disposable `/tmp/*.lean` scripts with no repeatable interface.

---

## 2. New Tooling: `scripts/lean_verify.py`

A pure Python 3 standard-library tool (`scripts/lean_verify.py`) provides four structured subcommands:

| Subcommand | Purpose | Typical runtime |
|---|---|---|
| `python3 scripts/lean_verify.py check <file.lean>` | Fast single-file verification: runs `lake env lean`, scans comment-stripped source for `sorry`/`admit`/`axiom`, and sweeps `#print axioms` on **every** theorem/lemma in `<file.lean>`. | ~2–5s |
| `python3 scripts/lean_verify.py audit [--build] [--json-out <path>]` | Full-repo audit of `HOFVM/*.lean`: placeholder scan, dynamic `#print axioms` sweep over all theorems, unconditional vs. conditional-binder classification, cross-file reference audit, and `docs/theorem-tree.md` sync check. | ~0.2s (`--no-axioms`) / ~20–40s (full) |
| `python3 scripts/lean_verify.py mutate --file <f> --find <old> --replace <new>` | Automated Lean redlight mutation check: creates an isolated temp copy, mutates `<old>` → `<new>`, and requires `lake env lean` to **fail** (`MUTATION KILLED`). | ~3–5s |
| `python3 scripts/lean_verify.py gate [--json-out <path>]` | Full pi-agent goal completion gate: `lake build` + `lake env lean HOFVM.lean` + full axiom/placeholder/binder/tree-sync audit. Outputs clean summary + optional JSON artifact for `Verification contract`. | ~30–60s |

---

## 3. Standard Pi-Agent Verification Loop (Per Milestone / Task)

For every Lean task in a pi-agent goal (`HOFVM/`), follow this 4-step loop:

### Step A — Fast inner-loop check (while editing a single module)
```bash
python3 scripts/lean_verify.py check HOFVM/<Module>.lean
```
Must exit `0` with `Placeholders/axioms: 0` and `0` axiom failures across **every** theorem in the file.

### Step B — Redlight / falsifiability check (for new theorems or counterexamples)
Before marking a redlight or geometric/algebraic invariant complete, verify a broken variant fails:
```bash
python3 scripts/lean_verify.py mutate \
  --file HOFVM/<Module>.lean \
  --find "<correct_term_or_proof>" \
  --replace "<broken_term_or_proof>"
```
Expected output: `MUTATION KILLED`.

### Step C — Honest binder & downstream wiring check
Run the static audit and inspect the **Conditional / interface theorems** and **Cross-file orphans** sections:
```bash
python3 scripts/lean_verify.py audit --no-axioms
```
* Do **not** claim a theorem is unconditional if `lean_verify.py` reports unresolved hypothesis binders (`hcoer`, `hconsist`, `hgrad_ctrl`, `hn`, `hanti`, `hU`, `hF`, `hreindex`).
* Do **not** claim a lemma supports a downstream root theorem if it appears as an unused/orphan theorem with 0 downstream callers.

### Step D — Goal-level completion gate (before marking a pi-agent goal complete)
```bash
python3 scripts/lean_verify.py gate --json-out /tmp/hofvm_lean_gate.json
```
Suggested pi-agent `Verification contract`:
```text
Verify command: `python3 scripts/lean_verify.py gate --json-out /tmp/hofvm_lean_gate.json`
```
Record `passed: true`, `theorems_checked`, `unconditional_theorems`, `conditional_theorems`, and `placeholders: []` from `/tmp/hofvm_lean_gate.json` directly into the task's `evidence` field.

---

## 4. Companion Numerical Development Workflow (`scripts/fvm_dev.py`)

When pairing Lean verification with same-type numerical checks (`py/fvm_lab/`):

```bash
# 1. Verify structural invariants (reproduction, antisymmetry, local/global residuals, rank)
~/miniconda3/envs/py312/bin/python scripts/fvm_dev.py check --scheme p2_sipg --problem u3_quad --mesh quad --n 8

# 2. Compare candidate schemes (e.g., P1 ablation vs P2 vs experimental P3)
~/miniconda3/envs/py312/bin/python scripts/fvm_dev.py compare --schemes p1_sipg,p2_sipg,p3_sipg_q2 --problem u1_sin --mesh tri --levels 8,16,32

# 3. Inspect L1.5 operator coercivity/normality/conditioning before attempting Lean stability proofs
~/miniconda3/envs/py312/bin/python scripts/fvm_dev.py opdiag --scheme p2_sipg --problem u1_sin --mesh quad --levels 4,8,16
```
