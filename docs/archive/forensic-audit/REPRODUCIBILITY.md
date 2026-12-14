# Reproducibility Package

## Environment
- macOS (darwin), Python `~/miniconda3/envs/py312/bin/python`
  (numpy 2.5.2, scipy 1.18.0, matplotlib present).
- Repository `/Users/jage/AI/hofvm`, branch `main`, baseline commit `bfe0b7f`.
- Working tree at audit start (uncommitted, NOT touched by audit):
  `M paper/main.tex`, `M paper/main.pdf`; untracked `docs/deepseek-audit/`,
  `.mellos/pages/deepseek-audit.json`, `scripts/p3tri_convergence.py`.

## Audit artifacts (all new files, production untouched)
- `scripts/audit/common.py` — independent ground-truth primitives: exact Green-theorem
  polygon monomial integration, independent MMS + analytic derivatives, independent
  Duffy-Gauss error integrator, independent reconstruction evaluator.
- `scripts/audit/t1_polynomial.py` — T1 exact polynomial reproduction P1–P4.
- `scripts/audit/t2_assembly.py` — T2 independent design matrix + LS recovery and
  independent flux assembly vs production.
- `scripts/audit/t3_decompose.py` — T3 error-source separation.
- `scripts/audit/stage_audit.py` — solver accuracy/conditioning, quadrature
  sensitivity, P3 decomposition, conservation/superposition/permutation, extra MMS.
- `docs/forensic-audit/` — EXECUTIVE_REPORT, DEFECT_LEDGER, TRACEABILITY, IMPLICATIONS,
  this file.

## Commands (from repo root)
```bash
cd /Users/jage/AI/hofvm
PY=~/miniconda3/envs/py312/bin/python
$PY scripts/audit/t1_polynomial.py      # T1
$PY scripts/audit/t2_assembly.py        # T2
$PY scripts/audit/t3_decompose.py       # T3
$PY scripts/audit/stage_audit.py        # solver/quadrature/P3/property/extra-MMS
```

## Baseline recording
```bash
git log --oneline -3     # bfe0b7f (HEAD), fe9df2f, 8188967
git status --short
```

## Key reproduced numbers (spot values)
- T1 max reconstruction error: ~1e-14 (all k=1..4, quad+tri).
- T2 max |A_ind − A_prod|: ~1e-13; recovery B diff ~1e-13.
- P2 L² EOC (u1, quad, η₀=10): 1.30 / 1.85 (n=8→16→32; →2 as n grows).
- P3 L² EOC: 3.65 / 4.33.  P4 L² EOC: 3.18 / 3.85.
- Dense-vs-sparse solve: ≤4e-14; normalized residual ~1e-17.
- Interior-flux cancellation: ~1e-14.

## Caveats
- No production code or paper was modified (audit rule). All findings are
  "open"/unfixed.
- P3/P4 sweeps were limited to n ≤ 32 (P4 recovery is O(n²·ring²) and slow);
  finest-pair EOCs at n=64→128 were taken from the paper and reproduced at n≤32.
- Anisotropic (Λ≠I) and variable-Λ regimes were not re-derived independently here;
  see F-06.
