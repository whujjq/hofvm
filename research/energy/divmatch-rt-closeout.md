# divmatch-rt closeout review

Date: 2026-12-15

## Decision

`divmatch-rt` is a reproducible, higher-order, locally conservative **finite volume element (mixed RT) reference method** on the tested periodic triangular and quadrilateral families with constant coefficients. Its mixed weak-form derivation does not disqualify it as an FVM/FVE scheme. Record it as `usable-in-scope reference / target not met` because the physical RT geometry bridge, complete Lean validation, boundary problem, and general stability result remain open—not because of its derivation language. Mathematical novelty is also not established.

This is a closeout of the current candidate's status, not a claim that every open research obligation is solved. In particular, no local edit can turn the established RT mixed method into a novel method or supply the missing general proofs without changing the mathematical objective.

## Reproduction performed

- Command: `/Users/jage/miniconda3/envs/py312/bin/python probe/energy/divmatch-rt/probe.py --phase all`
- Result: exit 0; 96.2 seconds; `probe/energy/divmatch-rt/findings.csv` records 61 rows: 42 passing checks, 16 expected-red mutation checks, and 3 informational notes.
- Scope: periodic quad/tri grids, constant tensor coefficients, RT degree `r=1,2`; P2 spectrum diagnostics use mass normalization. Boundary closure and variable/discontinuous coefficients are outside this evidence.
- Main observations: local balance/face antisymmetry pass; P₂/P₃ patch reproduction residuals are at most `1.192e-10`; periodic L² slopes are approximately `r+1` on n=8..64; conservation residual is at most about `3.3e-13`; zero tunable parameters are registered. Lowering the multiplier to P₀ produces the exact `1/12` defect and a near-zero convergence slope.
- Expected mutation reds are successful red-light outcomes, not candidate failures. The 3 `n.a.` rows are dimensional/readout notes.

## Lean result

The stored `lean-output.txt` reports an earlier successful compilation of the abstract 26-theorem algebraic kernel, with no placeholders and only standard axioms. The mandated fresh command

```text
python3 scripts/lean_verify.py check probe/energy/divmatch-rt/probe.lean
```

timed out after 120 seconds. It therefore does not establish a fresh Lean pass. More importantly, even the stored kernel does not formalize reference RT basis construction, Piola/geometry maps, face-moment conformity on a physical mesh, quadrature assembly, or equality between that assembled scheme and the Lean KKT matrices. P2's mesh-uniform spectral bound and the boundary/load treatment also remain open.

The installed `lean-formalization` skill refers to a shared `scripts/check_skill_version.py` checker that is absent from the installed skill directories; the skill version could not be verified. No external Lean backend was used.

## Criterion audit

| Criterion | Status | Evidence boundary |
|---|---|---|
| P1: local conservation and shared single-valued face flux | Met in implementation scope | Numerical patch/grid checks; abstract Lean identities. General geometric bridge open. |
| P2: kernel and strict convexity modulo constants | Numerically supported in tested periodic grids | Kernel dimension 1 and mass-normalized spectral diagnostics. General mesh-independent theorem open; boundary Dirichlet route unimplemented in the numerical campaign. |
| P3: high-order consistency | Patch reproduction and periodic observed rates met for tested r=1,2 | Not an error theorem. Rate results are periodic, constant-coefficient numerical evidence only. |
| P4: no hand-tuned parameters | Met for current construction | Empty parameter registry and scaling/quadrature checks. |
| Project method constraint: finite-volume element conservation form | Met in tested implementation scope | The condensed equations are cell-balance equations with shared RT face moments; the mixed weak/KKT system is the construction/derivation. |
| Face flux equals the derivative of energy with respect to face variables | Not established by the current formulation | In the complementary-energy system, `∇_q E = Wq = Bu`; physical flux is the constrained minimizer `q`. The cell-variable gradient is `Au = Bᵀq`, a cell residual. These identities do not identify `q` with `∇_q E`. |
| Physical RT geometry / assembled Hessian bridge | Open | The abstract KKT kernel proves algebraic identities, but the physical RT basis, Piola map, face moments, and assembled Gram matrix are not connected to that model. |
| Novelty | Not established; do not claim a novel scheme | RT mixed/complementary-energy construction and mixed-to-FV elimination are established families. |

The original spec has been corrected to define the multiplier as `Q_K = div(RT_r(K))`: `P_r(K)` on simplices and `Q_{r,r}` on tensor-product quads. The previous generic `P_r`/“r+1 rows per cell” wording did not describe the implemented quadrilateral space. This clarification matches the verifier implementation; it does not enlarge the numerical evidence.

## Novelty comparison

The construction is the standard mixed diffusion pattern: choose an H(div)-conforming RT flux, use the inverse-diffusion complementary energy, enforce the divergence equation against its polynomial image, and eliminate the flux by a Schur complement. Prior work explicitly derives finite-volume schemes from mixed finite elements, including RT methods, and proves equivalences for mixed-to-multipoint-FV formulations. Therefore, current evidence supports a **project-specific repair/verification contribution**—the P₀-to-div-matched multiplier diagnosis, exact `1/12` regression, and reproducible high-order experiments—not a new numerical method family.

References:

- J. Baranger, J.-F. Maître, F. Oudin, [Connection between finite volume and mixed finite element methods](https://www.numdam.org/item/M2AN_1996__30_4_445_0/), M2AN 30 (1996), 445–465.
- M. Vohralík, [Equivalence between lowest-order mixed finite element and multi-point finite volume methods on simplicial meshes](https://www.numdam.org/item/10.1051/m2an%3A2006013/), M2AN 40 (2006), 367–391.
- M. Vohralík, [Equivalence between mixed finite element and multi-point finite volume methods](https://comptes-rendus.academie-sciences.fr/mathematique/articles/10.1016/j.crma.2004.08.004/), C. R. Math. 339 (2004), 525–528.

These references do not prove that every higher-order detail of this implementation is identical to an earlier named scheme. They do show that the underlying construction is established, so a novelty claim requires a narrower, systematic comparison of the exact high-order spaces, local elimination, boundary closure, and algebraic operator against existing mixed/mimetic methods.

## Remaining mathematical work if this baseline is retained

1. Keep `divmatch-rt` as a valid finite-volume-element reference. Do not reject it based on its mixed weak-form derivation, and do not relabel its KKT identities as the required face-flux energy gradient.
2. Lock a scoped spec with boundary and load terms, variable-coefficient scope, and exact quad multiplier `Q_{r,r}`.
3. If an energy-gradient recasting is found, formalize the physical reference RT spaces, DOF unisolvence, divergence image, Piola map, and shared face moments; prove assembled matrices equal the abstract `BᵀW⁻¹B` model. The current abstract RT model alone is not the next main construction milestone.
4. Close the Dirichlet/Neumann boundary and load pairing, then prove the kernel and a mesh-uniform spectral estimate under explicit shape-regularity assumptions.
5. Replace the 120-second Lean bottleneck with a modular Lean target and rerun `check`, mutation, binder audit, and an independent mathematical review. Do not weaken the theorem to make the gate pass.
6. Only then decide whether a narrower algorithmic novelty claim survives a systematic literature comparison. A novelty claim itself is not a theorem that can be certified by the current repository tests.

The main construction returns to a direct SM-VFVM extension: high-order local reconstruction from vertex values, an energy on the same edge-difference variables, one shared derivative flux per dual face, and boundary/load terms fixed before accuracy claims.
