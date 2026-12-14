# cm-sipg-p1 · validation report

**Specification:** `cm-sipg-p1-v1`  
**SHA-256:** `2ea6702633ed571339e15ee2118cb022b9f01966269b0ee64531bfd7f14ae9d1`  
**Verdict:** finite-patch algebra checks pass; periodic uniform-grid numerical study is consistent with second order. General coercivity/convergence and P4 remain open. No novelty claim: this is SIPG(P₁) in cell-moment coordinates.

## Exact rational patch (E0)

Command: `python3 research/energy/candidates/cm-sipg-p1/verify_patch.py`  
Patch: periodic 2×2 Cartesian mesh, 12 moment unknowns, exact `Fraction` arithmetic, penalty coefficient 4.

| Check | Result |
|---|---:|
| Local moment-to-nodal determinant | 1/16 per cell (unisolvent) |
| Matrix symmetry | pass, exact |
| Constant vector in kernel | pass, exact |
| Matrix rank / kernel dimension | 11 / 1, exact |
| Mean-zero principal block LDL pivots | all 11 positive (minimum 273/544) |
| Cell-mean residual = oriented face-flux balance | pass on listed non-solution rational state |
| Reversing each face orientation | matrix invariant, exact |

Mutation check: rerunning with `CM_PENALTY=0` fails the exact patch assertion (expected red; mutation killed).

These checks establish positive semidefiniteness and a constant-only kernel for this particular patch: the matrix is symmetric, annihilates constants, and a principal block obtained by deleting one constant coordinate is positive definite. They do not establish a mesh-uniform bound.

## Manufactured periodic solution (E1)

Command: `python3 research/energy/candidates/cm-sipg-p1/convergence.py`  
Exact solution: `sin(2πx) sin(2πy)`; load `8π²u`; exact-integration P₁ cell moments; 5×5 Gauss quadrature for load and error; penalty 4.

| n | L² error | observed rate |
|---:|---:|---:|
| 4 | 1.9265e-1 | — |
| 6 | 1.2085e-1 | 1.150 |
| 8 | 8.0502e-2 | 1.412 |
| 10 | 5.6494e-2 | 1.587 |
| 12 | 4.1440e-2 | 1.700 |
| 16 | 2.4708e-2 | 1.797 |
| 20 | 1.6269e-2 | 1.873 |

The rates trend toward 2 on the tested uniform periodic family. This is numerical evidence only; it does not prove the asymptotic rate or robustness on other mesh classes.

## Claim status

- **P0:** fixed scope, moments, reconstruction, energy, and periodic load for this probe. No cryptographic hash gate has been wired into the scripts yet.
- **P1:** exact cell-mean/face-flux balance and orientation checks pass on the patch. General mesh identity is still to be formalized.
- **P2:** patch-only exact kernel and positivity pass. A general proof for coefficient 4 and a mesh-independent coercivity estimate remain open.
- **P3:** affine representation follows from the explicit moment map; observed L² behavior is consistent with order 2. No a priori error theorem is supplied.
- **P4:** not passed. Coefficient 4 is fixed in this probe but has not been derived as a sharp or canonical geometry constant.
- **Novelty:** ruled out for this candidate by construction: the moment coordinates are an invertible local basis change of SIPG(P₁).

## Probe issue caught

The first draft of `verify_patch.py` used the same side sign for both cell traces and omitted the normal sign in the averaged normal derivative. The orientation invariant failed. After fixing both trace signs, the exact check passes. This was a verifier defect, not evidence against the scheme.
