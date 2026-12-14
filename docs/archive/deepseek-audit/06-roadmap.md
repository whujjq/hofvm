# Roadmap: ordered tasks, dependencies, completion criteria

Status classes: **Proved** / **Standard-citable** / **Assumed** / **Open** /
**Numerically-testable-conjecture**.

## Ordered task list

| # | Task | Depends on | Status | Completion criterion |
|---|---|---|---|---|
| 1 | Moment-cancellation lemma $\mu_L(\xi^\alpha)=O(h^{k+1})$ for $\|\alpha\|=k+1$ (centroid) | — | **Proved** (this audit, `02` §1.1) | §1.1 proof; 1D/2D numerical check (done) |
| 2 | Cell-average residual $=O(h^{k+1})$ under $H^{k+1}$ | 1 | **Proved** (`02` §1.2) | Lemma 1.2 + Bramble–Hilbert |
| 3 | Recovered-moment bound $=O(h^{k+1-\|\alpha\|})$ | 2 + A3 | **Proved** (`02` §1.3; Lean `RecoverySpectral.moment_remainder_le`) | bridge + data bound $E=Ch^{k+1}\|u\|$ |
| 4 | Proposition 6 (Sobolev approximation) $O(h^{k+1})$ | 3 | **Proved** (`02` §1.4) | local + global, trace for jump |
| 5 | Flux-antisymmetry telescoping $R_h=\sum_\sigma D_\sigma(\bar w_K-\bar w_L)$ | — | **Proved** (Lean `DualNormConsistency`) | machine-checked |
| 6 | Cell-average-difference estimate | — | **Proved** (`02` §2.3) | Poincaré + trace |
| 7 | Face-defect estimate: $O(h^k)$ (H) / $O(h^{k+1})$ (W) | 4 | **Proved** (`02` §2.1) | trace of Taylor-remainder gradient |
| 8 | Global consistency: $O(h^{k-1})$ (H) / $O(h^k)$ (W) | 5,6,7 | **Proved** (`02` §2.4) | weighted C–S + $L^1$–$L^2$ duality |
| 9 | Local residual (Lemma 7 corrected) | 7 | **Proved** (`02` §3) | $O(h^k)$ H / $O(h^{k+1})$ W |
| 10 | $\beta_h=\sigma_{\min}(G^{-1/2}A_hG^{-1/2})$; $G_h\succ0$ | — | **Proved** (`03` §1–3) | finite-dim operator theory |
| 11 | Energy theorem (Theorem 8) $O(h^k)$ | 4,8,10 + A5 | **Proved conditionally** (`02` §4) | under A5 + $W^{k+1,\infty}$ |
| 12 | $L^2$ theorem (Theorem 9 corrected) $O(h^k)$ | 11 + dual regularity | **Proved conditionally** (`02` §5, `04`) | under A5 + $H^2$ dual + $W^{k+1,\infty}$ |
| 13 | Uniform inf–sup $\beta_h\ge\beta>0$ (A5) | 10 | **Open** (numerics: `03` §5) | P2 small $\eta_0$: coercive; P3-tri 1-ring: unstable |
| 14 | Coercivity $\mathrm{sym}(G^{-1/2}AG^{-1/2})\succeq\alpha I$ for small $\eta_0$ | 13 | **Open** (numerically positive) | discrete Poincaré + recovery stability |
| 15 | $H^2$ regularity of continuous adjoint (constant SPD, square) | — | **Standard-citable** (GT Thm 8.12) | cite |
| 16 | $\|z-I_hz\|_{1,h}\le Ch\|z\|_{H^2}$ | 4 (k≥1 case) | **Proved** | Prop 6 with $k=1$ |
| 17 | Discrete adjoint-consistency defect $O(h)$ | 5,6 | **Proved** (`04` §3) | broken IBP computation |
| 18 | Dual-weighted consistency $=O(h^k)$ (not $O(h^{k+1})$) | 7,8 | **Proved** (`04` §4) | $h^{-1}$ duality |
| 19 | P3-tri stability restoration (min_rings≥2) | 13 | **Numerically-testable-conjecture** | re-run P3-tri with 2–3 rings + convergence matrix |

## Key dependencies (blocking edges)

- (4) Proposition 6 ← (3) ← (2) ← (1). The $O(h^{k+1})$ approximation is intact;
  the only fix needed is the proof (moment cancellation + projection reference),
  **not** the statement.
- (8) consistency ← (5)+(6)+(7). The consistency order is **regularity-limited**:
  $O(h^k)$ needs $W^{k+1,\infty}$; under $H^{k+1}$ it is $O(h^{k-1})$.
- (11) energy ← (4)+(8)+(10)+(13). Correct *conditional* theorem; the condition
  (A5) is numerically established for the working configurations but **not proved**.
- (12) $L^2$ ← (11)+(17)+(18). Correct order is $O(h^k)$, not $O(h^{k+1})$.

## What changes vs the manuscript

1. **Assumption 1**: add $u\in W^{k+1,\infty}$ (needed by 7–9, 18).
2. **Proposition 6**: statement unchanged ($O(h^{k+1})$); proof corrected
   (moment cancellation; projection reference instead of $\partial^\alpha u(x_K)$).
3. **Lemma 7**: order corrected to $O(h^k)$ under $H^{k+1}$, $O(h^{k+1})$ under $W^{k+1,\infty}$.
4. **Assumption 6**: order corrected to $O(h^{k-1})$ (H) / $O(h^k)$ (W).
5. **Theorem 8**: $O(h^k)$ holds under $W^{k+1,\infty}$ + A5 (was: under $H^{k+1}$).
6. **Theorem 9**: $O(h^k)$ (was: $O(h^{k+1})$); `eq:dualcons` corrected to $O(h^k)$.

## Completion criteria for the open items

- **(13) A5:** a proof of $\beta_h\ge\beta>0$ (or coercivity, (14)) for P2 small
  $\eta_0$. Requires: (a) recovery-stability $\Rightarrow$ discrete Poincaré on the
  cell-average space; (b) a positive lower bound for the symmetric part of $D_h$.
  This is the main remaining theoretical gap.
- **(19) P3-tri:** rerun `scripts/p3tri_diagnosis.py` with `min_rings∈{2,3}` and
  confirm $\beta_h,\alpha_h$ bounded below as $n\to\infty$, **and** rerun the
  convergence matrix to confirm the rate is restored (stability ≠ rate; wider
  patch changes the consistency constant).
