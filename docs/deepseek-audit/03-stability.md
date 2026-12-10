# Assumption 5: matrix formulation, inf–sup, decomposition, unstable modes, stabilization

## 1. Exact matrix formulation

Let $N=\#\mathcal T_h$, and identify $X_h\cong\mathbb R^N$ through cell averages
$x=(u_K)_{K}$. The recovery + reconstruction are linear in $x$, the flux is linear
in the reconstruction, hence the cell balance is a linear system $A_hx=b_h$.

- **Eliminated matrix** $A_h\in\mathbb R^{N\times N}$:
  $$(A_hx)_K=\sum_{\sigma\subset\partial K}\hat F_{K,\sigma}(p_h)\big|_{p_h
  \leftarrow R(x)},$$
  where $R(x)$ is the reconstruction of the cell-average vector $x$.

- **Bilinear form:** $a_h(v,w)=x_w^\top A_h x_v$ (equivalently $\langle A_hx_v,
  x_w\rangle$), consistent with the paper's `eq:bform`. $A_h$ is generally
  **non-symmetric**.

- **Energy Gram matrix** $G_h\in\mathbb R^{N\times N}$, symmetric positive
  definite (see §2):
  $$\|v\|_{1,h}^2=x_v^\top G_h x_v,\qquad G_h\succ 0.$$

## 2. $G_h$ is SPD under homogeneous BC

$\|v\|_{1,h}^2=\sum_K\|\Lambda^{1/2}\nabla v\|_{L^2(K)}^2+\sum_\sigma\eta_\sigma
\|[v]\|_{L^2(\sigma)}^2$, with $[v]=v_K-v_L$ (interior), $[v]=v_K$ (boundary,
$g=0$). If $\|v\|_{1,h}=0$ then $\nabla v=0$ on each $K$ ($v$ constant $=c_K$),
$[v]=0$ on every interior face ($c_K=c_L$ for all neighbors; connectivity forces
$c_K\equiv c$), and $v_K=0$ on $\partial\Omega$ ($c=0$). Hence $v\equiv0$, i.e.
$x=0$ (the map $x\mapsto R(x)$ is injective: if $x\neq0$ then $R(x)$ is a nonzero
piecewise polynomial with cell averages $x$). Thus $x^\top G_hx>0$ for $x\neq0$. $\square$

## 3. Inf–sup constant = smallest singular value

**Theorem 3.1.** The discrete inf–sup constant of $a_h$ w.r.t. $\|\cdot\|_{1,h}$ is
$$\beta_h:=\inf_{x\neq0}\sup_{y\neq0}\frac{|x^\top A_h y|}{\sqrt{x^\top G_hx}\,
\sqrt{y^\top G_hy}}=\sigma_{\min}\!\big(G_h^{-1/2}A_hG_h^{-1/2}\big).$$

*Proof.* Set $x'=G_h^{1/2}x$, $y'=G_h^{1/2}y$. Then $x^\top A_hy=x'^\top
\big(G_h^{-1/2}A_hG_h^{-1/2}\big)y'$ and $\sqrt{x^\top G_hx}=\|x'\|_2$. Hence
$$\beta_h=\inf_{x'\neq0}\sup_{y'\neq0}\frac{|x'^\top B y'|}{\|x'\|\|y'\|},\quad
B=G_h^{-1/2}A_hG_h^{-1/2}.$$
For a fixed $x'$, $\sup_{y'\neq0}\frac{|x'^\top By'|}{\|y'\|}=\|B^\top x'\|$, so
$\beta_h=\inf_{x'}\frac{\|B^\top x'\|}{\|x'\|}=\sigma_{\min}(B^\top)=\sigma_{\min}(B)$.
$\square$

Consequently the coercivity (symmetric-part) constant is
$$\alpha_h=\lambda_{\min}\!\big(\mathrm{sym}\,B\big),\quad
\mathrm{sym}\,B=\tfrac12(B+B^\top),$$
and $\alpha_h>0$ implies $\beta_h\ge\alpha_h$. This matches the numerical
definitions in `docs/stability-diagnostic.md`.

## 4. Diffusion + penalty decomposition

From the flux `eq:flux`–`eq:fluxb` and Lemma 2.2 (telescoping):

$$a_h(v,w)=D_h(v,w)+P_h(v,w),$$
$$D_h(v,w)=-\sum_{\sigma=K|L}\int_\sigma\{\!\{\Lambda\nabla v\}\!\}\cdot n\,
(\bar w_K-\bar w_L)-\sum_{\sigma\subset\partial\Omega}\int_\sigma\Lambda\nabla v\cdot
n\,\bar w_K,$$
$$P_h(v,w)=\sum_{\sigma=K|L}\eta_\sigma\int_\sigma[v]\,(\bar w_K-\bar w_L)
+\sum_{\sigma\subset\partial\Omega}\eta_\sigma\int_\sigma(v-g)\,\bar w_K.$$

**Neither part is provably sign-definite.**

- $P_h(v,v)=\sum_\sigma\eta_\sigma\int_\sigma[v](\bar v_K-\bar v_L)$: the penalty
  is the *product* of the jump with a cell-average difference, not the square of
  the jump. Its diagonal can be negative (e.g. $v$ with $[v]$ and $(\bar v_K-\bar
  v_L)$ of opposite sign). This is the known non-SIPG penalty.
- $D_h(v,v)=-\sum_\sigma\int_\sigma\{\!\{\Lambda\nabla v\}\!\}\cdot n(\bar v_K-\bar
  v_L)$: the recovered flux is tested against cell-average differences, not against
  $\nabla v$, so $D_h(v,v)$ is not $\sum_K\|\Lambda^{1/2}\nabla v\|^2$ and has no
  automatic positivity. (For the *symmetric* cell-centered FV where the test jump
  aligns with the reconstructed gradient, positivity follows from recovery
  stability; that alignment is absent here.)

**Conclusion:** a coercivity proof of the SIPG type ($a_h(v,v)\ge c\|\cdot\|_{1,h}^2$
via a large penalty) is **not available** — and it is the *wrong* mechanism: the
numerics show coercivity holds for **small** $\eta_0$ and is *destroyed* by large
$\eta_0$ (the opposite of SIPG). The stabilizer is the diffusion main part $D_h$;
the penalty is a bounded perturbation that must stay small.

## 5. Numerical evidence (docs/stability-diagnostic.md, docs/p3-tri-stability.md)

| configuration | $\eta_0$ | $\alpha_h$ (coercivity) | $\beta_h$ (inf–sup) | verdict |
|---|---|---|---|---|
| P2 quad | 1, 4 | $\approx0.11$–$0.22$ uniform $>0$ | $>0$ | **coercive** ✅ |
| P2 quad | 10 | crosses 0 at $n=64$ ($-0.005$) | $\approx0.19$ stays $>0$ | inf–sup only |
| P2 quad | 40 | strongly negative | $\approx0.12$ | inf–sup only, error inflated |
| P2 tri | 1, 4 | $>0$ | $>0$ | coercive ✅ |
| P3 quad | 1 | $-0.076$ | $\approx0.06$ | inf–sup only |
| P3 quad | 4 | $0.08$–$0.09$ | $>0$ | coercive ✅ |
| P3 tri, 1-ring | 1, 4 | negative | $\beta\to0$ ($8.8\times10^{-5}$ at $n=32$) | **unstable (Case C)** |
| P3 tri, 2-ring | 4 | $0.042$ | $0.054$ | coercive ✅ |
| P3 tri, 3-ring | 1, 4 | $0.067$–$0.198$ | $0.13$–$0.22$ | coercive, well-conditioned ✅ |

Interpretation:

1. For P2 at small $\eta_0$ the eliminated operator is **uniformly coercive**, so
   the energy theorem can be proven by the stronger coercivity route (not merely
   inf–sup).
2. Large $\eta_0$ amplifies the *indefinite* penalty, driving $\alpha_h<0$ while
   $\beta_h$ may remain positive — consistent with "penalty is not the stabilizer".
3. P3-tri instability (Case C) is **not** an oscillation mode of the flux; it is a
   **recovery conditioning** failure: the 1-ring patch is only marginally
   unisolvent ($\sigma_{\min}\approx1.2\times10^{-3}$), which drags $\beta_h\to0$.
   Enlarging the patch to 2–3 rings restores uniform coercivity.

## 6. Proof strategy and minimal stabilization

**Proof strategy (supported by the evidence):**
- *P2, small $\eta_0$:* prove uniform coercivity $\mathrm{sym}(G_h^{-1/2}A_hG_h^{-1/2})
  \succeq \alpha I$, $\alpha>0$, by (i) showing the diffusion part
  $\mathrm{sym}\,D_h$ is positive and bounded below on cell-average space (this
  requires a *discrete Poincaré / recovery-stability* argument relating the
  cell-average-difference test to the reconstructed gradient), and (ii) bounding
  $P_h$ by a small multiple of $\|v\|_{1,h}^2$ for $\eta_0$ below a threshold. This
  is **open** as a proof; the numerics establish the constants but not the theorem.
- *P3-tri:* enlarge the recovery patch (2–3 rings) so Assumption A3 (uniform
  spectral bound $c_0>0$) actually holds; then the same strategy applies.

**Minimal stabilization** (keeps: one cell-average unknown, local conservation,
compact stencil, high-order reproduction, a single linear system):
- Enforce `min_rings ≥ 2` (ideally 3) in the recovery for degree $k=3$ on
  triangles; equivalently tighten the recovery unisolvency tolerance
  (`Recovery.tol`, currently $10^{-10}$, too loose). Cost: a bounded, slightly
  wider stencil (2-ring $\approx19$ cells, 3-ring more), still $h$-independent.
- Keep $\eta_0$ small ($\in\{1,4\}$) so the indefinite penalty does not overwhelm
  the diffusion main part.
- No flux change is required: the instability is a recovery-conditioning artifact,
  not an oscillation mode of the scheme.

**Not recommended:** forcing a SIPG-style coercivity proof with large $\eta_0$ —
the numerics refute that mechanism (large $\eta_0$ destroys coercivity).
