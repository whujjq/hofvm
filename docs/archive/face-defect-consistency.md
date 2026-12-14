> **SUPERSEDED（2026-12-15 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# P2 Face-Defect and Global Residual Consistency (Gate-2 CONSISTENCY half)

This document derives, with correct $h$-powers and an explicit trace/duality
step, the three results that make up the consistency half of the error analysis
for the compact high-order finite volume scheme of `paper/main.tex` (§3), in
the **P2 ($k=2$)** setting:

- **Task 1** — the P2 face-defect estimate $|D_\sigma|\le C h^3 |u|_{W^{3,\infty}(\omega_\sigma)}$;
- **Task 2** — the cell-average-difference estimate;
- **Task 3** — the global residual consistency theorem $|\mathcal R_h(u;w_h)|\le C h^2 |u|_{W^{3,\infty}(\Omega)}\|w_h\|_{1,h}$.

The last section gives ready-to-integrate LaTeX for the affected parts of
`paper/main.tex` §3. Nothing here modifies the paper or production code, and
nothing is pushed.

---

## 0. Setting, notation, and inputs

We fix the **P2 reconstruction, $k=2$**, on a **uniform Cartesian** mesh of
$\Omega=(0,1)^2$ with **constant SPD $\Lambda=I$** and **homogeneous Dirichlet**
data $g=0$; the results below are stated for this case, with the general-degree
version recorded in §4 (matching the paper's `eq:wpreg`, which is $W^{k+1,\infty}$).

- Each cell $K$ carries the cell average $u_K$ plus recovered moments
  (gradient $m_K$, Hessian $H_K$), closed by a $3\times3$-patch least-squares fit
  (`eq:lsq`--`eq:moments`).
- The **mean-preserving reconstruction** is
  $$
  p_K(x)=u_K-\tfrac12\operatorname{tr}(H_K\Sigma_K)+m_K\cdot\xi+\tfrac12\xi^\top H_K\xi,
  \qquad \nabla p_K(x)=m_K+H_K\xi,
  $$
  with $\int_K p_K\,dx/|K|=u_K$ (`eq:recon2`, `eq:mean`).
- The **single-valued face flux** (`eq:flux`, `eq:fluxb`) is
  $$
  \widehat F_{K,\sigma}(p)
    = -\int_\sigma \{\!\{\Lambda\nabla p\}\!\}\cdot n\,ds
      + \eta_\sigma\int_\sigma [\![p]\!]\,ds,
  \qquad
  \eta_\sigma = \eta_0\,\sigma_{\max}(\Lambda)/h_\sigma \simeq h^{-1},
  $$
  where the single-point form $|\sigma|\,\{\!\{\Lambda\nabla p\}\!\}\cdot n$ and
  $|\sigma|\,\eta_\sigma[p]$ of `eq:flux` coincides with the integral form above
  because (i) the analysis assumes **exact face integration**
  (Remark `rem:quadrature`) and (ii) for $k=2$ the normal gradient
  $\{\!\{\Lambda\nabla p\}\!\}\cdot n$ is *affine* along the face, so the midpoint
  rule is exact. For a boundary face the average $\{\!\{\cdot\}\!\}$ is replaced by
  the one-sided value and $[\![p]\!]=p_K-g$.
- $I_h u$ denotes the reconstruction from the **exact** cell averages of $u$.
- $\omega_\sigma$ (resp. $\omega_K$) is the union of the reconstruction patches of
  the cells touching the face $\sigma$ (resp. the patch of cell $K$), of uniformly
  bounded diameter.

**Regularity.** The flux-consistency analysis uses the *pointwise* regularity
$$
u\in W^{3,\infty}(\Omega) \qquad\text{(`eq:wpreg` with $k=2$)} .
$$

**Pointwise reconstruction inputs.** Under $u\in W^{3,\infty}$ the reconstruction
satisfies the $L^\infty$ analogues of `eq:approx-local`:
$$
\|u-I_h u\|_{L^\infty(K)} \le C h^{3}\,|u|_{W^{3,\infty}(\omega_K)},
\qquad
\|\nabla(u-I_h u)\|_{L^\infty(K)} \le C h^{2}\,|u|_{W^{3,\infty}(\omega_K)} .
\tag{PI}
$$
These are the pointwise (Taylor-with-integral-remainder) version of the moment
bound `eq:momenta` ($|d_{K,\alpha}-\partial^\alpha\pi_Ku(x_K)|=O(h^{3-|\alpha|})$),
combined with the kernels $\xi^\alpha-M_{K,\alpha}$ of size $h^{|\alpha|}$ (and
$h^{|\alpha|-1}$ after one gradient). They **require** $W^{3,\infty}$; under
$H^3$ alone the best available are the $L^2$ bounds of `eq:approx-local`,
$$
\|u-I_hu\|_{L^2(K)}\le Ch^{3}|u|_{H^3(\omega_K)},\qquad
\|\nabla(u-I_hu)\|_{L^2(K)}\le Ch^{2}|u|_{H^3(\omega_K)},
\tag{PI2}
$$
which supply only *trace* control on faces (one order worse pointwise), cf.
§1.3.

> **Honest disclosure (hypothesis gap).** (PI) is not a consequence of
> Assumption `as:approx` as written, which is $H^3$-based and produces $L^2$
> (not $L^\infty$) bounds. The $O(h^3)$ face defect therefore genuinely requires
> the *pointwise* bound (PI); this is exactly the content of `eq:wpreg`, and it
> is stated here as an input rather than smuggled in. See §5, item (F1).

Throughout $C$ is a generic constant independent of $h, K, \sigma$; its value
may change at each occurrence. $\fint_\sigma v := \frac1{|\sigma|}\int_\sigma v\,ds$
and $\bar v_K:=\frac1{|K|}\int_K v\,dx$.

---

## 1. Task 1 — the P2 face-defect estimate

### Proposition 1 (face defect).

For an interior face $\sigma=K|L$ let
$$
D_\sigma := \widehat F_{K,\sigma}(I_h u) + \int_\sigma \Lambda\nabla u\cdot n\,ds,
\qquad n \text{ oriented from } K \text{ to } L,
$$
and for a boundary face $\sigma\subset\partial K$ let
$$
D_\sigma := \widehat F_{K,\sigma}(I_h u) + \int_\sigma \Lambda\nabla u\cdot n\,ds,
\qquad n \text{ the outward normal of } K .
$$
If $u\in W^{3,\infty}(\Omega)$ then
$$
|D_\sigma| \le C\,h^{3}\,|u|_{W^{3,\infty}(\omega_\sigma)} .
\tag{1}
$$
Under only $u\in H^{3}(\Omega)$ the available bound is one order weaker,
$$
|D_\sigma| \le C\,h^{2}\,|u|_{H^{3}(\omega_\sigma)} .
\tag{1-H}
$$
In particular, **the $O(h^3)$ bound is not attainable under $H^3$ alone.**

### Proof of Proposition 1.

Decompose $D_\sigma = D_\sigma^{\mathrm{diff}} + D_\sigma^{\mathrm{pen}}$.

#### (i) Diffusion part.

The diffusion defect is the difference between the discrete diffusion flux and
the exact flux. Since $\Lambda\nabla u$ is continuous across $\sigma$
($u\in W^{3,\infty}\subset C^1$, $\Lambda=I$), we have
$\{\!\{\Lambda\nabla u\}\!\}=\Lambda\nabla u$ on $\sigma$, and hence
$$
D_\sigma^{\mathrm{diff}}
= -\int_\sigma \{\!\{\Lambda\nabla I_h u\}\!\}\cdot n\,ds
  + \int_\sigma \Lambda\nabla u\cdot n\,ds
= \int_\sigma \{\!\{\Lambda\nabla(u-I_h u)\}\!\}\cdot n\,ds .
$$
(On a boundary face the average is replaced by the one-sided value; the
identity becomes $D_\sigma^{\mathrm{diff}}=\int_\sigma\Lambda\nabla(u-I_hu)\cdot n\,ds$.)

Bounding pointwise and using the trace of an $L^\infty$ bound,
$$
\begin{aligned}
|D_\sigma^{\mathrm{diff}}|
&\le \int_\sigma \bigl|\{\!\{\Lambda\nabla(u-I_hu)\}\!\}\cdot n\bigr|\,ds
\le |\sigma|\,\lambda_{\max}\,
  \bigl\|\nabla(u-I_hu)\bigr\|_{L^\infty(\sigma)} \\
&\le |\sigma|\,\lambda_{\max}
  \Bigl(\|\nabla(u-I_hu)\|_{L^\infty(K)}
      +\|\nabla(u-I_hu)\|_{L^\infty(L)}\Bigr) \\
&\le C\,|\sigma|\cdot h^{2}\,|u|_{W^{3,\infty}(\omega_\sigma)}
= \underbrace{O(h)}_{|\sigma|}\cdot\underbrace{O(h^2)}_{\nabla\text{-error}}
= O(h^{3})\,|u|_{W^{3,\infty}(\omega_\sigma)} .
\end{aligned}
$$
**Regularity used:** the pointwise gradient bound
$\|\nabla(u-I_hu)\|_{L^\infty(K)}\le Ch^2|u|_{W^{3,\infty}(\omega_K)}$ from
(PI) — this needs $W^{3,\infty}$.

#### (ii) Penalty part.

The penalty defect is $\eta_\sigma\int_\sigma[\![I_hu]\!]\,ds$. Since $u$ is
continuous across $\sigma$ ($u\in W^{3,\infty}\subset C^0$) and equals $g$ on
$\partial\Omega$, we have $[\![I_hu]\!]=[\![I_hu-u]\!]$ on every face (with
$I_hu-u$ understood one-sided on the boundary). Hence, pointwise,
$$
\|[\![I_hu]\!]\|_{L^\infty(\sigma)}
\le \|u-I_hu\|_{L^\infty(K)}+\|u-I_hu\|_{L^\infty(L)}
\le C\,h^{3}\,|u|_{W^{3,\infty}(\omega_\sigma)},
$$
and therefore
$$
|D_\sigma^{\mathrm{pen}}|
= \eta_\sigma\Bigl|\int_\sigma[\![I_hu]\!]\,ds\Bigr|
\le \eta_\sigma\,|\sigma|\,\|[\![I_hu]\!]\|_{L^\infty(\sigma)}
= \underbrace{O(h^{-1})}_{\eta_\sigma}\cdot\underbrace{O(h)}_{|\sigma|}
  \cdot\underbrace{O(h^{3})}_{\text{jump}}
= O(h^{3})\,|u|_{W^{3,\infty}(\omega_\sigma)} .
$$
**Regularity used:** the pointwise function bound
$\|u-I_hu\|_{L^\infty(K)}\le Ch^3|u|_{W^{3,\infty}(\omega_K)}$ from (PI) —
again $W^{3,\infty}$.

Combining (i) and (ii) gives (1).

### 1.3 Why $O(h^3)$ fails under $H^3$ (the trace step, stated exactly).

Under $u\in H^3$ only, (PI) is unavailable; the best control on the face is the
**discrete trace inequality** applied to $v=\nabla(u-I_hu)$:
$$
\|v\|_{L^2(\sigma)}
\le C\Bigl(h^{-1/2}\|v\|_{L^2(K\cup L)} + h^{1/2}\|\nabla v\|_{L^2(K\cup L)}\Bigr).
$$
With (PI2): $\|v\|_{L^2(K\cup L)}=\|\nabla(u-I_hu)\|_{L^2(K\cup L)}=O(h^2)$ and
$\|\nabla v\|_{L^2(K\cup L)}=\|\nabla^2(u-I_hu)\|_{L^2(K\cup L)}=O(h)$ (the
Hessian of the reconstruction approximates $\nabla^2 u\in H^1$ to order $h$),
so
$$
\|\nabla(u-I_hu)\|_{L^2(\sigma)}
\le C\bigl(h^{-1/2}h^2 + h^{1/2}h\bigr)|u|_{H^3}
= C\,h^{3/2}\,|u|_{H^3},
$$
and hence the diffusion defect only closes at
$$
|D_\sigma^{\mathrm{diff}}|
\le |\sigma|^{1/2}\,\lambda_{\max}\,\|\nabla(u-I_hu)\|_{L^2(\sigma)}
= \underbrace{O(h^{1/2})}_{|\sigma|^{1/2}}\cdot\underbrace{O(h^{3/2})}_{\text{trace}}
= O(h^{2})\,|u|_{H^3}.
$$
Likewise the penalty part uses
$\|[\![I_hu]\!]\|_{L^2(\sigma)}=\|[\![I_hu-u]\!]\|_{L^2(\sigma)}=O(h^{5/2})$
(the trace of the $O(h^3)$ $L^2$ error), giving
$$
|D_\sigma^{\mathrm{pen}}|
\le \eta_\sigma|\sigma|^{1/2}\|[\![I_hu]\!]\|_{L^2(\sigma)}
= \underbrace{O(h^{-1})}_{\eta_\sigma}\cdot\underbrace{O(h^{1/2})}_{|\sigma|^{1/2}}
  \cdot\underbrace{O(h^{5/2})}_{\text{jump trace}}
= O(h^{2})\,|u|_{H^3}.
$$
Both parts are $O(h^2)$ under $H^3$, which is (1-H). The missing ingredient for
$O(h^3)$ is precisely a *pointwise* (flux-level) bound, cf. §5 (F2).

| term | regularity that yields $O(h^3)$ | order under $H^3$ alone |
|---|---|---|
| diffusion $\int_\sigma\{\!\{\Lambda\nabla(u-I_hu)\}\!\}\cdot n$ | $W^{3,\infty}$: $\|\nabla(u-I_hu)\|_{L^\infty(\sigma)}=O(h^2)$ | $O(h^2)$ (trace gives $O(h^{3/2})$ on $\sigma$) |
| penalty $\eta_\sigma\int_\sigma[\![I_hu]\!]$ | $W^{3,\infty}$: $\|[\![I_hu]\!]\|_{L^\infty(\sigma)}=O(h^3)$ | $O(h^2)$ (trace gives $O(h^{5/2})$ on $\sigma$) |

---

## 2. Task 2 — the cell-average-difference estimate

This is the paper's `lem:celldiff`; we prove it with the Poincaré/trace
constants and their $h$-scaling made explicit. It holds for *any*
$w\in H^1(\T_h)$ (a fortiori for the reconstructed space $X_h$; the
"reconstructed polynomial space" qualifier is only that the relevant object is
the cell average $\bar w_K$, which for $X_h$ is exactly the conserved unknown).

### Proposition 2 (cell-average difference).

There is $C$ independent of $h$ such that:

**(i) interior.** For every face $\sigma=K|L$ and every
$w\in H^1(K)\times H^1(L)$,
$$
|\bar w_K-\bar w_L|
\le C\Bigl(\|\nabla w\|_{L^2(K)}+\|\nabla w\|_{L^2(L)}
  + h_\sigma^{-1/2}\|[\![w]\!]\|_{L^2(\sigma)}\Bigr) .
\tag{2}
$$

**(ii) boundary (homogeneous data).** For every face $\sigma\subset\partial K$,
$$
|\bar w_K|
\le C\Bigl(\|\nabla w\|_{L^2(K)} + h_\sigma^{-1/2}\|[\![w]\!]\|_{L^2(\sigma)}\Bigr),
\qquad [\![w]\!]=w_K \text{ on } \sigma .
\tag{2b}
$$

### Proof of Proposition 2.

**(i)** Use the three-term decomposition
$$
\bar w_K-\bar w_L
= \underbrace{\bigl(\bar w_K-\fint_\sigma w_K\bigr)}_{(a)}
 +\underbrace{\bigl(\fint_\sigma w_K-\fint_\sigma w_L\bigr)}_{(b)}
 +\underbrace{\bigl(\fint_\sigma w_L-\bar w_L\bigr)}_{(c)} .
$$

**Terms (a), (c):** since $\fint_\sigma\bar w_K=\bar w_K$,
$$
|\bar w_K-\fint_\sigma w_K|
=\Bigl|\fint_\sigma(\bar w_K-w_K)\,ds\Bigr|
\le |\sigma|^{-1/2}\,\|\bar w_K-w_K\|_{L^2(\sigma)} .
$$
Apply the **discrete trace inequality** on $K$ to $v=w_K-\bar w_K$:
$$
\|v\|_{L^2(\sigma)}
\le C_{\mathrm{tr}}\Bigl(h_K^{-1/2}\|v\|_{L^2(K)}+h_K^{1/2}\|\nabla v\|_{L^2(K)}\Bigr),
$$
and the **Poincaré inequality** (mean-zero on $K$) $\|v\|_{L^2(K)}=\|w_K-\bar
w_K\|_{L^2(K)}\le C_P\,h_K\|\nabla w\|_{L^2(K)}$ with $\nabla v=\nabla w$:
$$
\|\bar w_K-w_K\|_{L^2(\sigma)}
\le C_{\mathrm{tr}}\bigl(h_K^{-1/2}\cdot C_P h_K + h_K^{1/2}\bigr)\|\nabla w\|_{L^2(K)}
= C_{\mathrm{tr}}(C_P+1)\,h_K^{1/2}\,\|\nabla w\|_{L^2(K)} .
$$
Hence
$$
|\bar w_K-\fint_\sigma w_K|
\le C_{\mathrm{tr}}(C_P+1)\,|\sigma|^{-1/2}h_K^{1/2}\,\|\nabla w\|_{L^2(K)}
= C\,\|\nabla w\|_{L^2(K)},
$$
because the face length scales like the cell size, $|\sigma|\asymp h_K$, so
$|\sigma|^{-1/2}h_K^{1/2}=O(1)$. **$h$-scaling stated explicitly:** the
Poincaré constant is $C_P h_K$ (diameter $h_K$, $C_P$ shape-dependent); the
trace constant is $C_{\mathrm{tr}}(h_K^{-1/2}\|\cdot\|_{L^2(K)}
+h_K^{1/2}\|\cdot\|_{H^1(K)})$; the two $h$-powers cancel against
$|\sigma|^{-1/2}=O(h_K^{-1/2})$ to leave an $O(1)$ constant.

**Term (b):**
$$
\fint_\sigma w_K-\fint_\sigma w_L
=\fint_\sigma(w_K-w_L)\,ds
=\fint_\sigma[\![w]\!]\,ds,
\qquad
\Bigl|\fint_\sigma[\![w]\!]\,ds\Bigr|
\le |\sigma|^{-1/2}\|[\![w]\!]\|_{L^2(\sigma)}
= h_\sigma^{-1/2}\|[\![w]\!]\|_{L^2(\sigma)} .
$$
Combining (a),(b),(c) gives (2).

**(ii)** On a boundary face with $g=0$, decompose
$\bar w_K=(\bar w_K-\fint_\sigma w_K)+\fint_\sigma w_K$. The first term is
$O(1)\|\nabla w\|_{L^2(K)}$ exactly as in (a); the second is
$\fint_\sigma w_K=\fint_\sigma[\![w]\!]\,ds$ (since $[\![w]\!]=w_K$ there),
bounded by $h_\sigma^{-1/2}\|[\![w]\!]\|_{L^2(\sigma)}$. This gives (2b).

---

## 3. Task 3 — global residual consistency theorem

### 3.1 Flux-antisymmetry telescoping (sign-checked).

Recall the cell residual (`eq:cellresid`) and residual functional
(`eq:residual`):
$$
r_K=\sum_{\sigma\subset\partial K}\widehat F_{K,\sigma}(I_hu)-\int_K f\,dx,
\qquad
\mathcal R_h(u;w)=\sum_{K\in\T_h}\bar w_K\,r_K .
$$
By the divergence theorem,
$\int_K f\,dx=-\int_{\partial K}\Lambda\nabla u\cdot n\,ds
=-\sum_{\sigma\subset\partial K}\int_\sigma\Lambda\nabla u\cdot n\,ds$, so
$$
r_K=\sum_{\sigma\subset\partial K}D_{K,\sigma},
\qquad
D_{K,\sigma}:=\widehat F_{K,\sigma}(I_hu)+\int_\sigma\Lambda\nabla u\cdot n\,ds .
$$
For an interior face $\sigma=K|L$, set $D_\sigma:=D_{K,\sigma}$ (normal from $K$
to $L$). Since $\widehat F$ is antisymmetric (`eq:antisym`),
$\widehat F_{L,\sigma}=-\widehat F_{K,\sigma}$, and since $n_L=-n_K$,
$\int_\sigma\Lambda\nabla u\cdot n_L\,ds=-\int_\sigma\Lambda\nabla u\cdot n_K\,ds$,
we get $D_{L,\sigma}=-D_{K,\sigma}=-D_\sigma$. Summing over cells and grouping
interior pairs,
$$
\begin{aligned}
\mathcal R_h(u;w)
&=\sum_{K}\bar w_K\sum_{\sigma\subset\partial K}D_{K,\sigma} \\
&=\sum_{\sigma=K|L}\bigl(\bar w_K D_{K,\sigma}+\bar w_L D_{L,\sigma}\bigr)
  +\sum_{\sigma\subset\partial\Omega}\bar w_K D_{K,\sigma} \\
&=\sum_{\sigma=K|L}D_\sigma\,(\bar w_K-\bar w_L)
  +\sum_{\sigma\subset\partial\Omega}D_\sigma\,\bar w_K .
\end{aligned}
\tag{3}
$$
Every sign and orientation is checked: the interior pair contributes
$\bar w_KD_\sigma+\bar w_L(-D_\sigma)=D_\sigma(\bar w_K-\bar w_L)$, and the
boundary face contributes $\bar w_KD_\sigma$.

### 3.2 Combination (the $L^1$–$L^2$ duality step, explicit).

Insert (2) (with (2b) on the boundary, where $K\cup L$ is read as $K$) into (3):
$$
|\mathcal R_h(u;w)|
\le C\sum_{\sigma}|D_\sigma|\Bigl(\|\nabla w\|_{L^2(K\cup L)}
 + h_\sigma^{-1/2}\|[\![w]\!]\|_{L^2(\sigma)}\Bigr)
=: A + B .
$$

**Term $A$ (gradient part).** With the face bound (1), $|D_\sigma|\le Ch^3|u|_{W^{3,\infty}}$,
$$
A \le C h^3\,|u|_{W^{3,\infty}(\Omega)}
   \sum_{\sigma}\|\nabla w\|_{L^2(K\cup L)} .
$$
By the bounded-overlap property (each cell lies in $O(1)$ faces) and the
Cauchy–Schwarz inequality over the $N=O(h^{-2})$ cells (quasi-uniform 2D mesh),
$$
\sum_{\sigma}\|\nabla w\|_{L^2(K\cup L)}
\le C\sum_{K}\|\nabla w\|_{L^2(K)}
\le C\Bigl(\sum_K 1\Bigr)^{1/2}
   \Bigl(\sum_K\|\nabla w\|^2_{L^2(K)}\Bigr)^{1/2}
= C\,N^{1/2}\,\|\nabla w\|_{L^2(\Omega)}
\le C\,h^{-1}\,\|\nabla w\|_{L^2(\Omega)} .
$$
Hence
$$
A \le C h^{3}\cdot h^{-1}\,|u|_{W^{3,\infty}(\Omega)}\|\nabla w\|_{L^2(\Omega)}
\le C h^{2}\,|u|_{W^{3,\infty}(\Omega)}\,\|w\|_{1,h},
$$
using $\lambda_{\min}^{1/2}\|\nabla w\|_{L^2(\Omega)}\le\|w\|_{1,h}$ (`eq:enorm`).

**Term $B$ (jump part).** With $h_\sigma^{-1/2}\le Ch^{-1/2}$ and (1),
$$
B \le C h^{3}\,h^{-1/2}\,|u|_{W^{3,\infty}(\Omega)}
   \sum_\sigma \|[\![w]\!]\|_{L^2(\sigma)}
= C h^{5/2}\,|u|_{W^{3,\infty}(\Omega)}\sum_\sigma\|[\![w]\!]\|_{L^2(\sigma)} .
$$
The $L^1(\sigma)$–$L^2(\sigma)$ duality is
$$
\sum_\sigma\|[\![w]\!]\|_{L^2(\sigma)}
=\sum_\sigma\eta_\sigma^{-1/2}\,\eta_\sigma^{1/2}\|[\![w]\!]\|_{L^2(\sigma)}
\le \Bigl(\sum_\sigma\eta_\sigma^{-1}\Bigr)^{1/2}
   \Bigl(\sum_\sigma\eta_\sigma\|[\![w]\!]\|^2_{L^2(\sigma)}\Bigr)^{1/2} .
$$
Since $\eta_\sigma=\eta_0/h_\sigma\ge c\,\eta_0\,h^{-1}$ with $O(h^{-2})$ faces,
$$
\sum_\sigma\eta_\sigma^{-1}\le C\,h^{-2}\cdot (h/\eta_0)=C\,h^{-1},
\qquad
\Bigl(\sum_\sigma\eta_\sigma^{-1}\Bigr)^{1/2}\le C\,h^{-1/2},
$$
while $\bigl(\sum_\sigma\eta_\sigma\|[\![w]\!]\|^2_{L^2(\sigma)}\bigr)^{1/2}
\le\|w\|_{1,h}$. Therefore
$$
B \le C h^{5/2}\cdot h^{-1/2}\,|u|_{W^{3,\infty}(\Omega)}\,\|w\|_{1,h}
= C h^{2}\,|u|_{W^{3,\infty}(\Omega)}\,\|w\|_{1,h} .
$$

Both $A$ and $B$ are $O(h^2)$, and we obtain the theorem.

### Theorem 3 (global residual consistency, P2).

Let $u\in W^{3,\infty}(\Omega)$ and let the reconstruction satisfy (PI). Then
$$
|\mathcal R_h(u;w_h)|
\le C\,h^{2}\,|u|_{W^{3,\infty}(\Omega)}\,\|w_h\|_{1,h}
\qquad\forall w_h\in X_h .
\tag{4}
$$
Under only $u\in H^3(\Omega)$ the available bound is
$$
|\mathcal R_h(u;w_h)|
\le C\,h\,|u|_{H^{3}(\Omega)}\,\|w_h\|_{1,h} .
\tag{4-H}
$$

**Why $h^2$ and not $h^3$.** Each face defect is $O(h^3)$ (Proposition 1), but
it is tested against the *cell-average difference*, not against $\|w\|_{1,h}$
directly. The gradient channel loses one power through the $L^1$–$L^2$ duality
$\sum_\sigma\|\nabla w\|_{L^2(K\cup L)}\le Ch^{-1}\|\nabla w\|_{L^2(\Omega)}$
($O(h^{-2})$ faces, each of size $O(1)$ in an $L^2$-sum): $O(h^3)\cdot
O(h^{-1})=O(h^2)$. The jump channel is not binding: $O(h^{5/2})\cdot
O(h^{-1/2})=O(h^2)$. Both channels saturate at $h^2$, so the global residual is
$O(h^2)$ — one order below the per-face $O(h^3)$.

*(General degree $k$: the identical argument gives
$|\mathcal R_h(u;w_h)|\le Ch^k\|u\|_{W^{k+1,\infty}(\Omega)}\|w_h\|_{1,h}$
under $W^{k+1,\infty}$, and $Ch^{k-1}\|u\|_{H^{k+1}}\|w_h\|_{1,h}$ under
$H^{k+1}$; see §4.)*

---

## 4. Ready-to-integrate LaTeX for `paper/main.tex` §3

The blocks below replace / augment the corresponding parts of §3. They use the
paper's existing macros ($\Fhat,\ngh,\avg,\jmp,\snorm,\norm$). If
$\fint$ is not defined, add to the preamble
`\newcommand{\fint}{\mathop{\text{--}\mkern-4mu\int}\nolimits}` (or write the
integral averages explicitly as below). The statements are written for general
$k$ (so they drop into the paper unchanged) and specialise to $k=2$ as in
§§1–3 above.

### 4.1 New face-defect lemma (insert after `lem:localresid`)

```latex
\begin{lemma}[face defect]\label{lem:facedefect}
For each face $\sigma\subset\partial K$ define the oriented flux defect
\begin{equation}
  D_{K,\sigma}=\Fhat_{K,\sigma}(I_hu)+\int_\sigma\Lambda\nabla u\cdot n\,ds,
  \label{eq:facedef}
\end{equation}
where $n$ is the outward normal of $K$; for $\sigma=K|L$ set $D_\sigma=D_{K,\sigma}$.
Under \eqref{eq:wpreg} there is $C$ independent of $h$ such that
\begin{equation}
  |D_\sigma|\le C h^{k+1}\norm{u}_{W^{k+1,\infty}(\omega_\sigma)}
  \qquad\forall\sigma\in\E_h .
  \label{eq:facedefest}
\end{equation}
Under only $u\in H^{k+1}(\omega_\sigma)$ the available bound is one order weaker,
\begin{equation}
  |D_\sigma|\le C h^{k}\snorm{u}_{H^{k+1}(\omega_\sigma)} .
\end{equation}
\end{lemma}

\begin{proof}
Write $D_\sigma=D_\sigma^{\mathrm{diff}}+D_\sigma^{\mathrm{pen}}$ with
\begin{equation}
  D_\sigma^{\mathrm{diff}}
   =\int_\sigma\{\!\{\Lambda\nabla(u-I_hu)\}\!\}\cdot n\,ds,
  \qquad
  D_\sigma^{\mathrm{pen}}=\eta_\sigma\int_\sigma\jmp{I_hu}\,ds,
\end{equation}
(the average replaced by the one-sided value on $\partial\Omega$; for $k=2$ the
single-point flux of \eqref{eq:flux} coincides with this integral form since
$\{\!\{\Lambda\nabla p\}\!\}\cdot n$ is affine on $\sigma$). Since
$u\in W^{k+1,\infty}$ is $C^1$, $\{\!\{\Lambda\nabla u\}\!\}=\Lambda\nabla u$ on
$\sigma$ and $\jmp{I_hu}=\jmp{I_hu-u}$. Under \eqref{eq:wpreg},
$\nabla(u-I_hu)=O(h^k)$ and $\jmp{I_hu-u}=O(h^{k+1})$ pointwise on $\sigma$
(the pointwise, $W^{k+1,\infty}$ analogue of \eqref{eq:approx-local}), hence
\begin{equation}
  |D_\sigma^{\mathrm{diff}}|\le|\sigma|\,\lambda_{\max}
    \norm{\nabla(u-I_hu)}_{L^\infty(\sigma)}
    =O(h)\cdot O(h^k)=O(h^{k+1}),
\end{equation}
\begin{equation}
  |D_\sigma^{\mathrm{pen}}|\le\eta_\sigma|\sigma|
    \norm{\jmp{I_hu}}_{L^\infty(\sigma)}
    =O(h^{-1})\cdot O(h)\cdot O(h^{k+1})=O(h^{k+1}).
\end{equation}
Under $H^{k+1}$ alone the pointwise bounds fail; the discrete trace inequality
gives $\norm{\nabla(u-I_hu)}_{L^2(\sigma)}=O(h^{k-1/2})$ and
$\norm{\jmp{I_hu}}_{L^2(\sigma)}=O(h^{k+1/2})$, so both parts drop to
$O(h^k)$ (the diffusion part is the binding one).
\end{proof}
```

### 4.2 Corrected `lem:localresid` (cite the face-defect lemma)

```latex
\begin{lemma}[local cell residual]\label{lem:localresid}
Under Assumptions \ref{as:ellip}--\ref{as:approx} and \eqref{eq:wpreg}, the cell
residual \eqref{eq:cellresid} satisfies
\begin{equation}
  |r_K|\le C h^{k+1}\norm{u}_{W^{k+1,\infty}(\omega_K)} .
  \label{eq:localresid}
\end{equation}
Under only $u\in H^{k+1}(\omega_K)$ the available bound is one order weaker,
$|r_K|\le C h^{k}\snorm{u}_{H^{k+1}(\omega_K)}$.
\end{lemma}

\begin{proof}
By the divergence theorem $r_K=\sum_{\sigma\subset\partial K}D_{K,\sigma}$ with
$D_{K,\sigma}$ as in Lemma~\ref{lem:facedefect}. With $O(1)$ faces per cell,
\eqref{eq:localresid} follows from \eqref{eq:facedefest}; the $H^{k+1}$ case
follows from the second bound of Lemma~\ref{lem:facedefect}.
\end{proof}
```

### 4.3 Corrected `lem:celldiff` (explicit Poincaré/trace scaling)

```latex
\begin{lemma}[cell-average difference]\label{lem:celldiff}
There is $C$ independent of $h$ such that for every interior face $\sigma=K|L$
and every $w\in H^1(K)\times H^1(L)$,
\begin{equation}
  |\bar w_K-\bar w_L|\le C\Bigl(\norm{\nabla w}_{L^2(K)}+\norm{\nabla w}_{L^2(L)}
  +h_\sigma^{-1/2}\norm{\jmp{w}}_{L^2(\sigma)}\Bigr),
  \label{eq:celldiff}
\end{equation}
and on a boundary face $\sigma\subset\partial K$ (homogeneous data),
\begin{equation}
  |\bar w_K|\le C\Bigl(\norm{\nabla w}_{L^2(K)}
  +h_\sigma^{-1/2}\norm{\jmp{w}}_{L^2(\sigma)}\Bigr).
\end{equation}
\end{lemma}

\begin{proof}
For the interior face split
$\bar w_K-\bar w_L=\bigl(\bar w_K-\fint_\sigma w_K\bigr)
+\bigl(\fint_\sigma w_K-\fint_\sigma w_L\bigr)
+\bigl(\fint_\sigma w_L-\bar w_L\bigr)$.
The two side terms are handled by Poincar\'e plus a discrete trace inequality:
with the Poincar\'e constant $C_P h_K$ and the trace constant
$C_{\mathrm{tr}}(h_K^{-1/2}\|\cdot\|_{L^2(K)}+h_K^{1/2}\|\cdot\|_{H^1(K)})$,
\begin{equation}
  \bigl|\bar w_K-\fint_\sigma w_K\bigr|
  \le|\sigma|^{-1/2}\norm{w_K-\bar w_K}_{L^2(\sigma)}
  \le C\,|\sigma|^{-1/2}h_K^{1/2}\norm{\nabla w}_{L^2(K)}
  \le C\norm{\nabla w}_{L^2(K)},
\end{equation}
because $|\sigma|\asymp h_K$. The middle term is
$\fint_\sigma\jmp{w}\,ds$, bounded by
$|\sigma|^{-1/2}\norm{\jmp{w}}_{L^2(\sigma)}=h_\sigma^{-1/2}\norm{\jmp{w}}_{L^2(\sigma)}$.
The boundary case is the same with $\bar w_L$ replaced by $0$ and
$\jmp{w}=w_K$ on $\sigma$.
\end{proof}
```

### 4.4 Corrected `as:consistency` (full telescoping + duality + jump step)

```latex
\begin{assumption}[consistency in the discrete dual norm]\label{as:consistency}
Let $r_K$ and $\mathcal R_h(u;w_h)=\sum_K\bar w_K r_K$ be as in \eqref{eq:residual}.
Under \eqref{eq:wpreg} there is $C$ independent of $h$ such that
\begin{equation}
  |\mathcal R_h(u;w_h)|\le C h^k\norm{u}_{W^{k+1,\infty}(\Omega)}\norm{w_h}_{1,h}
  \qquad\forall w_h\in X_h .
  \label{eq:consistency}
\end{equation}
Under only $u\in H^{k+1}(\Omega)$ the available bound is one order weaker,
$|\mathcal R_h(u;w_h)|\le C h^{k-1}\snorm{u}_{H^{k+1}(\Omega)}\norm{w_h}_{1,h}$.
\end{assumption}

\begin{proof}[Proof (and reduction to Lemmas \ref{lem:facedefect}--\ref{lem:celldiff})]
By the divergence theorem $r_K=\sum_{\sigma\subset\partial K}D_{K,\sigma}$ and,
using the flux antisymmetry \eqref{eq:antisym} ($D_{L,\sigma}=-D_{K,\sigma}$ on
$\sigma=K|L$),
\begin{equation}
  \mathcal R_h(u;w)=\sum_{\sigma=K|L}D_\sigma(\bar w_K-\bar w_L)
  +\sum_{\sigma\subset\partial\Omega}D_\sigma\bar w_K .
  \label{eq:residual-face}
\end{equation}
Inserting Lemma~\ref{lem:celldiff} and Lemma~\ref{lem:facedefect},
\begin{equation}
  |\mathcal R_h(u;w)|\le C\sum_\sigma|D_\sigma|
  \Bigl(\norm{\nabla w}_{L^2(K\cup L)}+h_\sigma^{-1/2}\norm{\jmp{w}}_{L^2(\sigma)}\Bigr)
  =:A+B .
\end{equation}
For the gradient part, bounded overlap and Cauchy--Schwarz over the
$N=O(h^{-2})$ cells give the $L^1$--$L^2$ duality
\begin{equation}
  \sum_\sigma\norm{\nabla w}_{L^2(K\cup L)}
  \le C\sum_K\norm{\nabla w}_{L^2(K)}
  \le C\Bigl(\sum_K1\Bigr)^{1/2}\Bigl(\sum_K\norm{\nabla w}^2_{L^2(K)}\Bigr)^{1/2}
  \le C h^{-1}\norm{\nabla w}_{L^2(\Omega)},
\end{equation}
so $A\le Ch^{k+1}\cdot h^{-1}\norm{u}\norm{w}_{1,h}=Ch^k\norm{u}\norm{w}_{1,h}$.
For the jump part,
\begin{equation}
  \sum_\sigma|D_\sigma|h_\sigma^{-1/2}\norm{\jmp{w}}_{L^2(\sigma)}
  \le Ch^{k+1}h^{-1/2}\norm{u}\sum_\sigma\norm{\jmp{w}}_{L^2(\sigma)}
  \le Ch^{k+1/2}\norm{u}
    \Bigl(\sum_\sigma\eta_\sigma^{-1}\Bigr)^{1/2}
    \Bigl(\sum_\sigma\eta_\sigma\norm{\jmp{w}}^2_{L^2(\sigma)}\Bigr)^{1/2}
  \le Ch^{k+1/2}\cdot h^{-1/2}\norm{u}\norm{w}_{1,h}
  =Ch^k\norm{u}\norm{w}_{1,h},
\end{equation}
using $\sum_\sigma\eta_\sigma^{-1}=O(h^{-1})$. Hence \eqref{eq:consistency};
the $H^{k+1}$ case replaces $|D_\sigma|=O(h^{k+1})$ by $O(h^k)$, degrading the
bound by one order. (For $k=2$: $|D_\sigma|=O(h^3)$ but the $h^{-1}$ duality
step makes the global residual exactly $O(h^2)$, not $O(h^3)$.)
\end{proof}
```

> **Integration note.** Since the above proof *discharges* the consistency
> bound from the face-defect and cell-average-difference lemmas (both proven),
> `as:consistency` may optionally be promoted to a `proposition`; the paper
> keeps it as an assumption to mirror `as:infsup`, but the proof above shows it
> is not a free-standing hypothesis.

---

## 5. Report

**The three results (statements).**

1. **Face defect (Prop. 1, $k=2$).** For every face,
   $|D_\sigma|\le Ch^3|u|_{W^{3,\infty}(\omega_\sigma)}$ under $W^{3,\infty}$;
   under $H^3$ only $|D_\sigma|\le Ch^2|u|_{H^3(\omega_\sigma)}$. The diffusion
   part needs the pointwise gradient bound $\|\nabla(u-I_hu)\|_{L^\infty(\sigma)}
   =O(h^2)$; the penalty part needs the pointwise jump bound
   $\|[I_hu]\|_{L^\infty(\sigma)}=O(h^3)$. Both need $W^{3,\infty}$.
2. **Cell-average difference (Prop. 2).**
   $|\bar w_K-\bar w_L|\le C(\|\nabla w\|_{L^2(K)}+\|\nabla w\|_{L^2(L)}
   +h^{-1/2}\|[w]\|_{L^2(\sigma)})$; boundary
   $|\bar w_K|\le C(\|\nabla w\|_{L^2(K)}+h^{-1/2}\|[w]\|_{L^2(\sigma)})$.
   The Poincaré constant is $C_P h_K$; the trace constant
   $C_{\mathrm{tr}}(h_K^{-1/2}\|\cdot\|_{L^2(K)}+h_K^{1/2}\|\cdot\|_{H^1(K)})$;
   both combine with $|\sigma|^{-1/2}=O(h_K^{-1/2})$ to an $O(1)$ constant.
3. **Global residual consistency (Thm. 3).**
   $|\mathcal R_h(u;w_h)|\le Ch^2|u|_{W^{3,\infty}(\Omega)}\|w_h\|_{1,h}$;
   under $H^3$ only, $O(h)$.

**Final $h$-power of the global residual: $\boxed{h^2}$, not $h^3$.** Each face
defect is $O(h^3)$, but the cell-average-difference test loses one power via the
$L^1$–$L^2$ duality $\sum_\sigma\|\nabla w\|_{L^2(K\cup L)}\le Ch^{-1}
\|\nabla w\|_{L^2(\Omega)}$: $O(h^3)\cdot O(h^{-1})=O(h^2)$. The jump channel
($O(h^{5/2})\cdot O(h^{-1/2})=O(h^2)$) is not binding.

**Places where the proof genuinely needs an input (not hidden):**

- **(F1)** The pointwise reconstruction bounds (PI)
  ($\|u-I_hu\|_{L^\infty}=O(h^3)$, $\|\nabla(u-I_hu)\|_{L^\infty}=O(h^2)$) are
  *inputs*, not consequences of `as:approx` (which is $H^3$-based, $L^2$). They
  hold under $u\in W^{3,\infty}$ (Taylor with integral remainder). This is the
  content of `eq:wpreg`.
- **(F2)** Under $H^3$ alone the face defect genuinely cannot reach $O(h^3)$:
  the missing inequality is a *pointwise* flux bound
  $\int_\sigma\Lambda\nabla(u-\pi_Ku)\cdot n\,ds=O(h^3)|u|_{H^3}$, which is
  false — the $L^2(\sigma)$ norm of the gradient remainder is exactly
  $O(h^{3/2})$, giving $O(h^2)$ (the trace step of §1.3). The obstruction is
  intrinsic, not a proof artifact.
- **(F3)** The global step genuinely loses one power ($h^3\to h^2$): the
  $L^1$–$L^2$ duality over $O(h^{-2})$ faces is sharp, and no cancellation
  recovers the third power. This is why the energy/L$^2$ estimates of the paper
  are stated at order $h^k$ ($=h^2$), matching the measured P2 order 2.
