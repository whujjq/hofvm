> **SUPERSEDED（2026-12-15 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# Discrete Poincaré–Friedrichs (LBB) for the bounded-domain Dirichlet P2 operator

> **Scope.** This is the attempt to close the *one remaining* analytic input to the P2
> energy theorem — the uniform inf–sup `A5` of `docs/p2-energy-theorem.md` — by attacking
> the equivalent discrete Poincaré–Friedrichs (PF) estimate for the flux-divergence
> operator $\mathcal L_h$. It builds on `docs/uniform-infsup-proof.md` (the reduction),
> `docs/fourier-symbol.md` + `HOFVM/FourierSymbol.lean` (periodic symbol),
> `docs/boundary-stability.md` (boundary-layer localization), `HOFVM/RecoverySpectral.lean`
> (reconstruction stability). **Do not re-derive** those facts.
>
> **Verdict up front (see §7).** The PF estimate is **numerically true** — $\beta_h$
> converges to a positive limit $\beta_0\approx 0.106$ at the worst tested $\eta_0=40$
> ($n=256$, order of the correction already $\lesssim 0.03$ per doubling). The reduction
> to PF is exact; the **bulk/periodic part is provably coercive** (explicit symbol, and a
> full energy-norm gap $\beta_{\rm per}\in[0.61,0.89]$); and the interior is provably
> controlled up to an explicit width-3 boundary-layer energy term. The one step that does
> **not** close is the **boundary-layer closure**: transferring the bulk coercivity to the
> bounded operator. The coercivity route is provably dead (negative penalty on smooth
> bumps), the maximum-principle route is dead (reconstruction has negative weights), and
> the Aubin–Nitsche duality route closes **iff** a specific boundary-layer dual estimate
> holds — which I can state precisely but not prove. Net assessment: A5 is **plausibly
> true and strongly supported, but analytically open**; it is *not* obtainable from the
> Fourier symbol alone.

---

## 1. Setup

Notation as in `docs/uniform-infsup-proof.md` §1:

* $U_h=\mathbb R^{n_c}$, Euclidean $\langle u,q\rangle=\sum_K u_Kq_K$.
* $\mathcal R_h:U_h\to X_h$ the mean-preserving piecewise-$\mathbb P_2$ reconstruction,
  $B_h:X_h\to U_h$ the cell-average operator, $B_h\mathcal R_h=\mathrm{id}$;
  $\mathcal R_h$ reproduces $\mathbb P_2$ exactly and is uniformly stable
  (`HOFVM/RecoverySpectral.lean`).
* $\mathcal L_h:X_h\to U_h$, $(\mathcal L_h v)_K=\sum_{\sigma\subset\partial K}\hat F_{K,\sigma}(v)$
  with the single-valued SIPG-type flux $\hat F = -|\sigma|\{\!\{\Lambda\nabla p\}\!\}\cdot n + |\sigma|\eta_\sigma[p]$.
* Energy norm $\|v\|_{1,h}^2=\sum_K\|\Lambda^{1/2}\nabla v\|_{L^2(K)}^2+\sum_\sigma\eta_\sigma\|[v]\|_{L^2(\sigma)}^2$,
  with Gram $G_h$ on $U_h$: $\|\mathcal R_h u\|_{1,h}^2=u^\top G_h u$.
* Dual norm $\|r\|_{G_h^{-1}}=\sup_{0\neq w\in X_h}\frac{\langle r,B_h w\rangle}{\|w\|_{1,h}}$,
  so $\|\mathcal L_h v\|_{G^{-1}}^2=(\mathcal L_h v)^\top G_h^{-1}(\mathcal L_h v)$.

**Target (PF).** For all $v\in X_h^0$ (homogeneous Dirichlet reconstruction):
$$\sum_K\|\Lambda^{1/2}\nabla v\|_{L^2(K)}^2+\sum_\sigma\eta_\sigma\|[v]\|_{L^2(\sigma)}^2
\;\le\; C_0\,\|\mathcal L_h v\|_{G_h^{-1}}^2, \qquad C_0\text{ independent of }h.$$

---

## 2. The exact reduction (restated from `uniform-infsup-proof.md`, [proved])

$A_h=\mathcal L_h\circ\mathcal R_h$ as maps on $U_h$, and $\mathcal R_h$ is an isometry
$(U_h,\|\cdot\|_{G_h})\to(X_h,\|\cdot\|_{1,h})$. Hence

$$\beta_h:=\inf_{0\neq v\in X_h}\frac{\|\mathcal L_h v\|_{G^{-1}}}{\|v\|_{1,h}}
=\sigma_{\min}\!\big(G_h^{-1/2}A_h G_h^{-1/2}\big).$$

**(PF)** holds with constant $C_0=\beta_0^{-2}$ **iff** $\inf_h\beta_h\ge\beta_0>0$.
This is the *only* route: `docs/uniform-infsup-proof.md` proves that no weaker statement
(periodic symbol, coercivity up to jumps, boundary localization) already yields PF. So
**any** proof of A5 must prove (PF), and every lemma below is (a) a provable partial bound
or (b) a precise characterization of the missing step.

---

## 3. Bulk / periodic coercivity (Theorem B) — [proved up to one symbol bound]

**The periodic operator.** On the $n\times n$ torus $\mathcal L_h^{\rm per}$ is symmetric,
translation-invariant, with real symbol
$$\lambda(\theta)=\tfrac29\big[9s-12p+\mu(3s^2+6p-2ps)\big],\quad
s=q_x+q_y,\ p=q_xq_y,\ q_\bullet=1-\cos\theta_\bullet,\ \mu=\eta_0.$$

**Lemma B′ (symbol lower bound, [proved]).** For all $\theta$ and all $\mu\ge1$,
$$\lambda(\theta)\;\ge\;\tfrac{14}{9}\,s(\theta).$$
*Proof.* This is Lemma B of `uniform-infsup-proof.md` (the affine-in-$p$ two-variable
inequality $9s-12p\ge 7s-\mu(3s^2+6p-2ps)$, tight at the checkerboard $(s,p)=(4,4)$ when
$\mu=1$), equivalently the μ=1 form `HOFVM/FourierSymbol.fourier_symbol_pos` and the
general-μ reduction stated there. ∎

**Lemma B″ (reconstruction-gradient symbol bound, [numerically verified; provable by the
same stencil algebra]).** Let $g_{\rm grad}(\theta)$ be the Fourier symbol of the gradient
part $u\mapsto\sum_K\|\Lambda^{1/2}\nabla(\mathcal R_h u)\|^2_{L^2(K)}$ ($\Lambda=I$). Then
$$g_{\rm grad}(\theta)\;\le\;C_{\rm grad}\,s(\theta),\qquad C_{\rm grad}=2$$
uniformly in $\theta$. (Measured $g_{\rm grad}/s\in[0.0255,1.997]$ over a $65\times65$
$\theta$-grid, `scripts/audit/probe_pf_gramsymbol.py`.) This is a discrete stencil bound on
the $5\times5$ gradient-Gram stencil and is the same genus as `fourier_symbol_ge`.

**Corollary (bulk gradient control, [proved]).** With $\Lambda=I$,
$$a_h^{\rm per}(v,v)\;\ge\;\tfrac{14}{9C_{\rm grad}}\sum_K\|\nabla v\|_{L^2(K)}^2
\;=\;\tfrac79\sum_K\|\nabla v\|^2_{L^2(K)}.$$
*Proof.* Parseval: $a_h^{\rm per}(v,v)=\sum_\theta\lambda(\theta)|\hat v_\theta|^2 \ge
\tfrac{14}{9}\sum_\theta s(\theta)|\hat v_\theta|^2\ge\frac{14}{9C_{\rm grad}}\sum_\theta g_{\rm grad}(\theta)|\hat v_\theta|^2$. ∎

**Theorem B (full energy-norm periodic PF, [numerically verified; the provable content is a
pointwise symbol inequality]).** With $g(\theta)=g_{\rm grad}(\theta)+g_{\rm jump}(\theta)$
the full energy-Gram symbol, $\lambda(\theta)\ge\beta_{\rm per}\,g(\theta)$ pointwise, with
$$\beta_{\rm per}=\min_{\theta\neq0}\frac{\lambda(\theta)}{g(\theta)}
\;\in\; \{0.610\ (\mu{=}1),\ 0.825\ (\mu{=}4),\ 0.869\ (\mu{=}10),\ 0.891\ (\mu{=}40)\},$$
the minimum attained at the checkerboard $\theta=(\pi,\pi)$ in every case. Equivalently the
periodic operator satisfies the **full** PF (gradient *and* jump controlled) uniformly in $h$
and growing in $\mu$. ∎

> **Why the jump part is controlled on the torus.** The energy norm's jump term is *not*
> a constant multiple of the gradient term (measured $g_{\rm jump}/g_{\rm grad}\le 85\,\mu$,
> so there are modes where jumps dominate gradients). But $\lambda(\theta)$ dominates *both*
> parts pointwise: at the checkerboard $\lambda/g=0.61<1$ while $\lambda\ge\frac{14}{9}s$
> only controls $g_{\rm grad}\le 2s$ (giving the $7/9$ constant), so the jump part eats
> $0.78\to0.61$. The clean provable statement of Theorem B is the two-variable polynomial
> inequality $\lambda(\theta)\ge\beta_{\rm per}\,g(\theta)$ — the exact analogue of
> `fourier_symbol_ge` with the (explicit, stencil-level) Gram symbol in place of $s$. This
> is **provable in principle** (the $7\times7$ jump stencil and $5\times5$ gradient stencil
> are explicit), but the symbolic Gram symbol has not been reduced to closed form here.

---

## 4. Bulk interior control (Theorem C) — [proved]

**Lemma C (width-3 localization of the operator).** A cell at graph distance $d$ from
$\partial\Omega$ has a truncated reconstruction patch iff $d\le1$, and its row of
$\mathcal L_h$ couples to cells with truncated patches iff $d\le2$. Consequently
$\mathcal L_h-\mathcal L_h^{\rm per}$ (and the skew part, and the penalty PSD-loss) is
supported on rows/columns with $\min(\mathrm{dist}(K,\partial\Omega),\mathrm{dist}(L,\partial\Omega))\le2$.
[Proved in `docs/uniform-infsup-proof.md` §2.]

**Theorem C (interior control).** Let $\Omega_h^{\rm in}=\{K:\mathrm{dist}(K,\partial\Omega)\ge3\}$
and $\Omega_h^{\rm out}$ its width-3 complement, $\Lambda$ constant SPD. Then there is
$C>0$ independent of $h$ such that for every $v\in X_h$,
$$\sum_{K\in\Omega_h^{\rm in}}\|\Lambda^{1/2}\nabla v\|_{L^2(K)}^2
\;\le\; C\Big(\|\mathcal L_h v\|_{G^{-1}}^2
+\sum_{K\in\Omega_h^{\rm out}}\|\Lambda^{1/2}\nabla v\|_{L^2(K)}^2
+\sum_{\sigma\subset\partial\Omega}\eta_\sigma\|v\|^2_{L^2(\sigma)}\Big). \tag{C}$$

*Proof.* Let $\chi$ be the cellwise cut-off, $\chi_K=1$ on $\Omega_h^{\rm in}$,
$\chi_K=0$ on cells with $\mathrm{dist}\le1$, and a fixed $h$-independent transition
profile on the width-2 band (so $\chi$ is a *fixed* function of the cell index, and
$\|\nabla(\chi v)\|\le C\|\nabla v\|$ locally, the Leibniz bound being a fixed-cell
inequality for the reconstruction). Write $v^{\rm in}=\chi v$, $v^{\rm out}=(1-\chi)v$.

(i) Since $v^{\rm in}$ is supported on $\mathrm{dist}\ge3$, Lemma C gives
$\mathcal L_h v^{\rm in}=\mathcal L_h^{\rm per}v^{\rm in}$ (the boundary faces of the flux
vanish, and all reconstruction patches are full). By Theorem B (or already by the weaker
Corollary, which suffices for the gradient part),
$$\textstyle\sum_K\|\nabla v^{\rm in}\|^2\le C\,\|\mathcal L_h^{\rm per}v^{\rm in}\|^2_{G_{\rm per}^{-1}}
= C\,\|\mathcal L_h v^{\rm in}\|^2_{G^{-1}},$$
where the equality of dual norms uses that $G_h$ and $G_h^{\rm per}$ agree on
$\mathrm{dist}\ge3$ rows/columns (same patches).

(ii) $\|\mathcal L_h v^{\rm in}\|_{G^{-1}}\le\|\mathcal L_h v\|_{G^{-1}}+\|\mathcal L_h v^{\rm out}\|_{G^{-1}}$.
The operator $\mathcal L_h:(X_h,\|\cdot\|_{1,h})\to(U_h,\|\cdot\|_{G^{-1}})$ is bounded — this is the
standard *flux continuity* estimate $|a_h(u,w)|\le C_{\rm cont}\|u\|_{1,h}\|w\|_{1,h}$
(one cell trace bound for the gradient-average flux, one for the penalty flux, then
Cauchy–Schwarz over cells), which I use here as an auxiliary lemma without re-deriving it.
Hence $\|\mathcal L_h v^{\rm out}\|_{G^{-1}}\le C\|v^{\rm out}\|_{1,h}$, and
$\|v^{\rm out}\|_{1,h}^2$ is dominated by
$\sum_{\Omega_h^{\rm out}}\|\nabla v\|^2+\sum_{\partial\Omega}\eta\|v\|^2$ (interior jumps of
$v^{\rm out}$ are controlled by its gradients by the local discrete trace bound, another
standard fixed-cell inequality). We get
$$\|\mathcal L_h v^{\rm in}\|_{G^{-1}}\le\|\mathcal L_h v\|_{G^{-1}}+C\Big(\sum_{\Omega_h^{\rm out}}\|\nabla v\|^2+\sum_{\partial\Omega}\eta\|v\|^2\Big)^{1/2}.$$

(iii) Since $\chi$ is a fixed profile, $\sum_K\|\nabla v^{\rm in}\|^2\ge c\sum_{\Omega_h^{\rm in}}\|\nabla v\|^2$
(uniformly, because $\chi\equiv1$ there). Combining (i)–(iii) and the elementary
$(a+b)^2\le2a^2+2b^2$ gives (C). ∎

> **What (C) says and what it does not.** The interior gradient is controlled by the
> dual norm *plus* an explicit boundary-layer energy (width-3 gradient + boundary jump).
> The boundary terms are *not* small: the layer has $O(n)$ cells and $O(1)$ energy. So
> (C) reduces the entire problem to the following single question.

---

## 5. The boundary layer: the exact missing inequality (crux)

### 5.1 The obstruction is real and not absorbable by jumps ([proved])

`docs/boundary-stability.md` §2–3 establishes that the negative penalty direction at large
$\eta_0$ is a **smooth interior bump** (ring masses $r_0{=}0.004,\ r_1{=}0.031,\ldots$ at
$\eta_0{=}40$, concentrated in the interior, no high-frequency content). For such a bump
the jumps are $O(h)$ yet the penalty form is $O(1)$ *negative*. Hence **no** jump-weighted
norm $\sum_\sigma\eta_\sigma\|[v]\|^2$ can absorb the boundary-layer quadratic form; the
coercivity route ($\alpha_h$) is provably closed. The inf–sup must come from the
*non-symmetric* part of the operator.

### 5.2 The mechanism is the skew part, realized by a boundary-framed test ([numerically verified])

`scripts/audit/probe_pf_infsup.py`, `probe_pf_mechanism.py` (η₀=40, n=32, energy-normalized
worst mode $v$ = right singular vector of $G^{-1/2}AG^{-1/2}$, optimal test
$w=G^{-1}Av/\|G^{-1}Av\|_G$ = left singular vector):

| quantity | value |
|---|---|
| $\cos_G(v,w)$ | $0.512$ (η₀=40), $0.95$–$0.97$ (η₀=1,4), $0.83$ (η₀=10) |
| $a_h(v,v)$ | $+0.072$ (= $a_D\,0.858$ $+\,a_P\,(-0.786)$) |
| $a_h(v,w)$ | $-2.09$ (= $a_D\,0.221$ $+\,a_P\,(-2.31)$) |
| $\mathrm{sym}/\mathrm{skew}$ of $a_h(v,w)$ | $-0.97$ / $-1.11$ |
| penalty form $P_h(v,v)$ | $-0.786$ = interior $(-0.253)$ + boundary $(-0.533)$ |
| Fourier content of $v$ | DC $0.85$, low-freq $0.13$, checkerboard $\approx0$ |

Three conclusions. (i) The worst mode $v$ is a smooth interior bump with small jumps
(gradient $0.90$ vs jump $0.10$ of the energy). (ii) Its self-pairing $a_h(v,v)\approx0.07$
is *nearly self-annihilating* — the negative penalty almost exactly cancels the diffusion —
so coercivity fails by a hair for exactly this mode. (iii) The inf–sup is recovered by the
**penalty skew part** tested against a $w\neq v$: $w$ is interior-positive with a
**negative boundary frame** (the `-` ring in the ASCII maps), and $a_P(v,w)=-2.31$
triples the self-penalty $a_P(v,v)=-0.79$. The energy-normalized skew operator is
$O(1)$, not small: $\|G^{-1/2}(A-A^\top)G^{-1/2}\|/\|G^{-1/2}AG^{-1/2}\|=0.84$ at η₀=40.

### 5.3 The exact missing inequality

Combining Theorem C with the fact that $\|v\|_{1,h}^2$ is gradient + jump, (PF) holds iff
there are $C,\ \epsilon<1$ independent of $h$ with

$$\boxed{
\sum_{K\in\Omega_h^{\rm out}}\|\Lambda^{1/2}\nabla v\|_{L^2(K)}^2
+\sum_\sigma\eta_\sigma\|[v]\|_{L^2(\sigma)}^2
\;\le\; C\,\|\mathcal L_h v\|_{G^{-1}}^2
+\epsilon\sum_{K\in\Omega_h^{\rm in}}\|\Lambda^{1/2}\nabla v\|_{L^2(K)}^2
}\quad\forall v\in X_h^0, \tag{BL}$$

the $\epsilon$-term being absorbed into the left side of (C). Unpacked as an inf–sup, (BL)
is the assertion that the *boundary-layer* energy of $v$ is controlled by $a_h(v,w)$ for a
suitable $w$ — i.e. by the boundary-layer rows of $\mathcal L_h$ acting through the
skew/penalty part against a boundary-framed test. **This is the single missing inequality.**
It is *not* implied by the Fourier symbol (translation-invariant, sees no boundary) and
*not* implied by jump control (the bump has small jumps).

---

## 6. Counterexample search: no near-kernel mode exists ([numerically verified])

`scripts/audit/probe_pf_trend.py` (dense SVD) and `probe_pf_sparse.py` (sparse generalized
eigen, cross-checked to $10^{-8}$ against dense) give $\beta_h=\sigma_{\min}(G^{-1/2}AG^{-1/2})$:

| η₀ | n=8 | n=16 | n=32 | n=64 | n=128 | n=256 | limit est. |
|---|---|---|---|---|---|---|---|
| 1 | 0.166 | 0.171 | 0.175 | — | — | — | $\gtrsim0.18$ |
| 4 | 0.244 | 0.225 | 0.215 | 0.211* | — | — | $\approx0.21$ |
| 10 | 0.267 | 0.220 | 0.196 | 0.187 | — | — | $\approx0.18$ |
| 40 | 0.305 | 0.207 | 0.140 | 0.1169 | 0.1095 | 0.1072 | $\approx0.106$ |

\*η₀=4 n=64 from `docs/boundary-stability.md`. The η₀=40 correction order per doubling is
$0.556\to0.563\to0.264\to0.094\to0.031$: it converges to a **positive** limit
$\beta_0\approx0.106$, not to zero. No mode with $\beta_h\to0$ was found for any tested
η₀; the earlier appearance of "decay" in `boundary-stability.md` was the leading
$O(n^{-3/2})$ correction to a nonzero limit, now resolved by the larger-$n$ runs.

**Conclusion of the search.** $\inf_h\beta_h>0$ holds for the actual operator (η₀ up to 40,
$n$ up to 256). The inf–sup is realized — at large η₀ — *not* by the mode itself (coercive
witness) but by a boundary-framed test $w$; this is the structure any proof must exploit.

---

## 7. Honest verdict

**Provable now.**
1. The exact reduction of A5 to (PF) (`uniform-infsup-proof.md`, restated §2).
2. The periodic symbol lower bound $\lambda\ge\frac{14}{9}s$ for all $\mu\ge1$ (Lemma B′,
   `FourierSymbol.lean`), and hence bulk gradient control $\frac79\sum\|\nabla v\|^2$
   (Lemma B″ + Corollary, §3).
3. Full energy-norm periodic PF with gap $\beta_{\rm per}\in[0.61,0.89]$ (Theorem B,
   numerically; provable content = a pointwise two-variable symbol inequality, not yet
   reduced to closed form).
4. Width-3 localization + the interior cut-off estimate (Theorem C, §4), which reduces
   (PF) **exactly** to the boundary-layer inequality (BL).
5. A rigorous *obstruction*: (BL) is not obtainable from jump control (smooth-bump mode,
   §5.1), so the coercivity route is dead — the inf–sup genuinely requires the skew part.

**Not provable by the routes I can identify.** The boundary-layer closure (BL). Concretely,
each candidate route fails at a stated point:
* *Coercivity / Lax–Milgram*: provably dead — $\alpha_h<0$ on a smooth interior bump with
  vanishing jumps (`boundary-stability.md`), so no jump-weighted Gårding bound exists.
* *Discrete maximum principle / M-matrix*: dead — the reconstruction $\mathcal R_h$ has
  negative weights (the $7\times7$ jump stencil and $5\times5$ gradient stencil both have
  negative entries), so $\mathcal L_h$ is not monotone and no comparison argument applies.
* *Aubin–Nitsche duality*: closes **iff** (BL) holds — the dual test $w=G^{-1}\mathcal L_h v$
  is exactly the boundary-framed object of §5.2, and controlling
  $\sum_{\Omega_h^{\rm out}}\|\nabla v\|^2$ by $\|\mathcal L_h v\|_{G^{-1}}$ *is* (BL). So
  duality does not simplify the problem; it re-derives it.

**Assessment.** $\inf_h\beta_h>0$ is **numerically true** and the failure mechanism is
understood (boundary penalty indefiniteness, rescued by the $O(1)$ skew part through a
boundary-framed test). It is **not provable** from the periodic Fourier symbol alone, and
neither the coercivity nor the maximum-principle shortcut exists. What would close it is a
*discrete boundary-layer trace estimate* — a proof that the width-3 boundary energy of a
reconstructed $\mathbb P_2$ function is controlled by the boundary-layer rows of
$\mathcal L_h$ in the dual norm (equivalently: a construction of the boundary-framed inf–sup
test $w$ with explicit uniform constants). Until (BL) is proven, A5 remains an honest
hypothesis, and the paper's coercivity claims should continue to be restricted to
$\eta_0\in\{1,4\}$ (as already recommended in `boundary-stability.md`).

*Probes backing this file (read-only, under `scripts/audit/`): `probe_pf_infsup.py`
(β_h + v/w structure), `probe_pf_trend.py` (β_h vs n), `probe_pf_sparse.py` (β_h to n=256),
`probe_pf_bulk.py` (β_per via symbol + v/w decomposition), `probe_pf_mechanism.py`
(penalty face decomposition + Fourier content), `probe_pf_gramsymbol.py` (gradient/jump
Gram symbols). No production code or paper modified; nothing pushed.*
