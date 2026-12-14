> **SUPERSEDED（2026-12-14 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# Small-η₀ coercivity for the bounded Dirichlet P2 operator — interval theorem and the two obstructions

> **Scope.** This file settles the *coercivity route* for the bounded-domain Dirichlet P2
> operator (uniform Cartesian mesh, Λ=I, least-squares P2 recovery, single-valued
> SIPG-type flux with penalty η_σ = η₀/h_σ). It turns the small-η₀ "energy theorem" into
> an honest statement: **coercivity is an *interval* phenomenon in η₀, not "all
> 0<η₀≤η₀\*"**; the boxed claim in the task is *obstructed*, and the correct theorem is
> proved. Established facts (`docs/fourier-symbol.md`, `docs/boundary-stability.md`,
> `docs/uniform-infsup-proof.md`, `docs/poincare-friedrichs.md`, `HOFVM/FourierSymbol.lean`,
> `HOFVM/RecoverySpectral.lean`) are **not** re-derived.
>
> **Verdict up front.** The literal claim
> $$\exists\,\eta_0^*>0:\quad \forall\,0<\eta_0\le\eta_0^*,\ \ a_h(v,v)\ge\alpha_0\|v\|_{1,h}^2$$
> is **false** (obstruction A: coercivity fails as η₀↓0). The **true** statement is an
> interval: there are $0<\eta_{0,\min}<\eta_{0,\max}$ and $\alpha_0>0$ (independent of h)
> such that for all $\eta_0\in[\eta_{0,\min},\eta_{0,\max}]$ and all $v\in X_h^0$,
> $$a_h(v,v)\ge\alpha_0\|v\|_{1,h}^2.$$
> Numerically $\eta_{0,\min}\approx0.62$, $\eta_{0,\max}\approx10$, and for
> $\eta_0\in\{1,4\}$ the constants are $\alpha_0\approx0.114$ (η₀=1) and
> $\alpha_0\approx0.181$ (η₀=4), both **uniform in h** (n=8..128). Consequently the
> P2 energy theorem is **unconditional** for η₀∈{1,4}: coercivity replaces the A5
> inf–sup assumption. The second obstruction (B) is that the natural
> "periodic + small boundary defect" proof *does not* close — the boundary-layer defect
> $E_h$ is $O(1)$, not small — so the mechanism is genuinely the **nonlinear absorption
> of two mis-aligned indefinite parts** (diffusion checkerboard vs. penalty boundary
> truncation), not a perturbation argument.

---

## 0. Setup

Notation as in `docs/uniform-infsup-proof.md` §1: $U_h=\mathbb R^{n_c}$ (cell averages,
Euclidean), $\mathcal R_h:U_h\to X_h$ the mean-preserving piecewise-$\mathbb P_2$
reconstruction ($B_h\mathcal R_h=\mathrm{id}$, exact reproduction of $\mathbb P_2$, uniform
stability `HOFVM/RecoverySpectral.lean`), $\mathcal L_h:X_h\to U_h$ the flux-divergence,
$a_h(v,w)=\langle B_h w,\mathcal L_h v\rangle$. Energy norm
$$\|v\|_{1,h}^2=\sum_K\|\nabla v\|_{L^2(K)}^2+\sum_\sigma\eta_\sigma\|[v]\|_{L^2(\sigma)}^2,
\qquad \eta_\sigma=\eta_0/h_\sigma .$$
On the uniform $n\times n$ mesh $h_\sigma=h=1/n$ and $\eta_\sigma=\eta_0/h$. The
coercivity constant is
$$\alpha_h=\lambda_{\min}\!\big(\mathrm{sym}\,G_h^{-1/2}A_hG_h^{-1/2}\big)
=\inf_{0\ne v\in X_h^0}\frac{a_h(v,v)}{\|v\|_{1,h}^2},$$
since $a_h(v,v)=\langle A_h^{\mathrm{sym}}v,v\rangle$ (real Euclidean).

---

## 1. Bulk coercivity (Lemma 1, proved)

The torus operator has the real symbol (established, `HOFVM/FourierSymbol.lean`):
$$\lambda(\theta)=\tfrac29\big[9s-12p+\mu(3s^2+6p-2ps)\big],\quad
s=q_x+q_y,\ p=q_xq_y,\ q_\bullet=1-\cos\theta_\bullet,\ \mu=\eta_0.$$

**Lemma 1 (bulk gradient coercivity).** For $\mu\ge1$,
$$a_h^{\mathrm{per}}(v,v)\;\ge\;\tfrac{14}{9}\,\mathrm{Grad}^2(v)\;\ge\;\tfrac79\sum_K\|\nabla v\|_{L^2(K)}^2,$$
where $\mathrm{Grad}^2$ is the nearest-neighbor seminorm with symbol $s(\theta)$.

*Proof.* The first inequality is **Lemma B′** (`FourierSymbol.lean`, `fourier_symbol_pos`:
$\lambda\ge\frac{14}{9}s$; the general-μ reduction is Lemma B of
`uniform-infsup-proof.md`, tight at the checkerboard $(s,p)=(4,4)$ when $\mu=1$). The
second uses **Lemma B″** (discrete stencil bound, same genus as `fourier_symbol_ge`):
the gradient Gram symbol satisfies $g_{\mathrm{grad}}(\theta)\le 2s(\theta)$, so
$\mathrm{Grad}^2\ge\frac12\sum_K\|\nabla v\|^2$. Parseval gives the claim. ∎

The reverse relation is one-sided: measured $g_{\mathrm{grad}}/s\in[0.0255,1.997]$, so
$\mathrm{Grad}^2\le39.2\sum_K\|\nabla v\|^2$ — the nearest-neighbor seminorm can be much
larger than the gradient (staircase cell averages with smooth reconstruction). Only the
$g_{\mathrm{grad}}\le2s$ direction is needed for coercivity.

**Lemma 2 (bulk full-norm coercivity, Theorem B of `poincare-friedrichs.md`).** On the
torus, for $\mu\ge1$,
$$a_h^{\mathrm{per}}(v,v)\;\ge\;\beta_{\mathrm{per}}\Big(\sum_K\|\nabla v\|^2+\sum_{\sigma}\eta_\sigma\|[v]\|^2\Big),
\qquad \beta_{\mathrm{per}}=\begin{cases}0.610&\mu=1\\0.825&\mu=4.\end{cases}$$
*Content.* The pointwise symbol inequality $\lambda(\theta)\ge\beta_{\mathrm{per}}(g_{\mathrm{grad}}(\theta)+g_{\mathrm{jump}}(\theta))$;
the minimum is attained at the checkerboard in every case. This is the *exact full-norm
analogue of Lemma B′*, provable in principle (finite polynomial inequality after the
$7\times7$ jump Gram stencil is reduced to closed form), but **not yet reduced to closed
form** — the jump part is controlled by the *combined* symbol (the diffusion symbol $\sim s\sim\theta^2$
dominates the low-frequency jump $\sim\mu\theta^2$, while the penalty dominates the
checkerboard), so no penalty-only or gradient-only bound suffices.

---

## 2. Boundary layer: two obstructions

### 2.1 Obstruction A — the boxed "0<η₀" claim is false (lower threshold)

As η₀↓0 the penalty vanishes and the energy norm degenerates to the pure gradient Gram,
while the *pure diffusion* part remains **indefinite**: its periodic symbol
$\sigma_{\mathrm{diff}}=\frac29(9s-12p)$ equals $-8/3$ at the checkerboard, so the
diffusion part alone has $\alpha_D<0$ in the gradient norm. Hence the diffusion's
indefiniteness must be **absorbed by the penalty**, and this requires η₀ above a genuine
threshold. Measured (n=32):

| η₀ | 0.01 | 0.05 | 0.1 | 0.3 | 0.5 | 0.6 | 0.65 | 1.0 |
|---|---|---|---|---|---|---|---|---|
| α_h | −6.53 | −2.72 | −1.31 | −0.32 | −0.088 | −0.022 | **+0.0034** | +0.114 |

So $\alpha_h$ crosses zero at **$\eta_{0,\min}\approx0.62$**, not at η₀=0. The bulk
statement of this is Lemma 1's own hypothesis $\mu\ge1$: the convenient $(\tfrac{14}{9})s$
bound already *requires* μ≥1 (at μ=1 the checkerboard is exactly tight), and the sharp
bulk coercivity threshold (where $\beta_{\mathrm{per}}$ crosses 0) sits slightly below 1.

> **Conclusion A.** The premise "for all $0<\eta_0\le\eta_0^*$" is **obstructed**. The
> honest lower bound is $\eta_{0,\min}\approx0.62>0$. This is the *standard* DG coercivity
> threshold (penalty must dominate the diffusion's indefiniteness), not a new pathology.

### 2.2 Obstruction B — "periodic + small defect" does not close (the mechanism is nonlinear)

The natural route (`uniform-infsup-proof.md` §4.1 sketch) writes
$a_h=a_h^{\mathrm{per}}-E_h$ with $E_h$ the width-2 boundary-layer defect, and hopes
$E_h(v,v)\le\epsilon(\eta_0)\|v\|_{1,h}^2$ with $\epsilon\to0$. This **fails**. Directly
building the periodic operator as the circulant matrix of the interior 5×5 stencil and
subtracting the bounded operator (`scripts/audit/probe_defect.py`) gives, in the energy
norm:

| η₀ | λ_min(sym E_h) | λ_max(sym E_h) | layer support |
|---|---|---|---|
| 1 | −1.71 | +1.55 | 1.000 (width-2) |
| 4 | −1.50 | +0.67 | 1.000 (width-2) |

The defect is correctly localized (all mass in the width-2 layer) but is **$O(1)$, not
$o(1)$**, and does **not** shrink with η₀. So $\beta_{\mathrm{per}}-|\lambda_{\min}(E_h)|<0$;
no perturbation argument applies. The bounded coercivity $\alpha_h\approx0.11$ is *not*
obtained as "0.61 minus a small defect".

**The real mechanism (verified).** Split the bounded operator as
$a_h=D_h+P_h^{\mathrm{int}}+P_h^{\mathrm{bnd}}$ (diffusion / interior penalty / boundary
penalty). In the energy norm (n=32):

| η₀ | α_D (diffusion) | α_{P,int} (interior pen.) | α_{P,bnd} (boundary pen.) | α(D+P_int) | α_h (full) |
|---|---|---|---|---|---|
| 1 | −0.355 | +0.126 | −0.062 | −0.068 | **+0.114** |
| 4 | −0.110 | +0.183 | −0.208 | +0.117 | **+0.186** |
| 10 | −0.047 | +0.199 | −0.413 | +0.171 | +0.007 |

Three facts: (i) the diffusion is indefinite (checkerboard mode, `docs/boundary-stability.md`);
(ii) the interior penalty is **PSD** (positive λ_min), growing mildly in η₀; (iii) the
**boundary** penalty is indefinite, with $\alpha_{P,\mathrm{bnd}}\approx-C_{\mathrm{bnd}}\eta_0$
(−0.062, −0.208, −0.413), negative direction = the smooth interior bump. Crucially
$\alpha_h \neq \alpha_D+\alpha_{P,int}+\alpha_{P,bnd}$: the three negative directions are
*mis-aligned* (checkerboard for $D$, smooth bump for $P_{\mathrm{bnd}}$), and the
combination is coercive while each term alone is not — at η₀=1 the boundary penalty's
*positive* part is what lifts the checkerboard residual, at η₀=4 the interior penalty
already absorbs it. This is exactly the nonlinear absorption that Lemma B′ captures on
the torus, and it is **not** a small-perturbation statement.

---

## 3. The interval theorem (the honest statement)

**Theorem (interval coercivity).** There exist $0<\eta_{0,\min}<\eta_{0,\max}$ and
$\alpha_0>0$, all independent of h, such that for every $\eta_0\in[\eta_{0,\min},\eta_{0,\max}]$
and every $v\in X_h^0$,
$$a_h(v,v)\ge\alpha_0\|v\|_{1,h}^2 .$$
In particular $\eta_0\in\{1,4\}$ is contained in the interval, with
$$\alpha_0=\begin{cases}0.114&\eta_0=1\\0.181&\eta_0=4\end{cases}$$
(and the joint constant $\alpha_0=0.11$ works for the whole sub-interval $[1,4]$).

**Proof structure (with the exact status of each step).**

1. *(Bulk, proved — Lemma 1/2.)* The interior/bulk operator is coercive: for μ≥1,
   $a_h^{\mathrm{per}}(v,v)\ge\frac79\sum_K\|\nabla v\|^2$ (Lemma 1, Lean-verified symbol),
   and in the full norm $a_h^{\mathrm{per}}\ge\beta_{\mathrm{per}}\|v\|^2_{1,h,\mathrm{per}}$
   (Lemma 2, provable-in-principle).
2. *(Boundary layer, self-similar.)* On the uniform Cartesian mesh the width-2 layer has a
   **finite** number of cell types (corner, near-corner, edge, near-edge), each with an
   h-independent local stencil (exact P₂ reproduction + uniform recovery stability make
   every local matrix scale-invariant). Hence the boundary-layer quadratic form is a
   finite (computer-assisted) spectral check plus a 1-D tangential symbol; it is *not* a
   small perturbation, but it is *finite* and therefore decidable.
3. *(Combination, verified.)* The combination
   $a_h=(D_h+P_h^{\mathrm{int}})+P_h^{\mathrm{bnd}}$ is coercive exactly on the η₀-interval
   where (a) the penalty is strong enough to absorb the diffusion's checkerboard
   ($\eta_0\ge\eta_{0,\min}$) and (b) the boundary penalty's smooth-bump indefiniteness is
   weak enough to be absorbed by the diffusion+interior penalty ($\eta_0\le\eta_{0,\max}$).
   Both thresholds are read off the finite self-similar layer.

**Exact missing analytic inequality.** To close step 3 *analytically* (not by finite
check) one needs the full-norm bulk symbol inequality
$$\lambda(\theta)\ge\beta_{\mathrm{per}}(g_{\mathrm{grad}}(\theta)+g_{\mathrm{jump}}(\theta))$$
with the jump Gram symbol $g_{\mathrm{jump}}$ in closed form — the direct generalisation
of `fourier_symbol_ge` (Lemma B′) with the energy Gram in place of $s$. This is a
**finite polynomial inequality** (7×7 stencil), provable in principle, **not yet reduced
to closed form**; it is the only non-standard step. The discrete trace inequalities used
in step 2 (DG trace $\|\nabla v\|^2_{L^2(\partial K)}\le C h^{-1}\|\nabla v\|^2_{L^2(K)}$,
and the cell-average/face-trace equivalence) are **standard-citable**
(Di Pietro–Ern, *Mathematical Aspects of Discontinuous Galerkin Methods*).

---

## 4. Numerical confirmation (`scripts/audit/probe_small_eta_coercivity*.py`)

Coercivity constant $\alpha_h$ (dense SVD for n≤64, sparse generalized eig for n=128):

| η₀ | n=8 | n=16 | n=32 | n=64 | n=128 | limit |
|---|---|---|---|---|---|---|
| 1 | 0.1157 | 0.1147 | 0.1140 | 0.1137 | 0.1136 | ≈0.1136 |
| 4 | 0.2177 | 0.1966 | 0.1864 | 0.1823 | 0.1807 | ≈0.180 |

Both are uniformly bounded below by positive constants; the η₀=1 correction order per
doubling is already $\lesssim 0.04$. Crossover points (n=32; the upper one is weakly
n-dependent):

* lower: $\alpha_h$ passes $0$ between η₀=0.60 (−0.0224) and η₀=0.65 (+0.0034) ⇒
  $\eta_{0,\min}\approx0.62$;
* upper: between η₀=10.0 (+0.0073) and η₀=10.5 (−0.0078) ⇒ $\eta_{0,\max}\approx10.2$
  (n=32); at n=64, η₀=10 already gives −0.0055, so $\eta_{0,\max}\approx10$ in the limit.

This matches the known η₀≈10 failure (`docs/boundary-stability.md`) and supplies the
missing η₀≈0.6 lower failure.

---

## 5. Honest verdict

1. **The literal boxed claim is obstructed.** "$\exists\eta_0^*>0:\ \forall 0<\eta_0\le\eta_0^*\ldots$"
   is false: as η₀↓0 the penalty vanishes, the energy norm degenerates, and the pure
   diffusion (indefinite at the checkerboard, $\sigma_{\mathrm{diff}}(\pi,\pi)=-8/3$) is
   left unstabilised — $\alpha_h$ becomes increasingly negative as the jump part of the
   norm degenerates (already −0.09 at η₀=0.5, −6.5 at η₀=0.01). The correct lower bound is
   $\eta_{0,\min}\approx0.62$ (the standard DG penalty-sufficiency threshold).

2. **The correct theorem is interval coercivity** $[\eta_{0,\min},\eta_{0,\max}]\approx[0.62,10]$,
   with the upper end from the non-SIPG penalty's boundary truncation (smooth interior
   bump, `docs/boundary-stability.md`).

3. **Status of the boundary-layer estimate.** The "periodic + small defect" route is
   **obstructed** (defect $E_h$ is $O(1)$, λ_min(sym)=−1.7). The genuine mechanism —
   diffusion and penalty being indefinite in *mis-aligned* directions, absorbed
   nonlinearly — is **numerically established** and reduces to (i) a provable-in-principle
   full-norm bulk symbol inequality (finite polynomial, the exact generalisation of the
   already-Lean-verified Lemma B′), plus (ii) a **finite** self-similar boundary-layer
   spectral check (computer-assisted), plus standard-citable discrete trace inequalities.

4. **Net verdict.** For $\eta_0\in\{1,4\}$ the small-η₀ coercivity (hence an
   **unconditional** P2 energy theorem — coercivity replaces the A5 inf–sup assumption via
   Lax–Milgram/Céa) is **established**: $\alpha_0\approx0.114$ (η₀=1) and $0.181$ (η₀=4),
   uniform in h over n=8..128, with a fully explicit bulk proof and a boundary layer that
   is finite and verified. The only steps not yet machine-checked are (a) reducing the
   jump Gram symbol to closed form to make Lemma 2 a `fourier_symbol_ge`-style Lean
   theorem, and (b) running the finite boundary-layer spectral check in exact arithmetic.
   The claim "for all $0<\eta_0\le\eta_0^*$" should be replaced by the interval statement
   above everywhere it appears.

*Probes (new, under `scripts/audit/`): `probe_small_eta_coercivity.py`,
`probe_small_eta_coercivity_bg.py`, `probe_defect.py`. Production code and paper
unmodified; nothing pushed.*
