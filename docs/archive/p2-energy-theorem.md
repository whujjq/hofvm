> **SUPERSEDED（2026-12-15 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# P2 energy-convergence theorem (conditional on Assumption A5)

This document assembles the principal result of the energy-error analysis for
the actual **P2 method** ($k=2$) of `paper/main.tex`: uniform Cartesian mesh on
$\Omega=(0,1)^2$, constant SPD $\Lambda=I$, homogeneous Dirichlet data $g=0$.
The theorem is a **conditional theorem**: it is built from three independently
established components, and carries exactly **one** remaining analytic
assumption, stated up front and nowhere hidden.

Throughout, $\|\cdot\|_{1,h}$ is the broken $H^1$ energy norm (`eq:enorm`),
$I_h u$ is the mean-preserving reconstruction from the **exact** cell averages
of $u$, and $p_h$ is the discrete solution of the balance equation
`eq:balance`/`eq:weakdisc`. The cell residual and residual functional are

$$
r_K=\sum_{\sigma\subset\partial K}\widehat F_{K,\sigma}(I_h u)-\int_K f\,dx,
\qquad
\mathcal R_h(u;w_h)=\sum_{K\in\T_h}\bar w_K\,r_K .
\tag{eq:cellresid, eq:residual}
$$

---

## 0. The single remaining assumption, stated up front

**Assumption A5 (uniform discrete inf–sup).** There exists $\beta_0>0$,
independent of $h$, such that

$$
\inf_h \beta_h \,\ge\, \beta_0 > 0,
\qquad
\beta_h := \inf_{0\ne v_h\in X_h^0}\ \sup_{0\ne w_h\in X_h^0}
  \frac{|a_h(v_h,w_h)|}{\|v_h\|_{1,h}\,\|w_h\|_{1,h}} .
\tag{A5}
$$

**Status.** Numerically verified for the P2 scheme
(`docs/boundary-stability.md`, Outcome A: $\beta_h>0$ uniformly over
$\eta_0\in\{1,4,10,40\}$ on $n=8\to64$, no decay toward zero). **Analytically
open** — this is the *only* unproved input in the theorem. It is stated as an
explicit, named hypothesis and is **not** derived from the penalty term.

---

## 1. The three independently established components

- **(A) Reconstruction approximation** (Proposition 6, corrected): there is
  $C_{\mathrm{app}}$ such that
  $$
  \|u-I_h u\|_{1,h}\le C_{\mathrm{app}}\,h^{2}\,|u|_{W^{3,\infty}(\Omega)} .
  \tag{A}
  $$

- **(B) Global consistency** (`docs/face-defect-consistency.md`, Theorem 3):
  there is $C_{\mathrm{cons}}$ such that
  $$
  |\mathcal R_h(u;w_h)|\le C_{\mathrm{cons}}\,h^{2}\,|u|_{W^{3,\infty}(\Omega)}
    \,\|w_h\|_{1,h}
  \qquad \forall w_h\in X_h .
  \tag{B}
  $$
  (This is the genuinely $O(h^2)$ global residual bound: the per-face defect is
  $O(h^3)$, but the $L^1$–$L^2$ duality step loses one power — see
  `face-defect-consistency.md` §3.2.)

- **(C) Uniform inf–sup** $\inf_h\beta_h\ge\beta_0>0$: exactly Assumption A5.

---

## 2. Theorem (P2 energy convergence, conditional on A5)

Let $u\in W^{3,\infty}(\Omega)$ and let $p_h$ solve `eq:weakdisc`. If (A) and (B)
hold and A5 holds, then

$$
\boxed{\ \|u-p_h\|_{1,h}\le \Bigl(C_{\mathrm{app}}+\frac{C_{\mathrm{cons}}}{\beta_0}\Bigr)\,
h^{2}\,\|u\|_{W^{3,\infty}(\Omega)} .\ }
\tag{Thm-P2}
$$

In particular $\|u-p_h\|_{1,h}\le C h^2\|u\|_{W^{3,\infty}(\Omega)}$ with
$C=C_{\mathrm{app}}+C_{\mathrm{cons}}/\beta_0$.

---

## 3. Proof skeleton

**Step 1 — Strang decomposition.** Write

$$
u-p_h=\underbrace{(u-I_h u)}_{\rho_h}+\underbrace{(I_h u-p_h)}_{e_h},
\qquad e_h=I_h u-p_h\in X_h^0 .
\tag{S}
$$

The first block $\rho_h$ is the approximation error, controlled by (A); the
second block $e_h$ is the discrete error, controlled by inf–sup + consistency.

**Step 2 — the error equation (sign derived from $r_K$).** By `eq:bform2`,
$a_h(v_h,w_h)=\sum_K\bar w_K\sum_{\sigma\subset\partial K}\widehat F_{K,\sigma}(v_h)$,
and by `eq:weakdisc`,
$a_h(p_h,w_h)=\sum_K\bar w_K\int_K f\,dx$. Therefore

$$
\begin{aligned}
a_h(e_h,w_h)
&= a_h(I_h u,w_h)-a_h(p_h,w_h) \\
&= \sum_K \bar w_K\sum_{\sigma\subset\partial K}\widehat F_{K,\sigma}(I_h u)
   -\sum_K \bar w_K\int_K f\,dx \\
&= \sum_K \bar w_K\Bigl(\sum_{\sigma\subset\partial K}\widehat F_{K,\sigma}(I_h u)
   -\int_K f\,dx\Bigr)
 = \sum_K \bar w_K\,r_K
 = \mathcal R_h(u;w_h) .
\end{aligned}
\tag{E}
$$

**The sign is $+$**:
$$
a_h(I_h u-p_h,\,w_h)=+\mathcal R_h(u;w_h) .
$$
(There is **no** minus sign: the residual $r_K$ is defined as
$\sum_\sigma\widehat F_{K,\sigma}(I_h u)-\int_K f$, i.e. *discrete flux minus
exact source*, so subtracting the exact-balance contribution $a_h(p_h,w_h)$
leaves exactly $r_K$.)

> **Lean sign convention.** The abstract template `HOFVM.EnergyInfSup.ErrorEquation`
> states the error equation as $a_h(e,w)=-R_h\,u\,w$. Hence in Lean the binder
> `R_h` denotes the *negative* residual functional
> $-R_h^{\mathrm{raw}}=-\sum_K\bar w_K r_K$; the concrete instantiation
> `HOFVM.EnergyEndToEnd.R_h` is already defined with that minus sign. The physical
> error equation (E) is the $+$ form; since (B) only involves $|\mathcal R_h|$, the
> two conventions are equivalent.

**Step 3 — inf–sup bound on the discrete error.** Fix $e_h\neq0$ (the case
$e_h=0$ is trivial). By A5 there is $w_h\in X_h^0$, $w_h\neq0$, with
$\beta_0\|e_h\|_{1,h}\|w_h\|_{1,h}\le|a_h(e_h,w_h)|$. Using (E) and (B),

$$
\beta_0\,\|e_h\|_{1,h}
\le \frac{|a_h(e_h,w_h)|}{\|w_h\|_{1,h}}
 = \frac{|\mathcal R_h(u;w_h)|}{\|w_h\|_{1,h}}
\le C_{\mathrm{cons}}\,h^{2}\,|u|_{W^{3,\infty}(\Omega)} .
$$

Hence

$$
\|e_h\|_{1,h}=\|I_h u-p_h\|_{1,h}
\le \frac{C_{\mathrm{cons}}}{\beta_0}\,h^{2}\,|u|_{W^{3,\infty}(\Omega)} .
\tag{I}
$$

**Step 4 — triangle inequality.** Combining (S), (A) and (I),

$$
\|u-p_h\|_{1,h}
\le \|u-I_h u\|_{1,h}+\|I_h u-p_h\|_{1,h}
\le \Bigl(C_{\mathrm{app}}+\frac{C_{\mathrm{cons}}}{\beta_0}\Bigr)\,h^{2}\,
  |u|_{W^{3,\infty}(\Omega)} .
$$

Finally $|u|_{W^{3,\infty}(\Omega)}\le\|u\|_{W^{3,\infty}(\Omega)}$ gives
(Thm-P2). Every $h$-power is $h^2$: (A) is $h^2$, (B) is $h^2$, and the
inf–sup divides by the $h$-independent $\beta_0$, so no power is gained or
lost.

---

## 4. Remark — the stronger coercivity route for $\eta_0\in\{1,4\}$

For $\eta_0\in\{1,4\}$ the numerical evidence
(`docs/boundary-stability.md`) gives the **stronger** uniform coercivity

$$
\alpha_h := \lambda_{\min}\bigl(\mathrm{sym}\,G_h^{-1/2}A_hG_h^{-1/2}\bigr)
\ge \alpha_0>0
\tag{A5'}
$$

uniformly in $h$ (measured $\alpha_h\approx0.1137\text{–}0.1157$ for
$\eta_0=1$ and $0.1823\text{–}0.2177$ for $\eta_0=4$; no sign crossing).
Under this *numerically verified* coercivity, the same theorem follows **via
Lax–Milgram with no inf–sup needed**: coercivity implies inf–sup (witness
$w=v$), so

$$
\|u-p_h\|_{1,h}\le \Bigl(C_{\mathrm{app}}+\frac{C_{\mathrm{cons}}}{\alpha_0}\Bigr)\,
h^{2}\,|u|_{W^{3,\infty}(\Omega)} .
$$

In Lean this is `HOFVM/CoerciveInfSup.energy_error_of_coercive` (coercivity
`Coercive a_h α` is converted to `InfSup a_h α` by `infSup_of_coercive`, then fed
to the inf–sup template with $\beta=\alpha$). The coercive route is *available
only* for $\eta_0\in\{1,4\}$; for $\eta_0\ge10$ the operator loses coercivity
($\alpha_h$ crosses zero, driven by a smooth interior mode — see
`boundary-stability.md` §3–5), so the general theorem must use the inf–sup
route (A5).

---

## 5. Where each ingredient lives

| ingredient | status | location |
|---|---|---|
| (A) reconstruction approximation | established | `paper/main.tex` Prop 6 (corrected) |
| (B) global consistency $O(h^2)$ | established | `docs/face-defect-consistency.md` Thm 3 |
| (C) uniform inf–sup | **named hypothesis A5**, numerically verified, analytically open | `docs/boundary-stability.md` Outcome A |
| coercivity (A5′), $\eta_0\in\{1,4\}$ | numerically verified, used only in the coercive remark | `docs/boundary-stability.md` §5 |
| Lean skeleton (inf–sup + coercive routes) | 0 `sorry` | `HOFVM/P2Energy.lean` |
