# Audit of Section 2–3.4 of `paper/main.tex` (HOFVM)

Scope: model problem (2.1), reconstruction & recovery (2.2–2.3), flux (2.4),
eliminated operator & assumptions (3.1–3.2), consistency (3.3), error estimates
(3.4). Each item is classified **Critical** (invalidates a stated theorem),
**Major** (a claimed proof step is false/unsupported but the conclusion may be
repairable), or **Minor** (imprecise / cosmetic).

---

## 1. Proposition 6 (Sobolev approximation) — the suspected scaling error

**Claim in the paper** (Assumption 4 + Proposition 6): under A2 (mesh) + A3
(recovery spectral bound) + reproduction, for $u\in H^{k+1}(\Omega)$,

$$\|u-I_hu\|_{L^2(K)} + h_K\|\nabla(u-I_hu)\|_{L^2(K)} \le C h_K^{k+1}|u|_{H^{k+1}(\omega_K)} .$$

The proof asserts "standard polynomial approximation … bounds the cell averages
of $u-\pi u$ by $O(h_K^{k+1})$".

**Verdict: the conclusion (order $h^{k+1}$) is CORRECT; the proof step is
incomplete. Two genuine defects, neither fatal to the order.**

- **Major — the cell-average bound is not a free consequence of Cauchy–Schwarz.**
  Direct CS gives
  $$\left|\tfrac1{|L|}\int_L(u-\pi_Ku)\right|\le |L|^{-1/2}\|u-\pi_Ku\|_{L^2(L)}
  \le |L|^{-1/2}\,C h^{k+1}|u|_{H^{k+1}(\omega_K)} = O(h_K^{k})|u|,$$
  because $|L|\simeq h_K^2$ in 2D. This is exactly the suspected $O(h^k)$.
  The $O(h^{k+1})$ conclusion survives **only** because of a *moment
  cancellation*: with $\xi=x-x_K$, $\xi'=x-x_L$, $\Delta=x_L-x_K$,
  $$\frac1{|L|}\int_L \xi^\alpha\,dx
   =\sum_{\beta\le\alpha}\binom{\alpha}{\beta}\Delta^{\alpha-\beta}
      \frac1{|L|}\int_L (\xi')^\beta dx,$$
  and the $|\beta|=1$ terms vanish ($x_L$ is the centroid, $\int_L\xi'\,dx=0$).
  Hence $\frac1{|L|}\int_L\xi^\alpha dx=O(h_K^{|\alpha|+1})$ — for $|\alpha|=k+1$
  this is $O(h^{k+1})$, not $O(h^k)$. The paper does not give this argument.

- **Major — pointwise derivatives $\partial^\alpha u(x_K)$ are not well-defined
  for $|\alpha|=k$ under only $u\in H^{k+1}(\Omega)$.** In 2D, $H^{k+1}
  \hookrightarrow C^0$ needs $k+1>1$, and $\partial^\alpha u\in C^0$ needs
  $k+1-|\alpha|>1$, i.e. $|\alpha|<k$. So the reference object
  $d_{K,\alpha}=\partial^\alpha q_K(x_K)$ (a polynomial, always fine) is
  compared in the paper to $\partial^\alpha u(x_K)$, which for the *top* moment
  $|\alpha|=k$ does not exist. Fix: compare against $\partial^\alpha\pi_K u(x_K)$
  with $\pi_K u$ a well-defined $P_k$ projection (averaged Taylor / $L^2$
  projection), whose coefficients are linear functionals of $u$.

**Net:** corrected Proposition 6 holds with the full $O(h^{k+1})$ (see
`02-corrected-proofs.md` §1). No change to the energy/L² orders from this item.

---

## 2. Lemma 7 (local cell residual) — wrong power of $h$ under the stated regularity

**Claim:** $|r_K|\le C h^{k+1}|u|_{H^{k+1}(\omega_K)}$, with $r_K=\sum_\sigma
\hat F_{K,\sigma}(I_hu)-\int_K f$.

**Verdict: FALSE as stated.** The proof conflates $W^{k+1,\infty}$ with
$H^{k+1}$. Writing $r_K=\sum_\sigma D_{K,\sigma}$ with the face defect
$D_{K,\sigma}=\hat F_{K,\sigma}(I_hu)-F_{K,\sigma}(u)$ ($F_{K,\sigma}(u)=
-\int_\sigma\Lambda\nabla u\cdot n$), the diffusion part is
$$D^\mathrm{diff}_{K,\sigma}=-\int_\sigma\Lambda\nabla(u-I_hu)\cdot n\,ds .$$

- Under $H^{k+1}$: trace of the gradient error is
  $\|\nabla(u-I_hu)\|_{L^2(\sigma)}\le C(h^{-1/2}h^k + h^{1/2}h^{k-1})|u|
  =C h^{k-1/2}|u|$, hence $|D^\mathrm{diff}_{K,\sigma}|\le C h^k|u|_{H^{k+1}(\omega_\sigma)}$.
  The penalty part is likewise $O(h^k)$. With $O(1)$ faces per cell,
  $$|r_K| \le C h^k |u|_{H^{k+1}(\omega_K)} \qquad\text{(H}^{k+1}\text{ regime)},$$
  **not** $h^{k+1}$.
- Under $W^{k+1,\infty}$ (pointwise Taylor): $\nabla(u-I_hu)=O(h^k)$ pointwise
  on $\sigma$, so $|D_{K,\sigma}|\le C h^{k+1}|u|_{W^{k+1,\infty}}$ and
  $|r_K|\le C h^{k+1}|u|_{W^{k+1,\infty}}$.

**Correct power: $O(h^k)$ under $H^{k+1}$; $O(h^{k+1})$ under $W^{k+1,\infty}$.**
The obstruction is the *flux of the Taylor-remainder gradient* $\int_\sigma
\Lambda\nabla(u-\pi_Ku)\cdot n$, whose $L^2(\sigma)$ norm is $O(h^{k-1/2})$
under $H^{k+1}$ and only $O(h^{k})$ pointwise under $W^{k+1,\infty}$. This is
**intrinsic**: no estimate can extract a pointwise bound from $H^{k+1}$.

---

## 3. Assumption 6 (global dual-norm consistency) — does not close at $O(h^k)$ under $H^{k+1}$

**Claim:** $|\mathcal R_h(u;w_h)|\le C h^k|u|_{H^{k+1}}\|w_h\|_{1,h}$.

**Verdict: FALSE under $H^{k+1}$; holds under $W^{k+1,\infty}$.** Full derivation
in `02-corrected-proofs.md` §2. Summary:

1. *Flux-antisymmetry telescoping (correct, machine-checked in
   `HOFVM/DualNormConsistency.lean`):*
   $$\mathcal R_h(u;w)=\sum_{\sigma=K|L}D_\sigma(\bar w_K-\bar w_L)
     +\sum_{\sigma\in\partial\Omega}D_\sigma \bar w_K .$$
2. *Cell-average-difference estimate (correct):*
   $$|\bar w_K-\bar w_L|\le C\big(\|\nabla w\|_{L^2(K)}+\|\nabla w\|_{L^2(L)}
     +h_\sigma^{-1/2}\|[w]\|_{L^2(\sigma)}\big),$$
   boundary analogue $|\bar w_K|\le C(\|\nabla w\|_{L^2(K)}+h_\sigma^{-1/2}\|[w]\|_{L^2(\sigma)})$.
3. *Combination fails to close at $O(h^k)$ under $H^{k+1}$.* With
   $|D_\sigma|=O(h^k)$ (item 2 above), weighted Cauchy–Schwarz and the
   $L^1$–$L^2$ duality over $O(h^{-2})$ cells/facets,
   $\sum_\sigma\|\nabla w\|_{L^2(K\cup L)}\le C h^{-1}\|\nabla w\|_{L^2(\Omega)}$,
   gives
   $$|\mathcal R_h(u;w)|\le C h^{k-1}|u|_{H^{k+1}}\|w\|_{1,h}
     \qquad\text{(H}^{k+1}\text{ regime)},$$
   one full order short. Under $W^{k+1,\infty}$, $|D_\sigma|=O(h^{k+1})$ and
   $$|\mathcal R_h(u;w)|\le C h^{k}|u|_{W^{k+1,\infty}}\|w\|_{1,h} .$$

**Precise missing estimate:** a face defect of order $h^{k+1}$ under $H^{k+1}$,
i.e. $\int_\sigma\Lambda\nabla(u-\pi_Ku)\cdot n = O(h^{k+1})|u|_{H^{k+1}}$.
This is **unattainable** (see item 2). The obstruction is intrinsic to the
scheme: the recovered flux of a cell-average reconstruction cannot beat the
$H^{k+1}$ trace bound on the Taylor remainder. The natural regularity for the
consistency of this method is $W^{k+1,\infty}$ (the classical FV hypothesis),
**not** $H^{k+1}$.

---

## 4. Assumption 5 (inf–sup) — matrix identity correct; coercivity regime subtle

Details in `03-stability.md`. Summary:

- **Correct.** $\beta_h=\sigma_{\min}(G_h^{-1/2}A_h G_h^{-1/2})$ is the exact
  finite-dimensional inf–sup constant of $a_h$ w.r.t. $\|\cdot\|_{1,h}$.
- **Correct.** $G_h$ is SPD under homogeneous BC (the energy norm is a genuine
  norm on $X_h^0$; gradient + jump + boundary terms kill all constants).
- **Decomposition** $a_h=D_h+P_h$ exists explicitly, but **neither** part is
  provably sign-definite: $P_h(v,v)=\sum_\sigma\eta_\sigma\int_\sigma[v](\bar
  v_K-\bar v_L)$ has no sign (this is the known non-SIPG penalty); $D_h(v,v)=
  -\sum_\sigma\int_\sigma\{\!\{\Lambda\nabla v\}\!\}\cdot n(\bar v_K-\bar v_L)$
  tests the flux against cell-average differences, not against $\nabla v$, and
  is not a priori coercive.
- **Numerics (docs/stability-diagnostic.md, p3-tri-stability.md):** for small
  $\eta_0$ (1, 4) the symmetric part is uniformly positive (coercive); for
  $\eta_0=10,40$ the coercivity constant $\alpha_h$ crosses 0 (though $\beta_h$
  can stay $>0$, i.e. inf–sup survives coercivity loss); P3-tri with 1-ring
  recovery has $\beta_h\to 0$ (unstable) but 2–3 rings restore uniform
  coercivity. **The penalty is not the stabilizer; the diffusion main part is,
  and the penalty must be kept small.**

---

## 5. Theorem 8 (energy) — correct template, but consistency input is overstated

The Strang/inf–sup template is algebraically correct and machine-checked
(`HOFVM/EnergyInfSup.lean`). The sign identity is exact:

$$a_h(e_h,w_h)=\mathcal R_h(u;w_h),\qquad e_h=I_hu-p_h,$$

(no sign error). However, feeding Assumption 6 as stated gives the theorem
**only under $W^{k+1,\infty}$**; under the paper's stated $H^{k+1}$ regularity
the bound degrades to $O(h^{k-1})$.

---

## 6. Theorem 9 ($L^2$) — the $O(h^{k+1})$ claim rests on a false dual-consistency bound

Details in `04-l2.md`. Summary:

- The continuous adjoint $-\nabla\cdot(\Lambda\nabla z)=e$, $z|_{\partial\Omega}=0$
  has full $H^2$ regularity for constant SPD $\Lambda$ on $\Omega=(0,1)^2$
  (Gilbarg–Trudinger). $\|z-I_hz\|_{1,h}\le Ch\|z\|_{H^2}$ holds (reconstruction
  is first-order in energy for $H^2$ data).
- **Critical — the dual-weighted consistency `eq:dualcons`
  $|\mathcal R_h(u;I_hz)|\le C h^{k+1}|u|_{H^{k+1}}\|z\|_{H^2}$ is FALSE.**
  The available bound is $O(h^k)$ even under $W^{k+1,\infty}$, because
  $\mathcal R_h(u;I_hz)=\sum_\sigma D_\sigma(\bar z_K-\bar z_L)$ and
  $\sum_\sigma|\bar z_K-\bar z_L|\le C h^{-1}\|z\|_{H^1}$ (the $h^{-1}$
  $L^1$–$L^2$ duality is intrinsic). So the Aubin–Nitsche boost is blocked and
  $$\|\nabla u-p_h\|_{L^2}\quad\text{saturates at}\quad O(h^k) .$$
- **Mechanism for the P2 L² order ≈2 (not 3):** *structural*, not merely "failing
  adjoint consistency". The eliminated operator tests only cell averages
  (piecewise-constant test space); the adjoint solution $z\in H^2$ enters only
  through $\bar z$, a first-order (piecewise-constant) approximation, so the
  dual-weighted consistency cannot exceed $O(h^k)$. The O(h) adjoint-consistency
  defect of the non-symmetric operator is present but is *not* even the limiting
  term. P3's observed L² ≈ 4 is not supported by a clean theorem; it is
  pre-asymptotic/superconvergent for the smooth separable solution (and P4 is
  confounded by face quadrature).

---

## 7. Minor items

- **Minor** (3.3, Proposition 6 proof): "converting the scaled moments back to
  physical derivatives gives $|d_{K,\alpha}-\partial^\alpha u(x_K)|$" — should be
  $|d_{K,\alpha}-\partial^\alpha\pi_Ku(x_K)|$ (see item 1).
- **Minor** (3.1, `eq:bform2`): the elimination is stated for test functions but
  the asymmetry ($a_h(v,w)\neq a_h(w,v)$) is only noted, not quantified; the
  relevant fact (test space $\cong$ cell averages) deserves a formal statement.
- **Minor** (Remark on conditioning, §2.3): "moments scale like
  $\alpha!h_K^{-|\alpha|}$" is correct but the factor $\alpha!$ is immaterial to
  the spectral bound; only $h_K^{-|\alpha|}$ matters.
- **Minor** (Assumption 1): "for the global high-order analysis we consider
  sufficiently regular coefficients … for which $u\in H^{k+1}$" silently omits
  the pointwise/W^{k+1,∞} requirement that the consistency actually needs
  (items 2–3).

---

## Summary table

| Item | Paper claim | Correct statement | Class |
|---|---|---|---|
| Prop 6 (approx) | $O(h^{k+1})$ under $H^{k+1}$ | $O(h^{k+1})$ **holds**; proof needs moment-cancellation + projection reference | Major (proof gap) |
| Lemma 7 (local residual) | $O(h^{k+1})$ under $H^{k+1}$ | $O(h^k)$ under $H^{k+1}$; $O(h^{k+1})$ under $W^{k+1,\infty}$ | Critical |
| Assumption 6 (consistency) | $O(h^k)$ under $H^{k+1}$ | $O(h^{k-1})$ under $H^{k+1}$; $O(h^k)$ under $W^{k+1,\infty}$ | Critical |
| Assumption 5 (inf–sup) | uniform $\beta>0$ | identity correct; numerically coercive for small $\eta_0$, fails for large $\eta_0$ / P3-tri 1-ring | Major (unproven, evidence-dependent) |
| Theorem 8 (energy) | $O(h^k)$ under $H^{k+1}$ | $O(h^k)$ under $W^{k+1,\infty}$; $O(h^{k-1})$ under $H^{k+1}$ | Critical (as stated) |
| Theorem 9 ($L^2$) | $O(h^{k+1})$ | $O(h^k)$ (dual-weighted consistency $O(h^k)$, not $O(h^{k+1})$) | Critical |
