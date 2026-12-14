# Corrected proofs (Section 3)

Notation follows the paper. $\mathcal T_h$ shape-regular, quasi-uniform; $h_K=
\operatorname{diam}(K)$; $\xi=x-x_K$; $\pi_K u$ a fixed $P_k$ projection of $u$ on
the patch $\omega_K$ (averaged Taylor or $L^2(\omega_K)$-projection — both linear,
reproduce $P_k$, and are bounded on $H^{k+1}$); $\bar v_K=\frac1{|K|}\int_K v$.

All constants $C$ are independent of $h,K,\sigma$; values may differ at each
occurrence. A "seminorm" $|u|_{H^{m}}$ is $\sum_{|\alpha|=m}\|\partial^\alpha
u\|_{L^2}$.

---

## 1. Corrected Proposition 6 (Sobolev approximation)

### 1.1 Moment-cancellation lemma

**Lemma 1.1.** For any cell $L\in\omega_K$ and multi-index $|\alpha|=k+1$,
$$\mu_L(\xi^\alpha):=\frac1{|L|}\int_L(x-x_K)^\alpha\,dx
 \ \text{satisfies}\ |\mu_L(\xi^\alpha)|\le C h_K^{k+1},$$
with $C$ depending only on shape regularity.

*Proof.* Write $\xi=(x-x_L)+(x_L-x_K)=:\xi'+\Delta$. Then
$$\mu_L(\xi^\alpha)=\sum_{\beta\le\alpha}\binom{\alpha}{\beta}\Delta^{\alpha-\beta}
  \underbrace{\frac1{|L|}\int_L(\xi')^\beta\,dx}_{=:\,m_\beta}.$$
Since $x_L$ is the centroid of $L$, $m_\beta=0$ for $|\beta|=1$; $m_0=1$; and
$|m_\beta|\le C h^{|\beta|}$ for $|\beta|\ge 2$ (shape regularity). Also
$|\Delta|=|x_L-x_K|\le C h_K$. Hence
$$\mu_L(\xi^\alpha)=\Delta^\alpha+\sum_{2\le|\beta|\le k+1}\binom{\alpha}{\beta}
  \Delta^{\alpha-\beta}m_\beta,$$
whose modulus is $\le C h_K^{k+1}+\sum_{|\beta|\ge2}C h_K^{k+1-|\beta|}h_K^{|\beta|}
=C h_K^{k+1}$. $\square$

**Remark.** This is the step the paper omits. A direct Cauchy–Schwarz
$\mu_L(u-\pi_Ku)\le |L|^{-1/2}\|u-\pi_Ku\|_{L^2(L)}$ gives only $O(h_K^k)$, which
would degrade the recovered moment to $O(h_K^{k-|\alpha|})$ (the suspected scaling
error). The moment identity restores the full order.

### 1.2 Cell-average residual

**Lemma 1.2.** For $u\in H^{k+1}(\omega_K)$ and every $L\in\omega_K$,
$$\left|\frac1{|L|}\int_L(u-\pi_Ku)\,dx\right|\le C h_K^{k+1}|u|_{H^{k+1}(\omega_K)}.$$

*Proof.* The functional $F(u)=\mu_L(u-\pi_Ku)=\mu_L u-\mu_L(\pi_Ku)$ is linear and
annihilates $P_k$ (if $u\in P_k$ then $\pi_Ku=u$). By the Bramble–Hilbert lemma it
suffices to bound the dual norm $\|F\|$ on the quotient $H^{k+1}(\omega_K)/P_k$.
Using the Peano/remainder representation of $u-\pi_Ku$ (valid with *averaged*
Taylor coefficients, so no pointwise $\partial^{k+1}u$ is required) and Lemma 1.1:

$$F(u)=\mu_L\big(u-\pi_Ku\big)=\sum_{|\alpha|=k+1}\frac{\widehat{\partial^\alpha
u}}{\alpha!}\,\mu_L(\xi^\alpha)\ +\ \text{(higher-order, $O(h^{k+2})$ terms)},$$

where $\widehat{\partial^\alpha u}$ are bounded linear functionals of $u$
(averaged derivatives), so $\big|\widehat{\partial^\alpha u}\big|\le
C|u|_{H^{k+1}(\omega_K)}$. With Lemma 1.1,
$$|F(u)|\le C h_K^{k+1}|u|_{H^{k+1}(\omega_K)}+C h_K^{k+2}|u|_{H^{k+2}(\omega_K)},$$
and the second term is absorbed into the first by scaling ($\omega_K$ has diameter
$O(h_K)$; if $u\in H^{k+2}$ the $h^{k+2}$ term is of higher order, otherwise the
whole estimate degenerates to the $h^{k+1}$ term). Equivalently, the Bramble–Hilbert
dual-norm computation $\|F\|\le C h_K^{k+1}$ follows from Lemma 1.1 applied to the
Peano kernel. $\square$

### 1.3 Recovered-moment estimate

**Proposition 1.3 (corrected moment bound).** Under Assumptions A2–A3, for
$u\in H^{k+1}(\omega_K)$ and every $|\alpha|\le k$,
$$\left|d_{K,\alpha}-\partial^\alpha\pi_Ku(x_K)\right|\le C h_K^{k+1-|\alpha|}
|u|_{H^{k+1}(\omega_K)},$$
where $d_{K,\alpha}=\partial^\alpha q_K(x_K)$ is the recovered moment.

*Proof.* This is exactly the bridge `moment_remainder_le` in
`HOFVM/RecoverySpectral.lean`, with the data bound $E=C h_K^{k+1}|u|$ supplied by
Lemma 1.2. In the scaled basis $\psi_\alpha=(\xi/h_K)^\alpha$, the least-squares
data residual is
$$\big[(M_K^\top W_K)(b-M_K d_{\mathrm{ref}})\big]_\alpha
 =\sum_{L}w_{KL}\,\frac{1}{|L|}\int_L \psi_\alpha\,dx\,
   \cdot\frac1{|L|}\int_L(u-\pi_Ku)\,dx,$$
and each factor $\frac1{|L|}\int_L\psi_\alpha dx = h_K^{-|\alpha|}\mu_L(\xi^\alpha)
=O(1)$ while the second factor is $O(h^{k+1})|u|$ (Lemma 1.2). Hence
$E\le C h^{k+1}|u|$; with $s=\alpha!h_K^{-|\alpha|}$ and spectral bound $c_0$:
$$|d_{K,\alpha}-\partial^\alpha\pi_Ku(x_K)|\le \frac{s E}{c_0}
 = C h_K^{k+1-|\alpha|}|u|_{H^{k+1}(\omega_K)}.\quad\square$$

### 1.4 Proposition 6 (corrected)

**Proposition 1.4.** Under A2–A3, for $u\in H^{k+1}(\omega_K)$,
$$\|u-I_hu\|_{L^2(K)}+h_K\|\nabla(u-I_hu)\|_{L^2(K)}
 \le C h_K^{k+1}|u|_{H^{k+1}(\omega_K)},$$
and globally $\|u-I_hu\|_{L^2(\Omega)}\le Ch^{k+1}|u|_{H^{k+1}(\Omega)}$,
$\|u-I_hu\|_{1,h}\le Ch^k|u|_{H^{k+1}(\Omega)}$.

*Proof.* Split $u-I_hu=(u-\pi_Ku)+(\pi_Ku-p_K)$. The first term is the
Bramble–Hilbert error $O(h^{k+1})$. For the second, using the mean-preservation
$\bar p_K=\bar u_K$,
$$\pi_Ku-p_K=\big(\overline{\pi_Ku}-\bar u_K\big)+\sum_{1\le|\alpha|\le k}
\frac{\partial^\alpha\pi_Ku(x_K)-d_{K,\alpha}}{\alpha!}\big(\xi^\alpha-M_{K,\alpha}\big).$$
By Lemma 1.2 the constant term is $O(h^{k+1})|u|$; by Proposition 1.3 the
coefficients are $O(h^{k+1-|\alpha|})|u|$; and $\|\xi^\alpha-M_{K,\alpha}\|_{L^2(K)}
\le C h^{|\alpha|+1}$, $\|\nabla(\xi^\alpha-M_{K,\alpha})\|_{L^2(K)}\le C h^{|\alpha|}$.
Thus $\|\pi_Ku-p_K\|_{L^2(K)}=O(h^{k+1})|u|$ and $\|\nabla(\pi_Ku-p_K)\|_{L^2(K)}
=O(h^{k+1})|u|$, giving the local estimate. The global $L^2$ bound is the sum; the
$1,h$ bound uses the trace estimate for the jump,
$\|[I_hu-u]\|_{L^2(\sigma)}\le C(h^{-1/2}h^{k+1}+h^{1/2}h^{k})=C h^{k+1/2}|u|$,
so $\eta_\sigma^{1/2}\|[I_hu-u]\|_{L^2(\sigma)}=O(h^k)|u|$. $\square$

---

## 2. Global dual-norm consistency (Assumption 6) — corrected

### 2.1 Face-defect estimate

**Lemma 2.1 (face defect).** Let $D_\sigma=\hat F_{K,\sigma}(I_hu)-F_{K,\sigma}(u)$
where $F_{K,\sigma}(u)=-\int_\sigma\Lambda\nabla u\cdot n\,ds$ is the exact flux.
Then
$$|D_\sigma|\le C h^{k}|u|_{H^{k+1}(\omega_\sigma)}
 \quad\text{and, if additionally }u\in W^{k+1,\infty}(\omega_\sigma),\quad
 |D_\sigma|\le C h^{k+1}|u|_{W^{k+1,\infty}(\omega_\sigma)}.$$

*Proof.* $D_\sigma=D_\sigma^{\mathrm{diff}}+D_\sigma^{\mathrm{pen}}$ with
$D_\sigma^{\mathrm{diff}}=\int_\sigma\Lambda\nabla(u-I_hu)\cdot n\,ds$ and
$D_\sigma^{\mathrm{pen}}=\eta_\sigma\int_\sigma[I_hu]\,ds$.
- Diffusion: trace inequality with $g=\nabla(u-I_hu)$,
$$\|\nabla(u-I_hu)\|_{L^2(\sigma)}
 \le C\big(h^{-1/2}\|\nabla(u-I_hu)\|_{L^2(K\cup L)}
       +h^{1/2}\|\nabla^2(u-I_hu)\|_{L^2(K\cup L)}\big).$$
The two terms are $O(h^{k-1/2})|u|$ and $O(h^{k-1/2})|u|$ (gradient and Hessian
approximation of $\nabla u\in H^k$, $\nabla^2u\in H^{k-1}$ by degree $k-1$, $k-2$
polynomials). Hence $|D_\sigma^{\mathrm{diff}}|\le C|h|^{1/2}\cdot h^{k-1/2}
=C h^k|u|$. Under $W^{k+1,\infty}$, $\nabla(u-I_hu)=O(h^k)$ pointwise on $\sigma$,
so $|D_\sigma^{\mathrm{diff}}|\le C h^{k+1}|u|_{W^{k+1,\infty}}$.
- Penalty: $[I_hu]=[I_hu-u]$ ($u$ continuous), and
$\|[I_hu]\|_{L^2(\sigma)}\le C h^{k+1/2}|u|$ (trace of the $O(h^{k+1})$ error),
so $|D_\sigma^{\mathrm{pen}}|\le\eta_\sigma|\sigma|^{1/2}\|[I_hu]\|_{L^2(\sigma)}
=\eta_0\sigma_{\max} h^{-1}\cdot h^{1/2}\cdot h^{k+1/2}=C h^k|u|$; under
$W^{k+1,\infty}$, $[I_hu]=O(h^{k+1})$ pointwise giving $O(h^{k+1})$. $\square$

### 2.2 Telescoping identity

**Lemma 2.2.** $\mathcal R_h(u;w)=\sum_{\sigma=K|L}D_\sigma(\bar w_K-\bar w_L)
+\sum_{\sigma\in\partial\Omega}D_\sigma\bar w_K$.

*Proof.* $\mathcal R_h(u;w)=\sum_K\bar w_K r_K=\sum_K\bar w_K\sum_{\sigma\subset
\partial K}D_{K,\sigma}$ (with $D_{K,\sigma}=D_\sigma$ oriented out of $K$). Since
$F(u)$ and $\hat F(I_hu)$ are both single-valued (antisymmetric across interior
faces), $D_{K,\sigma}=-D_{L,\sigma}$ for $\sigma=K|L$; the interior pair
contributes $D_\sigma\bar w_K+D_{L,\sigma}\bar w_L=D_\sigma(\bar w_K-\bar w_L)$;
boundary faces contribute $D_\sigma\bar w_K$. $\square$ (Machine-checked in
`HOFVM/DualNormConsistency.lean`.)

### 2.3 Cell-average-difference estimate

**Lemma 2.3.** (i) $|\bar w_K-\bar w_L|\le C(\|\nabla w\|_{L^2(K)}+\|\nabla w\|_{L^2(L)}
+h_\sigma^{-1/2}\|[w]\|_{L^2(\sigma)})$;
(ii) boundary: $|\bar w_K|\le C(\|\nabla w\|_{L^2(K)}+h_\sigma^{-1/2}\|[w]\|_{L^2(\sigma)})$.

*Proof.* (i) Write $\bar w_K-\bar w_L=(\bar w_K-\fint_\sigma w_K)+(\fint_\sigma w_K
-\fint_\sigma w_L)+(\fint_\sigma w_L-\bar w_L)$. The two side terms are bounded by
Poincaré + trace,
$\left|\bar w_K-\fint_\sigma w_K\right|\le|\sigma|^{-1/2}\|w-\bar w_K\|_{L^2(\sigma)}
\le C|\sigma|^{-1/2}h_K^{1/2}\|\nabla w\|_{L^2(K)}=C\|\nabla w\|_{L^2(K)}$; the middle
term is $|\sigma|^{-1/2}\|[w]\|_{L^2(\sigma)}=h_\sigma^{-1/2}\|[w]\|_{L^2(\sigma)}$.
(ii) is the same with $\bar w_L$ replaced by $0$ and $[w]=w$ on $\partial\Omega$. $\square$

### 2.4 Corrected consistency theorem

**Theorem 2.4.**
$$\text{(H}^{k+1}\text{)}\quad |\mathcal R_h(u;w)|\le C h^{k-1}|u|_{H^{k+1}(\Omega)}
\|w\|_{1,h};$$
$$\text{(W}^{k+1,\infty}\text{)}\quad |\mathcal R_h(u;w)|\le C h^{k}|u|_{W^{k+1,\infty}(\Omega)}
\|w\|_{1,h}.$$

*Proof.* By Lemmas 2.2–2.3,
$$|\mathcal R_h|\le C\sum_\sigma|D_\sigma|\Big(\|\nabla w\|_{L^2(K\cup L)}
+h_\sigma^{-1/2}\|[w]\|_{L^2(\sigma)}\Big).$$
The jump part: $\sum_\sigma|D_\sigma|h_\sigma^{-1/2}\|[w]\|\le
(\sum_\sigma h_\sigma\eta_\sigma^{-1}|D_\sigma|^2)^{1/2}(\sum_\sigma\eta_\sigma\|[w]\|^2)^{1/2}$.
With $|D_\sigma|\le C h^k|u|$ (H) or $C h^{k+1}|u|$ (W), $h\eta_\sigma^{-1}=
h\cdot h/(\eta_0\sigma_{\max})=O(h^2)$, and $O(h^{-2})$ facets, the first factor is
$O(h^k)|u|$ resp. $O(h^{k+1})|u|$; the second factor is $\le\|w\|_{1,h}$. The gradient
part: $\sum_\sigma|D_\sigma|\|\nabla w\|_{L^2(K\cup L)}\le C h^k|u|\sum_\sigma\|\nabla w\|_{L^2(K\cup L)}$
and $\sum_\sigma\|\nabla w\|_{L^2(K\cup L)}\le C h^{-1}\|\nabla w\|_{L^2(\Omega)}
\le C h^{-1}\lambda_{\min}^{-1/2}\|w\|_{1,h}$ (Cauchy–Schwarz over $O(h^{-2})$ cells).
Hence the gradient part contributes $O(h^{k-1})|u|$ (H) or $O(h^{k})|u|$ (W). $\square$

**Where the argument stops (H⁺):** the bound $|D_\sigma|=O(h^{k+1})|u|_{H^{k+1}}$
is the missing estimate; it is equivalent to a pointwise flux bound
$\int_\sigma\Lambda\nabla(u-\pi_Ku)\cdot n=O(h^{k+1})|u|_{H^{k+1}}$, which is false
in general (the $L^2(\sigma)$ norm of the Taylor-remainder gradient is exactly
$O(h^{k-1/2})$). The obstruction is intrinsic, not an artifact of the proof.

---

## 3. Local residual (corrected Lemma 7)

**Lemma 3.1.** $r_K=\sum_\sigma D_{K,\sigma}$ satisfies
$$|r_K|\le C h^{k}|u|_{H^{k+1}(\omega_K)}
 \quad\text{and, if }u\in W^{k+1,\infty}(\omega_K),\quad
 |r_K|\le C h^{k+1}|u|_{W^{k+1,\infty}(\omega_K)}.$$

*Proof.* Immediate from Lemma 2.1 and $|r_K|\le\sum_{\sigma\subset\partial K}|D_{K,\sigma}|$
with $O(1)$ faces. Note the paper's $h^{k+1}$ claim with $H^{k+1}$ is not available;
the $H^{k+1}$ order is $h^k$. $\square$

---

## 4. Theorem 8 (energy) — corrected

**Theorem 4.1.** Let A2–A3, A5 (uniform inf–sup $\beta>0$) hold. Then

$$(H^{k+1})\quad\|u-p_h\|_{1,h}\le C h^{k-1}|u|_{H^{k+1}(\Omega)};\qquad
(W^{k+1,\infty})\quad\|u-p_h\|_{1,h}\le C h^{k}|u|_{W^{k+1,\infty}(\Omega)}.$$

*Proof (sign is exact).* $e_h=I_hu-p_h\in X_h^0$; by `eq:weakdisc` and `eq:bform2`,
$$a_h(e_h,w_h)=\sum_K\bar w_K\big(\sum_\sigma\hat F_{K,\sigma}(I_hu)-\int_Kf\big)
=\mathcal R_h(u;w_h)$$
(no sign error — the paper's identity is correct). The inf–sup condition gives
$\beta\|e_h\|_{1,h}\le\sup_{w}\frac{|a_h(e_h,w)|}{\|w\|_{1,h}}=
\sup_w\frac{|\mathcal R_h(u;w)|}{\|w\|_{1,h}}\le C h^{k-1}|u|$ (H) or $Ch^k|u|$ (W)
by Theorem 2.4. Triangle inequality with Proposition 1.4 concludes. $\square$

---

## 5. $L^2$ estimate — corrected (see also `04-l2.md`)

**Theorem 5.1.** Under A2–A3, A5, dual regularity ($\|z\|_{H^2}\le C\|e\|_{L^2}$),
and $u\in W^{k+1,\infty}(\Omega)$:

$$\|u-p_h\|_{L^2(\Omega)}\le C h^{k}|u|_{W^{k+1,\infty}(\Omega)}.$$

*Proof.* $e=u-p_h=(u-I_hu)+e_h$. $\|e\|^2=(e,u-I_hu)+(e,e_h)$.
- $(e,u-I_hu)\le\|e\|\cdot Ch^{k+1}|u|$.
- Adjoint $-\nabla\cdot(\Lambda\nabla z)=e$: $(e_h,e)=(e_h,-\nabla\cdot(\Lambda\nabla z))$.
  The discrete adjoint-consistency defect is
  $$(e_h,e)-a_h(e_h,I_hz)=O(h\|e_h\|_{1,h}\|z\|_{H^2})$$
  (cell-average testing + reconstruction of $z$; see `04-l2.md` for the computation).
  The error equation gives $a_h(e_h,I_hz)=-\mathcal R_h(u;I_hz)$, and the dual-weighted
  consistency is only $O(h^k)$ (Theorem 2.4 with $w=I_hz$, $\|I_hz\|_{1,h}\le C\|z\|_{H^2}$):
  $|\mathcal R_h(u;I_hz)|\le C h^k|u|\|z\|_{H^2}$.
- Therefore $|(e,e_h)|\le Ch\|e_h\|_{1,h}\|z\|_{H^2}+Ch^k|u|\|z\|_{H^2}
  \le C h^{k+1}|u|\|e\|+Ch^k|u|\|e\|=Ch^k|u|\|e\|$.
Hence $\|e\|^2\le Ch^k|u|\|e\|$, i.e. $\|e\|\le Ch^k|u|$. $\square$

The $O(h^{k+1})$ of the paper's Theorem 9 is **not defensible**: it rests on the
false dual-weighted consistency `eq:dualcons` ($O(h^{k+1})$).
