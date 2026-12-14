# Ready-to-integrate LaTeX for the affected parts of Section 3

Replace the corresponding blocks of `paper/main.tex`. Macros assume the existing
preamble ($\avg{\cdot}, \jmp{\cdot}, \Fhat, \ngh, \snorm{\cdot}, \norm{\cdot}$).
Two changes of hypothesis are required; they are stated explicitly, not smuggled.

---

### (a) Assumption 1 — add the pointwise regularity the consistency actually needs

```latex
\begin{assumption}[ellipticity and coefficient regularity]\label{as:ellip}
The tensor $\Lambda$ is symmetric and uniformly positive definite,
$0<\lambda_{\min}\le \lambda_{\max}<\infty$, as in \eqref{eq:ellip}. For the
high-order analysis we assume the solution satisfies
\begin{equation}
  u\in W^{k+1,\infty}(\Omega)
  \qquad\text{(pointwise regularity for the flux-consistency analysis)}
  \label{eq:wpreg}
\end{equation}
with $\norm{u}_{W^{k+1,\infty}(\Omega)}$ finite, in addition to the weaker
$u\in H^{k+1}(\Omega)$ which suffices for the approximation property
(Proposition~\ref{prop:approx}). For constant SPD $\Lambda$ on the square the
adjoint problem enjoys $H^2$ regularity.
\end{assumption}
```

**Why:** the face-defect and consistency estimates (Lemma~\ref{lem:localresid},
Assumption~\ref{as:consistency}) need pointwise Taylor control of
$\nabla(u-\pi_K u)$ on faces; $H^{k+1}$ alone gives one order less.

---

### (b) Proposition 6 — corrected proof (moment cancellation + projection reference)

```latex
\begin{proposition}[Sobolev approximation of the reconstruction]
\label{prop:approx}
Under Assumptions \ref{as:mesh}--\ref{as:recovery} and Proposition
\ref{lem:reproduction}, for $u\in H^{k+1}(\Omega)$ the reconstruction from exact
cell averages satisfies \eqref{eq:approx-local} and \eqref{eq:approx-global}.
\end{proposition}

\begin{proof}
Let $\pi_K u$ denote a bounded $P_k$ projection of $u$ on the patch $\omega_K$
(the averaged Taylor polynomial, or the $L^2(\omega_K)$-projection), so that its
coefficients $\partial^\alpha\pi_K u(x_K)$ are well-defined linear functionals of
$u\in H^{k+1}(\omega_K)$ for every $|\alpha|\le k$. (We do \emph{not} use the
pointwise derivative $\partial^\alpha u(x_K)$ for $|\alpha|=k$, which need not
exist.) We first bound the cell-average residual. For $L\in\omega_K$ and
$|\alpha|=k+1$, expanding $\xi=x-x_K=(x-x_L)+(x_L-x_K)=:\xi'+\Delta$ and using
that $x_L$ is the centroid of $L$ ($\int_L\xi'\,dx=0$),
\begin{equation}
  \frac1{|L|}\int_L\xi^\alpha\,dx
  =\Delta^\alpha+\sum_{\substack{\beta\le\alpha\\|\beta|\ge2}}
    \binom{\alpha}{\beta}\Delta^{\alpha-\beta}\frac1{|L|}\int_L(\xi')^\beta\,dx
  =O(h_K^{k+1}) .
  \label{eq:momentcancel}
\end{equation}
By the Bramble--Hilbert lemma (applied to the linear functional
$F(u)=\frac1{|L|}\int_L(u-\pi_K u)\,dx$, which annihilates $P_k$, together with
\eqref{eq:momentcancel} on the Peano kernel),
\begin{equation}
  \Bigl|\frac1{|L|}\int_L(u-\pi_Ku)\,dx\Bigr|
  \le C h_K^{k+1}\snorm{u}_{H^{k+1}(\omega_K)} .
  \label{eq:cellavgres}
\end{equation}
\emph{A direct Cauchy--Schwarz argument would give only $O(h_K^k)$; the
$O(h_K^{k+1})$ is due to the cancellation in \eqref{eq:momentcancel}.} Inserting
\eqref{eq:cellavgres} as the data bound in the spectral bridge
$|d_{K,\alpha}-\partial^\alpha\pi_Ku(x_K)|\le s\cdot E/c_0$ with
$s=\alpha!\,h_K^{-|\alpha|}$, $E=Ch_K^{k+1}\snorm{u}_{H^{k+1}(\omega_K)}$,
\begin{equation}
  \bigl|d_{K,\alpha}-\partial^\alpha\pi_K u(x_K)\bigr|
  \le C h_K^{k+1-|\alpha|}\snorm{u}_{H^{k+1}(\omega_K)} .
  \label{eq:momenta}
\end{equation}
Writing $\pi_Ku-p_K=\bigl(\overline{\pi_Ku}-\bar u_K\bigr)+\sum_{1\le|\alpha|\le k}
\frac{\partial^\alpha\pi_Ku(x_K)-d_{K,\alpha}}{\alpha!}(\xi^\alpha-M_{K,\alpha})$
and using $\|\xi^\alpha-M_{K,\alpha}\|_{L^2(K)}=O(h_K^{|\alpha|+1})$,
$\|\nabla(\xi^\alpha-M_{K,\alpha})\|_{L^2(K)}=O(h_K^{|\alpha|})$, one obtains
\eqref{eq:approx-local}; the global estimates follow by summation. The jump bound
for \eqref{eq:approx-global} uses the trace estimate
$\|\jmp{I_hu-u}\|_{L^2(\sigma)}\le C(h^{-1/2}h^{k+1}+h^{1/2}h^{k})=Ch^{k+1/2}\snorm{u}$.
\end{proof}
```

---

### (c) Lemma 7 — corrected order

```latex
\begin{lemma}[local cell residual]\label{lem:localresid}
Under Assumptions \ref{as:ellip}--\ref{as:approx} and \eqref{eq:wpreg}, the cell
residual $r_K=\sum_{\sigma\subset\partial K}\Fhat_{K,\sigma}(I_hu)-\int_K f\,dx$
satisfies
\begin{equation}
  |r_K|\le C h^{k+1}\norm{u}_{W^{k+1,\infty}(\omega_K)} .
  \label{eq:localresid}
\end{equation}
Under only $u\in H^{k+1}(\omega_K)$ the available bound is one order weaker,
$|r_K|\le C h^k\snorm{u}_{H^{k+1}(\omega_K)}$.
\end{lemma}

\begin{proof}
Write $r_K=\sum_{\sigma}D_{K,\sigma}$ with
$D_{K,\sigma}=\Fhat_{K,\sigma}(I_hu)+\int_\sigma\Lambda\nabla u\cdot n\,ds$
(the flux defect). The diffusion part is
$\int_\sigma\Lambda\nabla(u-I_hu)\cdot n\,ds$: under \eqref{eq:wpreg},
$\nabla(u-I_hu)=O(h^k)$ pointwise on $\sigma$, hence this is $O(h^{k+1})$; the
penalty part $\eta_\sigma\int_\sigma\jmp{I_hu}\,ds$ is likewise $O(h^{k+1})$ since
$\jmp{I_hu}=\jmp{I_hu-u}=O(h^{k+1})$ pointwise. With $O(1)$ faces per cell,
\eqref{eq:localresid} follows. Under $H^{k+1}$ alone the trace of the gradient
error gives only $O(h^k)$ per face (cf.\ Remark~\ref{rem:wp}).
\end{proof}
```

---

### (d) Assumption 6 — corrected consistency (with the $W^{k+1,\infty}$ hypothesis)

```latex
\begin{assumption}[consistency in the discrete dual norm]\label{as:consistency}
Let $r_K$ and $\mathcal R_h(u;w_h)=\sum_K\bar w_K r_K$ be as in
\eqref{eq:residual}. Under \eqref{eq:wpreg} there is $C$ independent of $h$ such that
\begin{equation}
  |\mathcal R_h(u;w_h)|\le C h^k\norm{u}_{W^{k+1,\infty}(\Omega)}\norm{w_h}_{1,h}
  \qquad\forall w_h\in X_h .
  \label{eq:consistency}
\end{equation}
Under only $u\in H^{k+1}(\Omega)$ the available bound is
$|\mathcal R_h(u;w_h)|\le C h^{k-1}\snorm{u}_{H^{k+1}(\Omega)}\norm{w_h}_{1,h}$.
The local bound of Lemma~\ref{lem:localresid} does not by itself imply
\eqref{eq:consistency}; the required cancellation is the flux-antisymmetry
telescoping
$\mathcal R_h(u;w)=\sum_{\sigma=K|L}D_\sigma(\bar w_K-\bar w_L)
+\sum_{\sigma\subset\partial\Omega}D_\sigma\bar w_K$, followed by the
cell-average-difference estimate of Lemma~\ref{lem:celldiff}.
\end{assumption}

\begin{lemma}[cell-average difference]\label{lem:celldiff}
There is $C$ independent of $h$ such that for every interior face $\sigma=K|L$
and every $w\in H^1(K)\times H^1(L)$,
\begin{equation}
  |\bar w_K-\bar w_L|\le C\Bigl(\norm{\nabla w}_{L^2(K)}+\norm{\nabla w}_{L^2(L)}
  +h_\sigma^{-1/2}\norm{\jmp{w}}_{L^2(\sigma)}\Bigr),
\end{equation}
and on a boundary face $\sigma\subset\partial K$,
$|\bar w_K|\le C(\norm{\nabla w}_{L^2(K)}+h_\sigma^{-1/2}\norm{\jmp{w}}_{L^2(\sigma)})$.
\end{lemma}

\begin{proof}
Split $\bar w_K-\bar w_L=(\bar w_K-\fint_\sigma w_K)+(\fint_\sigma w_K-\fint_\sigma w_L)
+(\fint_\sigma w_L-\bar w_L)$; the first and third terms are bounded by the
Poincar\'e--trace inequality, the middle by $\|\jmp{w}\|_{L^2(\sigma)}/|\sigma|^{1/2}$.
\end{proof}
```

---

### (e) Theorem 8 — corrected statement

```latex
\begin{theorem}[broken energy estimate]\label{thm:energy}
Let Assumptions \ref{as:ellip}--\ref{as:consistency} hold (with \eqref{eq:wpreg})
and let $p_h$ solve \eqref{eq:balance}. Then
\begin{equation}
  \norm{u-p_h}_{1,h}\le C h^k\norm{u}_{W^{k+1,\infty}(\Omega)} .
  \label{eq:energyest}
\end{equation}
\end{theorem}

\begin{proof}
Write $u-p_h=(u-I_hu)+e_h$, $e_h=I_hu-p_h\in X_h^0$. By the inf--sup condition
\eqref{eq:infsup}, $\beta\norm{e_h}_{1,h}\le\sup_{w}\frac{|a_h(e_h,w)|}{\norm{w}_{1,h}}$.
From \eqref{eq:weakdisc}--\eqref{eq:bform2},
\begin{equation}
  a_h(e_h,w_h)=\sum_K\bar w_K\Bigl(\sum_\sigma\Fhat_{K,\sigma}(I_hu)-\int_K f\Bigr)
  =\mathcal R_h(u;w_h)
\end{equation}
(an exact identity, no sign error). Consistency \eqref{eq:consistency} gives
$\beta\norm{e_h}_{1,h}\le Ch^k\norm{u}_{W^{k+1,\infty}}$; the triangle inequality
with \eqref{eq:approx-global} concludes.
\end{proof}
```

---

### (f) Assumption 7 and Theorem 9 — corrected dual/L² statements

```latex
\begin{assumption}[dual regularity]\label{as:dual}
Let $e=u-u_h$ and let $z$ solve $-\nabla\cdot(\Lambda\nabla z)=e$ in $\Omega$,
$z=0$ on $\partial\Omega$, with $\norm{z}_{H^2(\Omega)}\le C_{\mathrm{dual}}
\norm{e}_{L^2(\Omega)}$ (available for constant SPD $\Lambda$ on the square).
With $e_h=I_hu-u_h$, the discrete adjoint-consistency defect is first-order,
\begin{equation}
  \bigl|(e_h,e)_{L^2}-a_h(e_h,I_hz)\bigr|
  \le Ch\norm{e_h}_{1,h}\norm{z}_{H^2(\Omega)},
  \label{eq:adjoint}
\end{equation}
and the dual-weighted consistency is
\begin{equation}
  \bigl|\mathcal R_h(u;I_hz)\bigr|\le C h^{k}\norm{u}_{W^{k+1,\infty}(\Omega)}
  \norm{z}_{H^2(\Omega)} .
  \label{eq:dualcons}
\end{equation}
\end{assumption}

\begin{theorem}[$L^2$ estimate]\label{thm:l2}
Under Assumptions \ref{as:ellip}--\ref{as:dual} (with \eqref{eq:wpreg}),
\begin{equation}
  \norm{u-p_h}_{L^2(\Omega)}\le C h^{k}\norm{u}_{W^{k+1,\infty}(\Omega)} .
  \label{eq:l2est}
\end{equation}
\end{theorem}

\begin{proof}
$e=u-p_h=(u-I_hu)+e_h$; $\norm{e}_{L^2}^2=(e,u-I_hu)+(e,e_h)$. The first term is
$O(h^{k+1})\norm{u}$. For the second, \eqref{eq:adjoint} and the error equation
$a_h(e_h,I_hz)=-\mathcal R_h(u;I_hz)$ give
$|(e,e_h)|\le Ch\norm{e_h}_{1,h}\norm{z}_{H^2}
+|\mathcal R_h(u;I_hz)|$, and \eqref{eq:dualcons} with
$\norm{e_h}_{1,h}\le Ch^k\norm{u}$ (Theorem~\ref{thm:energy}) and
$\norm{z}_{H^2}\le C\norm{e}$ yield $|(e,e_h)|\le Ch^k\norm{u}\norm{e}$. Hence
$\norm{e}^2\le Ch^k\norm{u}\norm{e}$.
\end{proof}
```

**Note on the $L^2$ order:** \eqref{eq:dualcons} is $O(h^k)$, not $O(h^{k+1})$.
This is forced by the structural fact $\mathcal R_h(u;I_hz)=\sum_\sigma
D_\sigma(\bar z_K-\bar z_L)$ and $\sum_\sigma|\bar z_K-\bar z_L|\le Ch^{-1}\|z\|_{H^1}$.
The paper's original `eq:dualcons` ($O(h^{k+1})$) is unattainable, and with it the
$O(h^{k+1})$ $L^2$ theorem. The corrected $L^2$ order is $O(h^k)$, matching the
observed P2 order 2.
