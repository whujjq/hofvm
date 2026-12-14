> **SUPERSEDED（2026-12-14 彻底封存）**：属已封存的 LS+SIPG 旧主线/旧方向，仅作历史参考。
> 新主线（高阶 SPD 能量格式）见仓库根 `README.md` 与 `docs/energy-format-workflow.md`。

# Uniform inf–sup for the bounded-domain Dirichlet P2 operator: analytic proof attempt

> **Scope.** This is the proof attempt for the one remaining assumption (A5) in the P2
> energy theorem: $\inf_h \beta_h \ge \beta_0>0$, where
> $\beta_h=\sigma_{\min}(G_h^{-1/2}A_hG_h^{-1/2})$, $A_h$ the eliminated operator
> (least-squares recovery + single-valued SIPG-type flux), $G_h$ the energy-norm Gram.
> **Do not re-derive** the established facts in `docs/boundary-stability.md`,
> `docs/fourier-symbol.md`, `HOFVM/*.lean`; this file builds on them.
>
> **Verdict up front (see §7).** Uniform inf–sup for the *actual* operator is **not
> provable by the coercivity route** — that route is definitively blocked (the α_h<0
> mode at large η₀ is a smooth interior bump with vanishing jumps, so no jump-weighted
> norm can absorb the negative penalty). The correct route is the *operator/injectivity*
> route, and it reduces **exactly** to one clean inequality: a uniform discrete
> Poincaré–Friedrichs (discrete LBB) estimate for the flux-divergence operator $\mathcal L_h$.
> I prove the reduction, the bulk/periodic coercivity with explicit symbol, a diffusion
> lower bound (Lemma B) with explicit constants, and the width-2 boundary-layer
> localization. The one inequality I cannot close is the discrete Poincaré–Friedrichs
> estimate — and it is genuinely the right home of A5 (it is equivalent to uniform
> well-posedness of the scheme, and is not obtainable from the Fourier symbol alone).

---

## 1. Setup and the clean factorization $A_h = \mathcal L_h\circ\mathcal R_h$

Let $U_h=\mathbb R^{n_c}$ be the space of cell-average vectors $u=(u_K)_K$ with the
Euclidean inner product $\langle u,q\rangle = \sum_K u_K q_K$. Let $X_h$ be the image of
the reconstruction–recovery operator
$\mathcal R_h:U_h\to X_h$, the mean-preserving piecewise-P2 map
$\mathcal R_h u = p_h$ with $\frac1{|K|}\int_K p_h = u_K$ (hence $B_h\mathcal R_h=\mathrm{id}$,
where $B_h:X_h\to U_h$, $(B_h w)_K=\bar w_K$ is the cell-average operator).

Define the **flux-divergence** $\mathcal L_h:X_h\to U_h$ by
$$(\mathcal L_h v)_K \;=\; \sum_{\sigma\subset\partial K}\hat F_{K,\sigma}(v),$$
so the cell-balance equation is $\mathcal L_h p_h = (|K|f_K)_K$. Then, by eq.~(bform2) of
the paper,
$$a_h(v,w) = \sum_K \bar w_K \sum_\sigma \hat F_{K,\sigma}(v) = \langle \mathcal L_h v,\; B_h w\rangle,$$
and with $v=\mathcal R_h u$, $w=\mathcal R_h q$:
$$\langle A_h u, q\rangle = a_h(\mathcal R_h u,\mathcal R_h q) = \langle \mathcal L_h\mathcal R_h u, q\rangle.$$

**Proposition 1 (factorization).** $A_h = \mathcal L_h\circ\mathcal R_h$ (as maps on
$U_h$ with the Euclidean inner product), and $G_h$ is the Gram matrix of
$\|u\|_{G_h}^2=\|\mathcal R_h u\|_{1,h}^2$.

**Proof.** The first is the displayed identity (holds for all $q$). The second is the
definition of $G_h$ (see `scripts/infsup_diagnostic.py::build_gram`).

### 1.1 The reduction to $\mathcal L_h$ bounded below

Since $\mathcal R_h$ is an isometry $(U_h,\|\cdot\|_{G_h})\to(X_h,\|\cdot\|_{1,h})$,
substituting $v=\mathcal R_h u$ in the singular-value identity
$\beta_h = \inf_u \frac{\|G_h^{-1/2}A_h u\|}{\|G_h^{1/2}u\|}$ gives

$$\boxed{\ \beta_h \;=\; \inf_{0\ne v\in X_h}\ \frac{\|\mathcal L_h v\|_{G_h^{-1}}}{\|v\|_{1,h}}\ }$$

**Theorem R (reduction).** $\inf_h\beta_h>0$ **iff** the family $\{\mathcal L_h\}$ is
uniformly bounded below: there is $c_0>0$ independent of $h$ with
$$\forall v\in X_h:\qquad \|v\|_{1,h}\ \le\ c_0\,\|\mathcal L_h v\|_{G_h^{-1}}. \tag{PF}$$

By the Banach closed-range / duality argument in finite dimension, (PF) is equivalent to
the uniform surjectivity of the adjoint $\mathcal L_h^*:(U_h,\|\cdot\|_{G_h})\to(X_h,\|\cdot\|_{1,h})^*$,
i.e. to a **discrete LBB condition** for the flux-divergence operator. This is the
cleanest statement the whole problem reduces to. Everything below is either (a) a
provable partial bound, or (b) a precise characterization of why (PF) does not reduce to
anything weaker.

---

## 2. Bulk localization: the difficulty is a width-2 boundary layer

**Fact (numerically exact, `scripts/audit/probe_decompose.py` + this work's probe).**
For the P2 reconstruction the patch is the one vertex ring (3×3 cells). A cell at
distance $d$ (in cells) from $\partial\Omega$ has a *truncated* patch iff $d\le 1$, and
its row couples to cells whose own patch is truncated iff $d\le 2$. Consequently:

* the skew part $A_h-A_h^\top$ is supported on rows/columns with
  $\min(\operatorname{dist}(K,\partial\Omega),\operatorname{dist}(L,\partial\Omega))\le 2$;
* for cells at distance $\ge 3$, the bounded-domain row **equals** the periodic
  (toroidal) row, which is symmetric with real symbol.

Measured on $n=16,32$ (Λ=I, η₀=40, P2): `A_pen` skew mass is $8.2$ on the
`dist<=2` layer and $<10^{-14}$ on `dist>=3`; `A` skew mass is $7.8$ on the layer and
$<10^{-14}$ in the bulk. In the bulk the operator **is** the periodic operator, whose
symbol is $\lambda(\theta)=\frac29[9s-12p+\mu(3s^2+6p-2ps)]\ge\frac{14}{9}s$ (μ=1,
`HOFVM/FourierSymbol.lean`), hence symmetric positive-definite with an explicit spectral
gap.

**Consequence.** The entire loss of symmetry *and* the penalty indefiniteness of the
bounded operator live in a boundary layer of width 2 (an $O(n)$-cell set, versus $O(n^2)$
bulk cells). This is why $\|A_h-A_h^\top\|/\|A_h\|=O(n^{-1})$ (as reported in
`docs/boundary-stability.md`), but — critically — the layer is **not** a small
perturbation in the energy norm: its penalty block has $\lambda_{\min}(\mathrm{sym})\propto-\eta_0$.
So no "periodic + small perturbation" argument applies.

---

## 3. Lemma B: the diffusion lower bound (proved, explicit constants)

Let $s=q_x+q_y$, $p=q_xq_y$, $q_x=1-\cos\theta_x$, $q_y=1-\cos\theta_y$, and
$\mu=\eta_0$. On the torus the three quadratic forms are simultaneously diagonalized by
the Fourier basis (translation invariance), with symbols
$$\sigma_{\mathrm{diff}}(\theta)=\tfrac29(9s-12p),\qquad
\sigma_{\mathrm{pen}}(\theta)=\tfrac{2\mu}{9}(3s^2+6p-2ps).$$

**Lemma B (symbolic).** For all $0\le s\le 4$, $0\le p\le s^2/4$, and all $\mu\ge 1$,
$$9s-12p \;\ge\; 7s - \mu\,(3s^2+6p-2ps).$$

**Proof.** Set $F_\mu(s,p)=2s-12p+\mu(3s^2+6p-2ps)=2s+3\mu s^2+(6\mu-12)p-2\mu sp$;
we must show $F_\mu\ge0$. $F_\mu$ is affine in $p$, so on $0\le p\le s^2/4$ its minimum
is at an endpoint. At $p=0$: $F_\mu=2s+3\mu s^2\ge0$. At $p=s^2/4$:
$$F_\mu(s,s^2/4) = s\big[2+(4.5\mu-3)s-0.5\mu s^2\big].$$
The bracket is a concave quadratic in $s$; on $s\in[0,4]$ its minimum is at an endpoint:
at $s=0$ it is $2>0$; at $s=4$ it is $10(\mu-1)\ge0$. Hence $F_\mu\ge0$. Equality is
attained at the checkerboard mode $(s,p)=(4,4)$ when $\mu=1$. ∎

**Norm-level consequence (torus).** Since the gradient seminorm has symbol $\propto s$
and the cell-average penalty has symbol $\sigma_{\mathrm{pen}}$,
$$D_h^{\mathrm{per}}(v,v)\ \ge\ \tfrac{14}{9}\sum_{K}\|\Lambda^{1/2}\nabla v\|_{L^2(K)}^2
\ -\ P_h^{\mathrm{per}}(v,v),$$
equivalently $a_h^{\mathrm{per}}(v,v)\ge\tfrac{14}{9}\sum_K\|\Lambda^{1/2}\nabla v\|^2$,
recovering `FourierSymbol.lean`. **This is the analogue of Lemma B in the roadmap**: the
diffusion part alone is indefinite (its symbol equals $-8/3$ at the checkerboard
$(s,p)=(4,4)$), but its entire negative part is absorbed by the (periodic, PSD) penalty.
Note the crucial sign: the negative diffusion direction *is* the checkerboard mode, whose
penalty is maximal.

---

## 4. Penalty sign control: why small η₀ closes, why large η₀ cannot

### 4.1 Small η₀ (coercive regime η₀∈{1,4})

For η₀∈{1,4} the numerics give $\alpha_h>0$ uniformly. The structural reason: the
bounded operator equals the periodic operator in the bulk, and the boundary-layer defect
is of size $O(\eta_0)$ relative to the (η₀-growing) coercivity constant. A complete proof
would run:

1. $a_h^{\mathrm{per}}(v,v)\ge c_{\mathrm{per}}\|v\|^2_{1,h,\mathrm{per}}$ (symbol, §3);
2. $a_h^{\mathrm{bdd}} = a_h^{\mathrm{per}} - E_h$ where $E_h$ is the width-2 boundary
   quadratic form (§2);
3. for η₀ small, $E_h(v,v)\le \epsilon(\eta_0)\,\|v\|^2_{1,h,\mathrm{bdd}}$ with
   $\epsilon\to0$ as η₀→0 (the defect enters only through the truncated-patch
   reconstruction on $O(n)$ cells and the one-sided boundary flux/penalty).

Step 3 is the only unproved step for this regime; it is a boundary-layer trace estimate
and is **not** obstructed — it is the honest reason the η₀∈{1,4} coercivity in
`docs/boundary-stability.md` is provable.

### 4.2 Large η₀: the coercivity route is *provably* blocked

For η₀ large, $\alpha_h<0$ and the negative eigenmode is a **smooth interior bump**
(`docs/boundary-stability.md` §2: ring masses $r_0=0.007,\ r_1=0.060$, not localized).
For such a bump $v$ (reconstruction of the averages of a fixed smooth $u$):

* the jumps scale like $\|[v]\|_{L^2(\sigma)}\sim h$, so the energy-norm jump part
  $\sum_\sigma\eta_\sigma\|[v]\|^2 \sim \eta_0\,h\ \to 0$;
* yet the actual penalty $P_h(v,v)$ stays $O(1)$ *negative* (measured $P=-1.11$ at
  η₀=40, robust in $h$).

Therefore there is **no** constant $C$ with $P_h(v,v)\ge -C\sum_\sigma\eta_\sigma\|[v]\|^2$:
the negative penalty acts on a direction where the jumps are negligible. This is not a
gap in the proof — it is a proof that *no* jump-weighted (Gårding-type) lower bound can
rescue coercivity at large η₀. The inf–sup must come from the **operator** (the skew
part / the injectivity of $\mathcal L_h$), not from the symmetric part.

---

## 5. Boundary term (route 3): exact summation-by-parts loss

Write the penalty with $\bar v_K^\sigma=\frac1{|\sigma|}\int_\sigma v_K\,ds$ the face
average:
$$P_h(v,v)=\sum_{\sigma=K|L}\eta_\sigma|\sigma|\big(\bar v_K^\sigma-\bar v_L^\sigma\big)(\bar v_K-\bar v_L)
+\sum_{\sigma\subset\partial K}\eta_\sigma|\sigma|\,\bar v_K^\sigma\,\bar v_K .$$

On the torus the interior sum is PSD (symbol $3s^2+6p-2ps\ge0$). The exact PSD loss is the
**boundary-layer quadratic form**
$$E_h^{\mathrm{pen}}(v,v):=P_h^{\mathrm{per}}(v,v)-P_h^{\mathrm{bdd}}(v,v),$$
which is (i) supported on the width-2 layer of §2, (ii) **indefinite** with
$\lambda_{\min}(\mathrm{sym})\propto-\eta_0$, and (iii) — by §4.2 — **not** controlled by
$\sum_{\sigma\subset\partial\Omega}\eta_\sigma\|[v]\|^2$, because its negative direction
is the smooth interior bump. Hence the boundary term is not absorbable; it is the exact
source of the α_h<0 failure, and simultaneously *not* the source of any β_h failure
(β_h stays positive because $\mathcal L_h$ stays injective).

---

## 6. The cleanest provable reduction and the exact missing inequality

Putting §1–§5 together, the strongest honest statement that closes almost everything is:

**Theorem (reduction + partial proof).** Let $E_h$ be the width-2 boundary-layer
quadratic form of §5. Then for every $v\in X_h$,
$$\langle A_h^{\mathrm{sym}} v,v\rangle
\;\ge\; \tfrac{14}{9}\sum_K\|\Lambda^{1/2}\nabla v\|^2_{L^2(K)}
\;-\; E_h^{\mathrm{pen}}(v,v),$$
so the *bulk* is uniformly coercive with explicit constant, and uniform inf–sup holds
**iff** the flux-divergence $\mathcal L_h$ satisfies the uniform bound

$$\boxed{\ \sum_{K}\|\Lambda^{1/2}\nabla v\|_{L^2(K)}^2 + \sum_\sigma\eta_\sigma\|[v]\|_{L^2(\sigma)}^2
\;\le\; C_0\,\|\mathcal L_h v\|_{G_h^{-1}}^2 \qquad \forall v\in X_h,\ } \tag{PF}$$

with $C_0$ independent of $h$ (and of η₀). The right side, unpacked, is the dual of the
energy norm:
$$\|\mathcal L_h v\|_{G_h^{-1}}=\sup_{0\ne w\in X_h}\frac{a_h(v,w)}{\|w\|_{1,h}}.$$

**(PF) is the one missing inequality.** It is the discrete analogue of
$\|\nabla u\|_{L^2}\le C\|\operatorname{div}(\Lambda\nabla u)\|_{H^{-1}}$ plus
Friedrichs — i.e. it *is* the ellipticity/invertibility of the FV operator, stated
uniformly in $h$ and in the penalty. It cannot be obtained from the Fourier symbol,
which only captures the translation-invariant bulk; closing it requires a genuine
discrete analysis step (a discrete maximum principle, or an Aubin–Nitsche duality using
the reproduction/consistency of the recovery — the scheme is consistent and the
diffusion part is a classical well-posed linear FV/MPFA operator).

Equivalently (by the isometry of $\mathcal R_h$), (PF) is the **discrete
Poincaré–Friedrichs inequality on the cell-average space**:
$$\sum_K\|\nabla(\mathcal R_h u)\|^2_{L^2(K)}
\;\le\; C_0\ \Big\|\big(\textstyle\sum_{\sigma\subset\partial K}\hat F_{K,\sigma}(\mathcal R_h u)\big)_K\Big\|^2_{G_h^{-1}} + \text{(boundary jumps)}.$$

---

## 7. Honest verdict

**Provable now.** (i) the exact factorization $A_h=\mathcal L_h\mathcal R_h$ and the
reduction of $\inf_h\beta_h>0$ to (PF); (ii) bulk/periodic coercivity with explicit
symbol $\lambda\ge(14/9)s$; (iii) **Lemma B**, the diffusion lower bound
$9s-12p\ge 7s-\mu(3s^2+6p-2ps)$ for $\mu\ge1$ (full two-variable proof, tight at the
checkerboard); (iv) the width-2 boundary-layer localization of all non-symmetry and
penalty indefiniteness; (v) a rigorous *obstruction*: no jump-weighted norm can absorb
the negative penalty at large η₀, so the coercivity route (α_h) is provably dead, not
merely unfinished.

**Not provable by this route, and where it breaks.** The one step that does not close is
(PF), the uniform discrete Poincaré–Friedrichs / LBB estimate for the flux-divergence
operator. Everything else reduces cleanly to it. This is not a cosmetic gap: (PF) is
equivalent to the uniform well-posedness of the scheme, i.e. to A5 itself, so *any*
proof of $\inf_h\beta_h>0$ must at some point establish (PF) (or something strictly
stronger, e.g. a uniform bound on $\|A_h^{-1}\|_{G_h\to G_h}$).

**Assessment.** $\inf_h\beta_h>0$ is **plausibly true** — the numerical evidence is
uniform and the operator is a consistent, locally-elliptic FV operator whose bulk is
explicitly coercive — but it is **not** provable from the periodic Fourier symbol alone,
and the coercivity-based shortcut is definitively closed. The correct, and I believe
closable, next step is a discrete maximum-principle / Aubin–Nitsche duality argument that
establishes (PF) by using the reproduction property of the recovery against the known
ellipticity of the bulk operator. Until (PF) is proven, A5 remains an honest assumption,
and the paper's coercivity conclusions should continue to be stated for η₀∈{1,4} only
(as already recommended in `docs/boundary-stability.md`).

*Probes backing this file (read-only, under `/tmp`): symbol scan for Lemma B constants,
bulk/localization skew split, `A=A_{\mathrm{diff}}+A_{\mathrm{pen}}` to $10^{-14}$.*
