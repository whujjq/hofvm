#!/usr/bin/env python3
"""cart-1 独立抽查（审查 Part D）：精确有理算术验证 spec 的承重恒等式。
不信任 spec 的任何断言，全部重算。输出即证据。"""
import sympy as sp

t, th = sp.symbols('t theta', real=True)
A_tilde = {
    (-2,-2): 82, (-2,-1): -685, (-2,0): 219, (-2,1): 449, (-2,2): -65,
    (-1,-1): 6142, (-1,0): -3060, (-1,1): -2846, (-1,2): 449,
    (0,0): 5682, (0,1): -3060, (0,2): 219,
    (1,1): 6142, (1,2): -685,
    (2,2): 82,
}
def A(s, tt):
    return A_tilde.get((min(s,tt), max(s,tt)), A_tilde.get((min(-s,-tt), max(-s,-tt)), 0))

# 0) 对称性 A_{s,t}=A_{t,s}=A_{-s,-t}
sym_ok = all(A(s,tt) == A(tt,s) and A(s,tt) == A(-s,-tt) for s in range(-2,3) for tt in range(-2,3))
print("P0 Ã 对称 (s,t)->(t,s)->(-s,-t):", sym_ok)

# 1) κ 从 Ã 的 Toeplitz 化
kappa = [sp.Rational(sum(A(d+i, i) for i in range(-2,3) if -2 <= d+i <= 2), 10080) for d in range(5)]
print("κ =", kappa)
kappa_claimed = [sp.Rational(259,144), sp.Rational(-107,144), sp.Rational(-43,180), sp.Rational(449,5040), sp.Rational(-13,2016)]
print("P1a κ 与 spec 声明逐位一致:", kappa == kappa_claimed)

# 2) 符号恒等 rho = κ0 + 2Σκm cos(mθ)  =?  t(1260+420t-189t^2-65t^3)/630, t=1-cosθ
cos = 1 - t
cos2 = 2*cos**2 - 1; cos3 = 4*cos**3 - 3*cos; cos4 = 8*cos**4 - 8*cos**2 + 1
rho_poly = sp.expand(kappa[0] + 2*(kappa[1]*cos + kappa[2]*cos2 + kappa[3]*cos3 + kappa[4]*cos4))
rho_claimed = sp.expand(t*(1260 + 420*t - 189*t**2 - 65*t**3)/630)
print("P1b 符号闭式恒等 rho_poly - rho_claimed =", sp.simplify(rho_poly - rho_claimed))
# q(t) > 0 on (0,2]：判别式检查（系数符号 + 端点 + 单调区间采样导数根）
q = 1260 + 420*t - 189*t**2 - 65*t**3
dq = sp.diff(q, t)
roots = [r for r in sp.nroots(dq) if abs(sp.im(r)) < 1e-12 and 0 < sp.re(r) <= 2]
vals = [q.subs(t, 0), q.subs(t, 2)] + [q.subs(t, sp.re(r)) for r in roots]
print("P2 q(t) 在 [0,2] 采样值（>0 即无根）:", [sp.N(v, 6) for v in vals], "全部正:", all(v > 0 for v in vals))

# 3) 通量系数 -> κ 的散度恒等: κ_m = γ_m - γ_{m+1}
c = [sp.Rational(259,288), sp.Rational(5,32), sp.Rational(-119,1440), sp.Rational(13,2016)]
gamma = {}
for m in range(4):
    gamma[-m] = c[m]; gamma[m+1] = -c[m]
kap_from_flux = [sp.simplify(gamma.get(m,0) - gamma.get(m+1,0)) for m in range(5)]
print("P3 通量散度恒等 κ(γ(c)) == κ(Ã):", kap_from_flux == kappa)

# 4) P4 逐单元精确性（1D，h=1）：Σ_{s,t} Ã_{s,t}·avg(x^a, cell s)·avg(x^b, cell t)/10080 = ∫_0^1 a x^{a-1} b x^{b-1} dx
x = sp.Symbol('x')
def avg_monomial(a, s):
    return sp.integrate((x+s)**a, (x, 0, 1))
def resid(a, b):
    lhs = sum(A(s,tt)*avg_monomial(a,s)*avg_monomial(b,tt) for s in range(-2,3) for tt in range(-2,3))/10080
    rhs = sp.integrate(sp.diff(x**a, x)*sp.diff(x**b, x), (x, 0, 1))
    return sp.simplify(lhs - rhs)
r15 = [(a,b,resid(a,b)) for a in range(5) for b in range(a,5)]
print("P4a P₄ 15 对单项式残差全零:", all(r == 0 for _,_,r in r15), "| 非零者:", [(a,b) for a,b,r in r15 if r != 0])
sharp = [(a,b,resid(a,b)) for a,b in [(5,1),(5,5),(6,1)]]
print("P4b 尖锐性 P₅/外 (5,1),(5,5),(6,1) 残差非零:", all(r != 0 for _,_,r in sharp), sharp)

# 5) 2D 质量符号 m(t) ≥ 1 在 [0,2]
m = (56700 + 9450*t + 2520*t**2 - 2055*t**3 - 623*t**4)/56700
dm = sp.diff(m, t)
mroots = [r for r in sp.nroots(dm) if abs(sp.im(r)) < 1e-12 and 0 <= sp.re(r) <= 2]
mvals = [m.subs(t,0), m.subs(t,2)] + [m.subs(t, sp.re(r)) for r in mroots]
print("P5 m(t) 临界点采样（≥1 即证）:", [sp.N(v,6) for v in mvals], "全部≥1:", all(v >= 1 for v in mvals))
print("m(0) =", m.subs(t,0), " m(2) =", sp.N(m.subs(t,2),6))
