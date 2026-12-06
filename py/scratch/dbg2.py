import numpy as np, math
import sipg_p2_experiment as S
# 测梯度变换：三角 [(0,0),(1,0),(1,1)], φ̂=ξ1 -> ∇_x φ 应 = (1,-1)
P=np.array([[0.,0.],[1.,0.],[1.,1.]]); T=np.array([[0,1,2]])
area,invJT,cent,J=S.tri_geom(P,T[0])
print("J=",J.tolist()," invJT=",invJT.tolist())
lam=np.array([0.2,0.3,0.5])
dphi=S.dphi_ref(lam)@invJT
print("dphi[?]  φ̂=ξ1 是基? 参考基: φ0..φ5")
# φ̂=ξ1 = λ1. 在 P2 Lagrange, λ1 = 0.5*(φ1 + 0.5*(φ3+φ4... )) 复杂。
# 改测已知: 对线性函数 u=x1-x2, 用 P2 插值后梯度应=(1,-1)
# 直接构造 u(x)=x1-x2 在节点值, 求系数, 再求梯度
nodes_lam=[np.array([1,0,0]),np.array([0,1,0]),np.array([0,0,1]),
           np.array([.5,.5,0]),np.array([0,.5,.5]),np.array([.5,0,.5])]
def ufun(x,y): return x-y
coef=np.array([ufun(*(lam[0]*P[0]+lam[1]*P[1]+lam[2]*P[2])) for lam in nodes_lam])
# 在重心求梯度
lamc=np.array([1/3,1/3,1/3]); dphi_c=S.dphi_ref(lamc)@invJT
g=coef@dphi_c
print("插值线性 u=x-y 的梯度:",np.round(g,6),"  期望 (1,-1)")
