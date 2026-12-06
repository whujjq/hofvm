import numpy as np, math
import sipg_p2_experiment as S
Lam=np.array([[1.,0],[0,1.]]); eta=20.
def make_f(Lam):
    def f(x,y):
        uxx=-math.pi**2*math.sin(math.pi*x)*math.sin(math.pi*y)
        uyy=-math.pi**2*math.sin(math.pi*x)*math.sin(math.pi*y)
        uxy=math.pi**2*math.cos(math.pi*x)*math.cos(math.pi*y)
        return -(Lam[0,0]*uxx+(Lam[0,1]+Lam[1,0])*uxy+Lam[1,1]*uyy)
    return f
f=make_f(Lam)
P,T=S.build_mesh(16,0.,7)
geoms=S._geoms_cache(P,T)
# 积分 ∫∫ f
tot=0.0
for k,tri in enumerate(T):
    area,invJT,cent,J=geoms[k]
    for (lam,w) in S.tri_quad():
        lam=np.asarray(lam)
        x=lam[0]*P[tri[0]]+lam[1]*P[tri[1]]+lam[2]*P[tri[2]]
        tot+=area*w*f(x[0],x[1])
print("∫∫f (求积) =",round(tot,4),"  解析 2π²/4 =",round(2*math.pi**2/4,4))
# 装配 A,b，检查 b 与一个已知量：取 v=1（每单元常数），∑_K ∫_K f 应 = ∑b 对应常数分量
A,b,cents,areas,faces=S.assemble(P,T,Lam,eta,f)
# 检查 A 的对角量级 vs 惩罚量级
import scipy.sparse as sp
print("A 形状",A.shape," nnz",A.nnz)
print("max|A|",abs(A).max()," max|b|",abs(b).max())
# 取一个内部单元，打印其 6x6 局部块的对角
k=len(T)//2
Ad=A.toarray()[6*k:6*k+6,6*k:6*k+6]
print("单元",k,"局部块对角:",np.round(np.diag(Ad),3))
print("该单元 b[6k:6k+6]:",np.round(b[6*k:6*k+6],5))
print("单元面积",round(areas[k],6))
