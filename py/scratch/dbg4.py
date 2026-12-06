import numpy as np, scipy.sparse.linalg as spla, math
import sipg_p2_experiment as S
Lam=np.array([[1.,0],[0,1.]]); eta=20.
def zero_f(x,y): return 0.0
def gfun(x,y): return x          # u=x 线性
def uex(x,y): return x
P,T=S.build_mesh(8,0.,7)
A,b,cents,areas,faces=S.assemble(P,T,Lam,eta,zero_f,gfun=gfun)
uh=spla.spsolve(A.tocsc(),b)
geoms=S._geoms_cache(P,T)
# 评估 uh 在若干单元重心 vs uex
maxerr=0.0
for k,tri in enumerate(T):
    area,invJT,cent,J=geoms[k]
    coef=uh[6*k:6*k+6]
    lam=np.array([1/3,1/3,1/3]); phi=S.phi_ref(lam)
    uhv=coef@phi
    maxerr=max(maxerr,abs(uhv-uex(cent[0],cent[1])))
print("线性重现 u=x: max|uh-uex| =",f"{maxerr:.3e}")
print("max|uh| =",f"{np.max(np.abs(uh)):.4f}")
# 打印前几个单元系数
for k in range(3):
    print(" coef",k,np.round(uh[6*k:6*k+6],4),"centroid",np.round(geoms[k][2],3))
