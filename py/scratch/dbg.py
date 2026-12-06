import numpy as np, scipy.sparse.linalg as spla, math
import sipg_p2_experiment as S
Lam = np.array([[1.0,0],[0,1.0]]); eta=20.0
def uex(x,y): return math.sin(math.pi*x)*math.sin(math.pi*y)
def make_f(Lam):
    Lxx,Lxy,Lyx,Lyy = Lam[0,0],Lam[0,1],Lam[1,0],Lam[1,1]
    def f(x,y):
        uxx=-math.pi**2*math.sin(math.pi*x)*math.sin(math.pi*y)
        uyy=-math.pi**2*math.sin(math.pi*x)*math.sin(math.pi*y)
        uxy=math.pi**2*math.cos(math.pi*x)*math.cos(math.pi*y)
        return -(Lxx*uxx+(Lxy+Lyx)*uxy+Lyy*uyy)
    return f
def eval_uh(uh,geoms,P,T,xq):
    # 找含 xq 的单元，重心坐标求值
    best=None;bd=1e9
    for k,tri in enumerate(T):
        area,invJT,cent,J = geoms[k]
        d=np.linalg.norm(cent-xq)
        if d<bd: bd=d;best=k
    tri=T[best]; coef=uh[6*best:6*best+6]
    lam=np.array([1/3,1/3,1/3]); phi=S.phi_ref(lam)
    return coef@phi
for n in [4,8,16]:
    P,T=S.build_mesh(n,0.0,7)
    A,b,cents,areas,faces=S.assemble(P,T,Lam,eta,make_f(Lam))
    uh=spla.spsolve(A.tocsc(),b)
    geoms=S._geoms_cache(P,T)
    print(f"n={n}: max|uh|={np.max(np.abs(uh)):.4f}")
    for (xq,yq) in [(0.5,0.5),(0.25,0.25),(0.75,0.75),(0.5,0.25)]:
        uv=eval_uh(uh,geoms,P,T,np.array([xq,yq]))
        print(f"   ({xq},{yq}): uh={uv:+.4f} uex={uex(xq,yq):+.4f}")
