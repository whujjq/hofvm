#!/usr/bin/env python3
"""Manufactured-solution study for cm-sipg-p1 on periodic Cartesian meshes."""
import json
import numpy as np

PENALTY = 4.0

def run(n):
    h = 1.0 / n
    nc = n*n
    nd = 3*nc
    A = np.zeros((nd, nd))
    b = np.zeros(nd)
    def base(i,j): return 3*((j % n)*n + (i % n))
    # Cell gradient energy.
    for j in range(n):
        for i in range(n):
            q = base(i,j)
            A[q+1,q+1] += h*h
            A[q+2,q+2] += h*h
    # Interface bilinear form in coefficient vectors for jump j0+j1*t, avg normal derivative g.
    def outer(u,v,s): A[:] += s*np.outer(u,v)
    faces=[]
    for j in range(n):
        for i in range(n):
            faces.append((base(i,j),base(i+1,j),0,1))
            faces.append((base(i,j),base(i,j+1),1,1))
    for K,L,axis,side in faces:
        j0=np.zeros(nd); j1=np.zeros(nd); g=np.zeros(nd)
        tK=K+(1 if axis==0 else 2); tL=L+(1 if axis==0 else 2)
        normal=side
        j0[K] += 1; j0[L] -= 1
        if axis==0:
            j0[K+1] += side*h/2; j0[L+1] -= -side*h/2
            j1[K+2] += h; j1[L+2] -= h
        else:
            j0[K+2] += side*h/2; j0[L+2] -= -side*h/2
            j1[K+1] += h; j1[L+1] -= h
        g[tK] += normal/2; g[tL] += normal/2
        outer(g,j0,-h); outer(j0,g,-h)
        outer(j0,j0,PENALTY); outer(j1,j1,PENALTY/12)
    # Exact-enough Gauss integration of f=8*pi^2*u against the local P1 basis.
    gx,gw=np.polynomial.legendre.leggauss(5)
    for j in range(n):
        for i in range(n):
            x0=i*h; y0=j*h; q=base(i,j)
            for a,wa in zip(gx,gw):
                x=x0+h*(a+1)/2
                for c,wc in zip(gx,gw):
                    y=y0+h*(c+1)/2
                    u=np.sin(2*np.pi*x)*np.sin(2*np.pi*y)
                    f=8*np.pi**2*u
                    phi=np.array([1.0,h*a/2,h*c/2])
                    b[q:q+3] += wa*wc*h*h/4*f*phi
    # Mean-zero saddle constraint; mean of the exact periodic solution is zero.
    m=np.zeros(nd)
    for j in range(n):
        for i in range(n): m[base(i,j)] = h*h
    saddle=np.zeros((nd+1,nd+1)); saddle[:nd,:nd]=A
    saddle[:nd,nd]=m; saddle[nd,:nd]=m
    rhs=np.r_[b,0.0]
    sol=np.linalg.solve(saddle,rhs)[:nd]
    # L2 error by 5x5 Gauss quadrature.
    err2=0.0
    for j in range(n):
        for i in range(n):
            x0=i*h; y0=j*h; q=base(i,j)
            for a,wa in zip(gx,gw):
                x=x0+h*(a+1)/2
                for c,wc in zip(gx,gw):
                    y=y0+h*(c+1)/2
                    uh=sol[q]+sol[q+1]*h*a/2+sol[q+2]*h*c/2
                    ue=np.sin(2*np.pi*x)*np.sin(2*np.pi*y)
                    err2 += wa*wc*h*h/4*(uh-ue)**2
    return float(np.sqrt(err2))

ns=[4,6,8,10,12,16,20]
errs=[run(n) for n in ns]
rates=[float(np.log(errs[i-1]/errs[i])/np.log(ns[i]/ns[i-1])) for i in range(1,len(ns))]
print(json.dumps({"spec_id":"cm-sipg-p1-v1","exact_solution":"sin(2pi x) sin(2pi y)","mesh_n":ns,"L2_error":errs,"observed_rates":rates,"penalty":PENALTY,"scope":"numerical evidence only; small uniform periodic Cartesian meshes"},indent=2))
