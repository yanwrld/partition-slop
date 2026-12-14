"""Numerical check of the proposed hand-style chain on the region K (s in [0.04,0.21], |b|<=0.11 -- a superset of the
area-window preimage), without the window restriction on areas.
 (1) first variation along the ray tau*b at fixed s: L(x)-L(s,0) = int sum p_i da_i; |.|<= (sigma/2) TV(a)
 (2) TV(a) = sum|a_i(x)-a_i(s,0)| iff each a_i monotone along the ray  [checked]
 (3) the reduced inequality  Q(x) = L(s,0) - sigma*(m1+m2) + mu*Delta(x) - L*  >= 0, m_i = max(|eps|,|d_i|), eps=e-e0(s).
"""
import numpy as np
from hfloat import *
from jac import press
rb=0.11
sig_bound=0.63
def parts(s,u,v):
    a,L=H(s,u,v); e=0.5*(a[0]+a[2])-Q; return a,L,e,0.5*(a[0]-a[2]),0.5*(a[1]-a[3])
ns=45; nb=23
worst=9; worstx=None; nonmono=0; maxsig=0; cnt=0
for s in np.linspace(0.04,0.21,ns):
    a0,L0,e0,_,_=parts(s,0,0)
    for u in np.linspace(0,rb,nb):
        for v in np.linspace(0,rb,nb):
            if u*u+v*v>rb*rb or (u==0 and v==0): continue
            a,L,e,d1,d2=parts(s,u,v)
            Delta=max(abs(e),abs(d1))+max(abs(e),abs(d2))
            eps=e-e0; m1=max(abs(eps),abs(d1)); m2=max(abs(eps),abs(d2))
            Qv=L0-sig_bound*(m1+m2)+MU*Delta-LSTAR
            cnt+=1
            if Qv<worst: worst=Qv; worstx=(s,u,v,Qv)
            # monotone along ray
            taus=np.linspace(0,1,15)
            A=np.array([H(s,t*u,t*v)[0] for t in taus])
            dA=np.diff(A,axis=0)
            if not (np.all(dA>=-1e-9,axis=0)|np.all(dA<=1e-9,axis=0)).all(): nonmono+=1
print('points',cnt,'min Q',worst,worstx,'ray-nonmonotone points',nonmono)
# sigma along K
mx=0
for s in np.linspace(0.04,0.21,12):
    for u in np.linspace(0,rb,6):
        for v in np.linspace(0,rb,6):
            if u*u+v*v>rb*rb: continue
            p,d,J=press((s,u,v)); mx=max(mx,p.max()-p.min())
print('max pressure spread on K',mx)
