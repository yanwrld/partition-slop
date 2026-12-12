"""Local convexity check with curvature linear in (p,q):
   kappa(p,q) = 1/R + sig*(p+q-2u),  r = 1/kappa,  beta_loc(p,q) = B_{r(p,q)}(p,q)."""
import sys, sympy as sp, numpy as np
from flint import arb, ctx
ctx.prec=80
import verify as V
p,q,k,Rs,us,sig=sp.symbols('p q k R u sig')
def m(k,x): return sp.asin(k*x)/k+x*sp.sqrt(1-k**2*x**2)
B=k*(1-4*p*q)/4+(m(k,p)+m(k,q))/2
uf=float(V.u.mid()); Rf=float(V.R.mid())
Bk=sp.diff(B,k)
sig_val=float((-sp.diff(Bk,p)/sp.diff(Bk,k)).subs({p:uf,q:uf,k:1/Rf}))
print('sigma =',sig_val)
beta=B.subs(k,1/Rs+sig*(p+q-2*us))
H=[sp.diff(beta,p,2),sp.diff(beta,p,q),sp.diff(beta,q,2)]
mods=[{'asin':lambda z: z.asin(),'sqrt':lambda z: z.sqrt()}]
f=[sp.lambdify((p,q,Rs,us,sig),e,modules=mods) for e in H]
fn=[sp.lambdify((p,q,Rs,us,sig),e,'math') for e in H]
def numcheck(d):
    mn=1e9
    for x in np.linspace(-d,d,11):
        for y in np.linspace(-d,d,11):
            a,b,c=[g(uf+x,uf+y,Rf,uf,sig_val) for g in fn]
            mn=min(mn,min(np.linalg.eigvalsh([[a,b],[b,c]])))
    return mn
def check(delta,kk):
    sA=arb(sig_val); worst=1e9
    for i in range(kk):
        for j in range(kk):
            lo=-delta+2*delta*i/kk; hi=-delta+2*delta*(i+1)/kk
            lo2=-delta+2*delta*j/kk; hi2=-delta+2*delta*(j+1)/kk
            P=V.u+arb((lo+hi)/2,(hi-lo)/2); Q=V.u+arb((lo2+hi2)/2,(hi2-lo2)/2)
            kap=1/V.R+sA*(P+Q-2*V.u)
            S=1-4*P*Q
            # admissibility: r=1/kap >= p,q and r^2 >= 2|S|/pi  <=>  kap*p<=1, kap*q<=1, kap^2*2|S|/pi<=1 ; also kap>0, S>0
            assert kap>0 and S>0 and kap*P<1 and kap*Q<1 and kap*kap*S<V.PI/2
            a,b,c=[g(P,Q,V.R,V.u,sA) for g in f]
            det=a*c-b*b
            if not (a>0 and det>0): return False,(i,j,a,b,c)
            worst=min(worst,float(det.lower()))
    return True,worst
if __name__=='__main__':
    for d in [0.03,0.02,0.01]: print('num min eig',d,numcheck(d))
    d=float(sys.argv[1]); kk=int(sys.argv[2])
    print('rigorous',d,kk,check(d,kk))
