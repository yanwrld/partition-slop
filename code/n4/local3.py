"""Rigorous local convexity check (Arb), closed-form second derivatives.
beta(p,q) = B(p,q,kappa(p,q)),  kappa = 1/R + sig*(p+q-2u)  (r = 1/kappa),
B(p,q,k) = k(1-4pq)/4 + (m(p)+m(q))/2,  m(x) = asin(kx)/k + x sqrt(1-k^2x^2).
With th_x = asin(k x), D(t) = t - sin t cos t:
 B_pp = -k tan th_p,  B_pq = -k,  B_pk = -q - p tan th_p,
 B_kk = (D(th_p)+D(th_q))/k^3 - (p sin^2 th_p/cos th_p + q sin^2 th_q/cos th_q)/k^2.
beta_pp = B_pp + 2 sig B_pk + sig^2 B_kk,  beta_pq = B_pq + sig (B_pk+B_qk) + sig^2 B_kk."""
import sys
from flint import arb, ctx
ctx.prec=80
import verify as V
SIG=-8.408520572008673   # any value is allowed; this one matches dkappa*/dp at the candidate
def hess(P,Q,k,s):
    tp=(k*P).asin(); tq=(k*Q).asin()
    Tp=tp.tan(); Tq=tq.tan()
    D=lambda t: t-t.sin()*t.cos()
    Bpp=-k*Tp; Bqq=-k*Tq; Bpq=-k
    Bpk=-Q-P*Tp; Bqk=-P-Q*Tq
    Bkk=(D(tp)+D(tq))/k**3-(P*tp.sin()**2/tp.cos()+Q*tq.sin()**2/tq.cos())/k**2
    a=Bpp+2*s*Bpk+s*s*Bkk
    b=Bpq+s*(Bpk+Bqk)+s*s*Bkk
    c=Bqq+2*s*Bqk+s*s*Bkk
    return a,b,c
def check(delta,kk):
    s=arb(SIG); worst=1e9
    for i in range(kk):
        for j in range(kk):
            lo=-delta+2*delta*i/kk; hi=-delta+2*delta*(i+1)/kk
            lo2=-delta+2*delta*j/kk; hi2=-delta+2*delta*(j+1)/kk
            P=V.u+V.iv(lo,hi); Q=V.u+V.iv(lo2,hi2)
            k=1/V.R+s*(P+Q-2*V.u)
            S=1-4*P*Q
            assert k>0 and S>0 and k*P<1 and k*Q<1 and k*k*S<V.PI/2   # r=1/k admissible
            a,b,c=hess(P,Q,k,s)
            det=a*c-b*b
            if not (a>0 and det>0): return False,(i,j,a,b,c,det)
            worst=min(worst,float(det.lower()))
    return True,worst
if __name__=='__main__':
    # cross-check closed forms against sympy at a point
    import local2 as L2
    x,y=V.uf+0.013,V.uf-0.007
    num=[g(x,y,float(V.R.mid()),V.uf,SIG) for g in L2.fn]
    k=1/V.R+arb(SIG)*(arb(x)+arb(y)-2*V.u)
    print('sympy',num,'\nclosed',[float(z.mid()) for z in hess(arb(x),arb(y),k,arb(SIG))])
    d=float(sys.argv[1]); kk=int(sys.argv[2])
    print('rigorous',d,kk,check(d,kk))
