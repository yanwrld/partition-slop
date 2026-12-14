"""Unequal-area version of Lemma 6.2 (Theorem 8.1, main case) (rigorous, python-flint/Arb).
Claim: for all d in [0,1]^4,
   bt(d1,d2) + bt(d3,d4) + |w(d)| >= P0,
where bt(p,q) = min over |delta|<=A of [ beta_{1/4+delta}(p,q) + LAM*|delta| ]  and
   beta_alpha(p,q) >= max( min(sqrt(pi*alpha),1), p+q, B^alpha_r(p,q) ),
   B^alpha_r = |S|/(2r) + (m_r(p)+m_r(q))/2,  S = 2(alpha - pq),  r >= max(p,q), pi r^2/2 >= |S|.
Inside N=[u-dN,u+dN]^4 this follows from the local convexity check (local4.py) because
kappa = 1/r <= LAM there (checked in check_N below).  Floats only choose r."""
import sys, time, math
from flint import arb, ctx
from scipy.optimize import minimize_scalar
import verify as V
ctx.prec=80
PI=V.PI; P0=V.P0; u=V.u; m=V.m; iv=V.iv; lower=V.lower; ub=V.ub; amax=V.amax
A=arb('0.1384'); Af=0.1384
LAM=arb('0.79'); LAMf=0.79
NPC=8
def Bf(r,p,q,al):
    y1=min(p/r,1.0); y2=min(q/r,1.0)
    return abs(2*al-2*p*q)/(2*r)+(r*math.asin(y1)+p*math.sqrt(1-y1*y1)+r*math.asin(y2)+q*math.sqrt(1-y2*y2))/2
def choose_r(P,Q,Smax,al,rmin_extra=0.0,penal=False):
    lo=max(ub(arb(P[1])),ub(arb(Q[1])),ub((2*arb(Smax)/PI).sqrt()),rmin_extra)*(1+1e-9)
    pc=(P[0]+P[1])/2; qc=(Q[0]+Q[1])/2
    pf=(lambda r: max(0.0,1/r-LAMf)*Af) if penal else (lambda r:0.0)
    res=minimize_scalar(lambda r:-Bf(r,pc,qc,al)+pf(r),bounds=(lo,max(4*lo,60.0)),method='bounded',options={'xatol':1e-11})
    r=arb(max(res.x,lo))
    assert r>=arb(P[1]) and r>=arb(Q[1]) and (PI*r*r/2) >= arb(Smax)
    return r
def half_direct(P,Q):
    p0,q0=arb(P[0]),arb(Q[0]); PQ=iv(*P)*iv(*Q)
    best=None
    for j in range(NPC):
        dl=-Af+2*Af*j/NPC; dh=-Af+2*Af*(j+1)/NPC
        dI=iv(dl,dh); S=2*(arb('0.25')+dI-PQ)
        Smin=arb(0) if S.contains(0) else lower(abs(S)); Smax=abs(S).upper()
        md=arb(0) if dl<=0<=dh else arb(min(abs(dl),abs(dh)))
        r=choose_r(P,Q,Smax,0.25+(dl+dh)/2)
        g=(PI*(arb('0.25')+arb(dl))).sqrt()
        if g>1: g=arb(1)
        val=amax([g+LAM*md, p0+q0+LAM*md, Smin/(2*r)+(m(r,p0)+m(r,q0))/2+LAM*md])
        best=val if best is None or val<best else best
    # uniform branch: for r admissible for every alpha and 1/r<=LAM (else penalty),
    # B^alpha_r + LAM|delta| >= B^{1/4}_r - (1/r-LAM)^+ A
    S0=2*(arb('0.25')-PQ)
    S0min=arb(0) if S0.contains(0) else lower(abs(S0))
    r=choose_r(P,Q,(abs(S0)+2*A).upper(),0.25,penal=True)
    pen=1/r-LAM
    penv = pen*A if pen>0 else (arb(0) if pen<=0 else abs(pen).upper()*A)
    uni = S0min/(2*r)+(m(r,p0)+m(r,q0))/2 - penv
    return amax([best,uni])
def taylor(b):
    cen=[(lo+hi)/2 for lo,hi in b]; wid=[(hi-lo) for lo,hi in b]
    H=arb(0); grads=[]
    for (P,Q) in ((b[0],b[1]),(b[2],b[3])):
        PQ=iv(*P)*iv(*Q); S0=2*(arb('0.25')-PQ)
        if S0.contains(0): return None
        sg=1 if S0>0 else -1
        Smax=(abs(S0)+2*A).upper()
        pc=arb((P[0]+P[1])/2); qc=arb((Q[0]+Q[1])/2)
        r=choose_r(P,Q,Smax,0.25,penal=True)
        Sc=2*(arb('0.25')-pc*qc)
        H+=abs(Sc)/(2*r)+(m(r,pc)+m(r,qc))/2
        pen=1/r-LAM
        if pen>0: H-=pen*A          # beta_alpha + LAM|delta| >= B_r(alpha0) - (1/r-LAM)^+ A
        elif not pen<=0: H-=abs(pen).upper()*A
        pI=iv(*P); qI=iv(*Q)
        grads.append(-sg*qI/r+(1-(pI/r)**2).sqrt())
        grads.append(-sg*pI/r+(1-(qI/r)**2).sqrt())
    (a1,b1),(a2,b2),(a3,b3),(a4,b4)=b
    wx=1-iv(a1,b1)-iv(a3,b3); wy=1-iv(a2,b2)-iv(a4,b4)
    nw=(wx*wx+wy*wy).sqrt()
    if not nw>0: return None
    gx=-wx/nw; gy=-wy/nw
    wxc=1-arb(cen[0])-arb(cen[2]); wyc=1-arb(cen[1])-arb(cen[3])
    H+=(wxc*wxc+wyc*wyc).sqrt()
    for gi,wi in zip([grads[0]+gx,grads[1]+gy,grads[2]+gx,grads[3]+gy],wid):
        H-=abs(gi).upper()*arb(wi)/2
    return H
def run(delta, maxboxes=30_000_000):
    dl=arb(delta); Nlo=lower(u-dl); Nhi=(u+dl).upper()
    def inN(b): return all(arb(lo)>=Nlo and arb(hi)<=Nhi for lo,hi in b)
    stack=[[(0.0,1.0)]*4]; done=0; minmargin=10.0; t0=time.time(); local=0; mind=1.0
    while stack:
        b=stack.pop(); done+=1
        if done>maxboxes: print('too many boxes',flush=True); return False
        if inN(b): local+=1; continue
        lb=half_direct(b[0],b[1])+half_direct(b[2],b[3])+V.mindist(b)
        if lb>P0: minmargin=min(minmargin,float(lower(lb-P0))); continue
        tb=taylor(b)
        if tb is not None and tb>P0: minmargin=min(minmargin,float(lower(tb-P0))); continue
        i=max(range(4),key=lambda k:b[k][1]-b[k][0]); lo,hi=b[i]; mid=(lo+hi)/2
        if hi-lo<2**-30: print('stuck at',b,flush=True); return False
        mind=min(mind,hi-lo); b1=list(b); b2=list(b); b1[i]=(lo,mid); b2[i]=(mid,hi)
        stack.append(b1); stack.append(b2)
        if done%20000==0: print(done,len(stack),round(time.time()-t0),'minwidth',mind,flush=True)
    print('boxes',done,'boxes inside N',local,'smallest certified margin',minmargin,'smallest width',mind,'time',round(time.time()-t0),flush=True)
    return True
def check_N(delta):
    """On [u-delta,u+delta]^2 with kappa = 1/R + SIG(p+q-2u): kappa<=LAM, admissibility for all alpha."""
    from local3 import SIG
    P=u+arb(0,delta); Q=P     # the ball [u-delta,u+delta]
    k=1/V.R+arb(SIG)*(P+Q-2*u); S=2*(arb('0.25')-P*Q)
    ok = (k<=LAM) and (k>0) and (k*P<1) and (k*k*(abs(S)+2*A)<PI/2)
    return ok, k
if __name__=='__main__':
    ok,k=check_N(float(sys.argv[1])); print('check_N',ok,'kappa in',k.lower(),k.upper(),flush=True)
    print('RESULT',run(float(sys.argv[1])),flush=True)
