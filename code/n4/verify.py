"""Rigorous ball-arithmetic check (python-flint / Arb) that
   Phi(d) = beta(d1,d2) + beta(d3,d4) + |w(d)|  >=  P0   for all d in [0,1]^4 minus N,
where w(d) = (1-d1-d3, 1-d2-d4) and beta is the certified lower bound for the perimeter
of a corner region of area 1/4 whose apex is at distance p, q from the two sides:
   beta(p,q) >= max( sqrt(pi)/2,  p+q,  B_r(p,q) )  for every admissible r,
   B_r(p,q) = |1-4pq|/(4r) + (m_r(p)+m_r(q))/2,  m_r(x) = r asin(x/r) + x sqrt(1-x^2/r^2),
   admissible: r >= max(p, q, sqrt(2|S|/pi)),  S = (1-4pq)/2.
N = [u-delta,u+delta]^4 is handled separately by the convexity check (local.py).
All box endpoints are dyadic, every quantity that enters a certified inequality is computed
in Arb; floats are used only to *choose* r (any admissible r is valid)."""
import sys, time, math
from flint import arb, ctx
from scipy.optimize import minimize_scalar
ctx.prec = 80
PI = arb.pi()
th0 = PI/12
u = 1/(2*(1+(th0-th0.sin()*th0.cos())/th0.sin()**2).sqrt())
R = u/th0.sin()
a = arb(1)/2-u
P0 = R*PI/3 + 2*arb(2).sqrt()*a
SQPI2 = PI.sqrt()/2
uf = float(u.mid())

def m(r,x):
    y = x/r
    return r*y.asin() + x*(1-y*y).sqrt()
def B(r,p,q):
    return abs(1-4*p*q)/(4*r) + (m(r,p)+m(r,q))/2
def Bf(r,p,q):
    y1=min(p/r,1.0); y2=min(q/r,1.0)
    return abs(1-4*p*q)/(4*r)+(r*math.asin(y1)+p*math.sqrt(1-y1*y1)+r*math.asin(y2)+q*math.sqrt(1-y2*y2))/2
def iv(lo,hi): return arb(lo) if lo==hi else arb(lo).union(arb(hi))   # exact float endpoints, so adjacent boxes overlap
def ub(x): return float(x.upper())*(1+1e-12)+1e-300     # float >= x (for choosing r only)
def r_admissible_float(P,Q):
    PQ = iv(*P)*iv(*Q)
    Smax = abs(1-4*PQ).upper()/2
    lo = max(ub(arb(P[1])), ub(arb(Q[1])), ub((2*Smax/PI).sqrt()))
    return lo
def choose_r(P,Q):
    lo = r_admissible_float(P,Q)*(1+1e-9)
    pc=(P[0]+P[1])/2; qc=(Q[0]+Q[1])/2
    res=minimize_scalar(lambda r:-Bf(r,pc,qc),bounds=(lo,max(4*lo,60.0)),method='bounded',options={'xatol':1e-11})
    r = arb(max(res.x,lo))
    # certify admissibility over the whole half-box
    PQ = iv(*P)*iv(*Q); Smax=abs(1-4*PQ).upper()/2
    assert r >= arb(P[1]) and r >= arb(Q[1]) and r*r >= (2*Smax/PI).upper()
    return r
def lower(x): return x.lower()
def amax(xs):  # certified lower bound = max of lower endpoints
    best=lower(xs[0])
    for x in xs[1:]:
        if lower(x) > best: best=lower(x)
    return best

def half_direct(P,Q):
    p0,q0=arb(P[0]),arb(Q[0])
    PQ = iv(*P)*iv(*Q); S = 1-4*PQ
    Sabs_min = arb(0) if S.contains(0) else lower(abs(S))
    r = choose_r(P,Q)
    val = Sabs_min/(4*r) + (m(r,p0)+m(r,q0))/2       # m_r increasing in x
    return amax([SQPI2, p0+q0, val])

def mindist(b):
    (a1,b1),(a2,b2),(a3,b3),(a4,b4)=b
    def mabs(lo,hi):
        if lo<=0<=hi: return arb(0)
        return min(abs(arb(lo)),abs(arb(hi)),key=lambda z: float(z.mid()))
    return lower((mabs(1-b1-b3,1-a1-a3)**2+mabs(1-b2-b4,1-a2-a4)**2).sqrt())

def taylor(b):
    cen=[(lo+hi)/2 for lo,hi in b]; wid=[(hi-lo) for lo,hi in b]
    H=arb(0); grads=[]
    for (P,Q) in ((b[0],b[1]),(b[2],b[3])):
        PQ=iv(*P)*iv(*Q); S=1-4*PQ
        if S.contains(0): return None
        sg = 1 if S>0 else -1
        r=choose_r(P,Q)
        pc=arb((P[0]+P[1])/2); qc=arb((Q[0]+Q[1])/2)
        H+=B(r,pc,qc)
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

def run(delta, maxboxes=20_000_000, log=None):
    dl=arb(delta)
    Nlo=lower(u-dl); Nhi=(u+dl).upper()
    def inN(b): return all(arb(lo)>=Nlo and arb(hi)<=Nhi for lo,hi in b)
    stack=[[(0.0,1.0)]*4]
    done=0; minmargin=10.0; t0=time.time(); local=0; mind=1.0
    while stack:
        b=stack.pop(); done+=1
        if done>maxboxes: print('too many boxes',flush=True); return False
        if inN(b): local+=1; continue
        lb = half_direct(b[0],b[1]) + half_direct(b[2],b[3]) + mindist(b)
        if lb > P0:
            minmargin=min(minmargin,float(lower(lb-P0))); continue
        tb=taylor(b)
        if tb is not None and tb > P0:
            minmargin=min(minmargin,float(lower(tb-P0))); continue
        i=max(range(4),key=lambda k:b[k][1]-b[k][0])
        lo,hi=b[i]; mid=(lo+hi)/2
        if hi-lo<2**-30: print('stuck at',b,flush=True); return False
        mind=min(mind,hi-lo)
        b1=list(b); b2=list(b); b1[i]=(lo,mid); b2[i]=(mid,hi)
        stack.append(b1); stack.append(b2)
        if done%20000==0: print(done,len(stack),round(time.time()-t0),'minwidth',mind,flush=True)
    print('boxes',done,'boxes inside N',local,'smallest certified margin',minmargin,'smallest width',mind,'time',round(time.time()-t0),flush=True)
    return True

if __name__=='__main__':
    print('u',u,'\nR',R,'\nP0',P0,flush=True)
    print('RESULT',run(float(sys.argv[1])),flush=True)
