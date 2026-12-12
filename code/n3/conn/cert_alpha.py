"""Theorem 1-alpha, main case (Y with walls to left, bottom, right sides), unequal areas.
Claim: for x in [0,1], y in [0,1], all b, and d1, d2 with |d1|,|d2|,|d1+d2| <= D,
   Psi = phi(x,|1/3+d1-xy-b|/2) + phi(1-x,|1/3+d2-(1-x)y+b|/2) + phi(y,|b|/2) + K(|d1|+|d2|+|d1+d2|) >= L*.
|b| > 1.1 by hand; symmetry (x,b,d1,d2)->(1-x,-b,d2,d1) gives x <= 1/2.
Each 5-d box passes by one of three certified lower bounds:
  LB1 direct (dido.phi_lower per term) + min of the penalty;
  LB2 mean-value form of the phi-part in all 5 variables + min of the penalty;
  LB3 anchor: Phi_0 >= L* everywhere (Lemma G, proven by cert_far/cert_local), and
      Phi_d >= Phi_0 - k1|d1| - k2|d2| with k_i = sup |dPhi/dalpha_i| = sup sin(theta)/chord over the box,
      the alpha path from 1/3 to 1/3+d_i included.  Passes when the piecewise-linear remainder is >= 0."""
import sys, time, math
import os; sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from dido import *
from flint import arb
THIRD = arb(1)/3
LSTAR = arb(2)/3 + PI/6 + arb(3).sqrt()/4
def ball(a,b): return arb.union(arb(a), arb(b))   # contains the exact float interval [a,b]
def one_minus(x0,x1): return lo(1-arb(x1)), hi(1-arb(x0))
def halfwidth(a,m,b): return hi(arb.union(arb(m)-arb(a), arb(b)-arb(m)))
def sum_absmin(p0,p1,q0,q1):
    """certified float lower bound of |p+q| for p in [p0,p1], q in [q0,q1]"""
    l = lo(arb(p0)+arb(q0)); u = hi(arb(p1)+arb(q1))
    if l > 0: return l
    if u < 0: return -u
    return 0.0
def absrange(A):
    l, u = lo(A), hi(A)
    if l >= 0: return l, u
    if u <= 0: return -u, -l
    return 0.0, max(-l, u)
def absmin(a,b): return 0.0 if a <= 0 <= b else min(abs(a),abs(b))
def absmax(a,b): return max(abs(a),abs(b))

def caps(box, with_zero=False):
    x0,x1,y0,y1,b0,b1,p0,p1,q0,q1 = box
    if with_zero: p0,p1,q0,q1 = min(p0,0.0),max(p1,0.0),min(q0,0.0),max(q1,0.0)
    X,Y,B = ball(x0,x1),ball(y0,y1),ball(b0,b1)
    Al = (THIRD + ball(p0,p1) - X*Y - B)/2
    Ar = (THIRD + ball(q0,q1) - (1-X)*Y + B)/2
    r0,r1 = one_minus(x0,x1)
    return [(x0,x1,Al),(r0,r1,Ar),(y0,y1,B/2)]

def pen_min(box):
    p0,p1,q0,q1 = box[6:]
    return arb(absmin(p0,p1))+arb(absmin(q0,q1))+arb(sum_absmin(p0,p1,q0,q1))

def phi_part_lb(box):
    s = arb(0)
    for c0,c1,A in caps(box):
        a0,a1 = absrange(A); s += phi_lower(c0,c1,a0,a1)
    return s

def dA_encl(c0,c1,A):
    """enclosure of d/dA phi(c,|A|) (signed) over the box, chord c in [c0,c1], c0>0."""
    a0,a1 = absrange(A)
    tl,tu = theta_range(c0,c1,a0,a1)
    m = 2*sin_max(tl,tu)/arb(c0)
    smin = arb.union(arb(tl).sin(), arb(tu).sin()).lower()
    l,u = lo(A),hi(A)
    if l >= 0: return arb.union(2*smin/arb(c1), m), tl, tu
    if u <= 0: return -arb.union(2*smin/arb(c1), m), tl, tu
    return arb.union(-m, m), tl, tu

def mv_lb(box):
    x0,x1,y0,y1,b0,b1,p0,p1,q0,q1 = box
    T = caps(box); pc=[]; pA=[]
    for c0,c1,A in T:
        if c0 <= 0: return None
        g,tl,tu = dA_encl(c0,c1,A)
        cl_,cu_ = cos_range(tl,tu); pc.append(arb.union(cl_,cu_)); pA.append(g)
    X,Y = ball(x0,x1),ball(y0,y1)
    grads = [pc[0]-pc[1]-Y/2*pA[0]+Y/2*pA[1],
             -X/2*pA[0]-(1-X)/2*pA[1]+pc[2],
             -pA[0]/2+pA[1]/2+pA[2]/2,
             pA[0]/2, pA[1]/2]
    mid = [(x0+x1)/2,(y0+y1)/2,(b0+b1)/2,(p0+p1)/2,(q0+q1)/2]
    f = phi_part_lb((mid[0],mid[0],mid[1],mid[1],mid[2],mid[2],mid[3],mid[3],mid[4],mid[4]))
    hw = [halfwidth(x0,mid[0],x1),halfwidth(y0,mid[1],y1),halfwidth(b0,mid[2],b1),
          halfwidth(p0,mid[3],p1),halfwidth(q0,mid[4],q1)]
    for gi,h in zip(grads,hw):
        f -= arb(max(abs(lo(gi)),abs(hi(gi))))*h
    return f

def anchor_ok(box, K):
    """Phi_d - Phi_0 >= -k1|d1| - k2|d2|; pass iff sum_i (K-k_i)|d_i| + K|d1+d2| >= 0 on the box (certified)."""
    x0,x1,y0,y1,b0,b1,p0,p1,q0,q1 = box
    if x0 <= 0 or x1 >= 1: return False
    T = caps(box, with_zero=True)
    rem = arb(K)*arb(sum_absmin(p0,p1,q0,q1))
    for (c0,c1,A),(a,b) in zip(T[:2],[(p0,p1),(q0,q1)]):
        g,_,_ = dA_encl(c0,c1,A)
        k = arb(max(abs(lo(g)),abs(hi(g))))/2          # upper bound of |dPhi/dalpha_i|
        if k <= arb(K): rem += (arb(K)-k)*arb(absmin(a,b))   # (K-k)|d| >= (K-k) min|d| >= 0
        else: rem += (arb(K)-k)*arb(absmax(a,b))
    return bool(rem >= 0)

def run(K=1.4, D=0.092, B=1.1, maxdepth=60, log=None, maxboxes=10**8):
    Ka = arb(K)
    D = math.nextafter(D, math.inf)  # float above the nominal bound, so the domain is covered exactly
    stack = [(0.0,0.5,0.0,1.0,-B,B,-D,D,-D,D,0)]
    st = dict(direct=0, mv=0, anchor=0, skipped=0); fail=[]; minm=None; t0=time.time(); n=0
    while stack:
        *box, dep = stack.pop(); box=tuple(box); n+=1
        p0,p1,q0,q1 = box[6:]
        if sum_absmin(p0,p1,q0,q1) > D: st['skipped']+=1; continue   # certified: |d1+d2| > D on the whole box
        pm = Ka*pen_min(box)
        lb = phi_part_lb(box) + pm
        if lb > LSTAR:
            st['direct']+=1; m=lo(lb-LSTAR); minm = m if minm is None else min(minm,m); continue
        m = mv_lb(box)
        if m is not None and m + pm > LSTAR:
            st['mv']+=1; mm=lo(m+pm-LSTAR); minm = mm if minm is None else min(minm,mm); continue
        if anchor_ok(box, K): st['anchor']+=1; continue
        if dep >= maxdepth or n > maxboxes: fail.append(box); continue
        x0,x1,y0,y1,b0,b1 = box[:6]
        w = [x1-x0, y1-y0, (b1-b0)/2, 2*(p1-p0), 2*(q1-q0)]
        i = w.index(max(w)); a,bb = box[2*i], box[2*i+1]; mdl=(a+bb)/2
        L=list(box); R=list(box); L[2*i+1]=mdl; R[2*i]=mdl
        stack.append(tuple(L)+(dep+1,)); stack.append(tuple(R)+(dep+1,))
    res = dict(K=K, D=D, boxes=n, **st, fail=len(fail), minmargin=minm, secs=round(time.time()-t0,1))
    print(res, flush=True)
    if log: open(log,'w').write(str(res)+'\n'+'\n'.join(map(str,fail[:50])))
    return res, fail

if __name__ == '__main__':
    a = sys.argv
    run(float(a[1]), float(a[2]), log=a[3] if len(a)>3 else None, maxboxes=int(a[4]) if len(a)>4 else 10**8)
