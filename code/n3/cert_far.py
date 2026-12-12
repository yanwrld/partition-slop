"""Part 1 of the main-case certificate: Phi(x,y,b) > L* on D = [0,1/2]x[0,1]x[-1.1,1.1] minus N.
Phi(x,y,b) = phi(x,|cl|/2) + phi(1-x,|cr|/2) + phi(y,|b|/2),  cl = 1/3 - x y - b,  cr = 1/3 - (1-x) y + b.
Symmetry (x,b) -> (1-x,-b) covers x in [1/2,1]; |b|>1.1 is handled by hand (phi(y,|b|/2) >= sqrt(2 pi |b|) - y).
N = [1/2-d,1/2] x [y*-d,y*+d] x [-d,d] (half of the local box) is left to cert_local.py."""
import sys, math, time
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dido import *
from flint import arb
THIRD = arb(1)/3
LSTAR = arb(2)/3 + PI/6 + arb(3).sqrt()/4
YS = arb(2)/3 - PI/6 + arb(3).sqrt()/4   # y* (junction height)
def absrange(A):  # A arb ball -> (a0,a1) floats enclosing |A|
    l, u = lo(A), hi(A)
    if l >= 0: return l, u
    if u <= 0: return -u, -l
    return 0.0, max(-l, u)

def ball(a,b):  # ball built from the exact float end points, so it contains [a,b]
    return arb.union(arb(a), arb(b))
def one_minus(x0,x1):  # outward-rounded float end points of 1-x for x in [x0,x1]
    return lo(1-arb(x1)), hi(1-arb(x0))
def halfwidth(a,m,b):  # outward-rounded max(m-a, b-m)
    return hi(arb.union(arb(m)-arb(a), arb(b)-arb(m)))

def terms(x0,x1,y0,y1,b0,b1):
    X = ball(x0,x1); Y = ball(y0,y1); B = ball(b0,b1)
    Al = (THIRD - X*Y - B)/2
    Ar = (THIRD - (1-X)*Y + B)/2
    Ab = B/2
    r0,r1 = one_minus(x0,x1)
    return [(x0,x1,Al),(r0,r1,Ar),(y0,y1,Ab)]

def direct_lb(box):
    s = arb(0)
    for c0,c1,A in terms(*box):
        a0,a1 = absrange(A)
        s += phi_lower(c0,c1,a0,a1)
    return s

def grad_enclosure(box):
    """interval enclosure of grad Phi on the box (as arb balls), or None if some chord can be 0."""
    x0,x1,y0,y1,b0,b1 = box
    T = terms(*box); pc=[]; pA=[]
    for c0,c1,A in T:
        if c0 <= 0: return None
        a0,a1 = absrange(A)
        tl,tu = theta_range(c0,c1,a0,a1)
        cl_,cu_ = cos_range(tl,tu)
        pc.append(arb.union(cl_,cu_))
        m = 2*sin_max(tl,tu)/arb(c0)
        l,u = lo(A),hi(A)
        smin = arb(tl).sin() if arb(tl).sin() < arb(tu).sin() else arb(tu).sin()
        smin = arb.union(arb(tl).sin(), arb(tu).sin()).lower()
        if l >= 0: mn = 2*smin/arb(c1); pA.append(arb.union(mn, m))
        elif u <= 0: mn = 2*smin/arb(c1); pA.append(-arb.union(mn, m))
        else: pA.append(arb.union(-m, m))
    Y = ball(y0,y1); X = ball(x0,x1)
    gx = pc[0] - pc[1] - Y/2*pA[0] + Y/2*pA[1]
    gy = -X/2*pA[0] - (1-X)/2*pA[1] + pc[2]
    gb = -pA[0]/2 + pA[1]/2 + pA[2]/2
    return gx, gy, gb

def mv_lb(box):
    x0,x1,y0,y1,b0,b1 = box
    g = grad_enclosure(box)
    if g is None: return None
    xm,ym,bm = (x0+x1)/2,(y0+y1)/2,(b0+b1)/2
    f = direct_lb((xm,xm,ym,ym,bm,bm))
    hw = [halfwidth(x0,xm,x1),halfwidth(y0,ym,y1),halfwidth(b0,bm,b1)]
    for gi,h in zip(g,hw):
        f -= arb(max(abs(lo(gi)),abs(hi(gi))))*h
    return f

def run(d=0.05, B=1.1, maxdepth=40, log=None):
    ys = float(YS.mid())
    N = (0.5-d, 0.5, ys-d, ys+d, -d, d)
    # cert_local.py covers [1/2-d-1e-12, 1/2+d+1e-12] x [ys-d-1e-12, ys+d+1e-12] x [-d-1e-12, d+1e-12];
    # check that this contains N (exactly, in ball arithmetic) and the true point (1/2, y*, 0).
    assert arb(0.5-d-1e-12) < arb(N[0]) and arb(N[1]) < arb(0.5+d+1e-12)
    assert arb(ys-d-1e-12) < arb(N[2]) and arb(N[3]) < arb(ys+d+1e-12)
    assert arb(-d-1e-12) < arb(N[4]) and arb(N[5]) < arb(d+1e-12)
    assert arb(ys-d-1e-12) < YS and YS < arb(ys+d+1e-12)
    def inN(b):
        return b[0]>=N[0] and b[1]<=N[1] and b[2]>=N[2] and b[3]<=N[3] and b[4]>=N[4] and b[5]<=N[5]
    stack = [(0.0,0.5,0.0,1.0,-B,B,0)]
    npass=0; nN=0; minmargin=None; t0=time.time(); fail=[]
    while stack:
        x0,x1,y0,y1,b0,b1,dep = stack.pop()
        box=(x0,x1,y0,y1,b0,b1)
        if inN(box): nN+=1; continue
        lb = direct_lb(box)
        if not lb > LSTAR:
            m = mv_lb(box)
            if m is not None and m > lb: lb = m
        if lb > LSTAR:
            npass+=1
            mg = lo(lb-LSTAR)
            minmargin = mg if minmargin is None else min(minmargin,mg)
            continue
        if dep >= maxdepth: fail.append(box); continue
        # split widest side (b weighted)
        w = [x1-x0, y1-y0, (b1-b0)/2]
        i = w.index(max(w))
        if i==0: m=(x0+x1)/2; stack += [(x0,m,y0,y1,b0,b1,dep+1),(m,x1,y0,y1,b0,b1,dep+1)]
        elif i==1: m=(y0+y1)/2; stack += [(x0,x1,y0,m,b0,b1,dep+1),(x0,x1,m,y1,b0,b1,dep+1)]
        else: m=(b0+b1)/2; stack += [(x0,x1,y0,y1,b0,m,dep+1),(x0,x1,y0,y1,m,b1,dep+1)]
        # also split N-boundary straddlers handled automatically by recursion
    res = dict(passed=npass, inN=nN, fail=len(fail), minmargin=minmargin, secs=round(time.time()-t0,1))
    print(res, flush=True)
    if log: open(log,'w').write(str(res)+'\n'+'\n'.join(map(str,fail[:50])))
    return res, fail

if __name__ == '__main__':
    run(float(sys.argv[1]) if len(sys.argv)>1 else 0.05, log=sys.argv[2] if len(sys.argv)>2 else None)
