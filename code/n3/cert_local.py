"""Part 2 of the main-case certificate: the Hessian of Phi is positive definite on
N = [1/2-d,1/2+d] x [y*-d,y*+d] x [-d,d].  Phi(c,A)-terms are written with signed A:
phi(c,A) = c g(A/c^2), g even; g'(s) = 2 sin(theta), g''(s) = 4 cos(theta) sin(theta)^3/(sin(theta)-theta cos(theta)),
theta = theta(s) the odd inverse of h(theta)/4.  Near theta = 0 the quotients are evaluated by alternating
Taylor series with certified remainders, so no 0/0 occurs."""
import sys, math, time
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dido import *
from flint import arb
THIRD = arb(1)/3
YS = arb(2)/3 - PI/6 + arb(3).sqrt()/4
K = 14
FACT = [arb(math.factorial(n)) for n in range(2*K+6)]

def iv(a,b): return arb.union(arb(a),arb(b))

def theta_of_s(sl, sh):
    """floats sl<=sh -> enclosure of theta(s) for s in [sl,sh] as (tl,th) floats (theta odd, increasing)."""
    def lower(s): return theta_lower(4*s) if s >= 0 else -theta_upper(-4*s)
    def upper(s): return theta_upper(4*s) if s >= 0 else -theta_lower(-4*s)
    # 4*s in float: make outward
    return lower(math.nextafter(sl,-math.inf) if sl!=0 else 0.0), upper(math.nextafter(sh,math.inf) if sh!=0 else 0.0)

def _poly(u, coeffs):
    s = arb(0); p = arb(1)
    for c in coeffs: s += c*p; p = p*u
    return s
SC = [arb((-1)**k)/FACT[2*k+1] for k in range(K+1)]
TC = [arb((-1)**(k+1)*2*k)/FACT[2*k+1] for k in range(1,K+1)]
def Sser(u):  # sin(t)/t, u = t^2 thin, 0<=u<=4; alternating series, certified remainder
    R = u**(K+1)/FACT[2*K+3] if u > 0 else arb(0)
    return _poly(u, SC) + arb(0, hi(R)) if u > 0 else arb(1)
def Tser(u):  # (sin t - t cos t)/t^3
    if not u > 0: return arb(1)/3
    R = 2*(K+1)*u**K/FACT[2*K+3]
    return _poly(u, TC) + arb(0, hi(R))
# monotonicity on [0, UMAX]: S'(u) < 0 and T'(u) < 0 (checked by check_monotone below)
UMAX = 2.0
def check_monotone():
    U = arb.union(arb(0), arb(UMAX))
    dS = _poly(U, [SC[k]*k for k in range(1,K+1)]) + arb(0, hi(arb(UMAX)**K*(K+1)/FACT[2*K+3]))
    dT = _poly(U, [TC[k]*k for k in range(1,K)]) + arb(0, hi(arb(UMAX)**(K-1)*2*(K+1)*K/FACT[2*K+3]))
    return dS < 0, dT < 0, dS, dT

def gder(tl, th):
    """enclosures of g'(s)=2 sin(theta) and g''(s) for theta in [tl,th], theta^2 <= UMAX.
    S(u)=sin t/t and T(u)=(sin t - t cos t)/t^3 are decreasing in u=t^2 on [0,UMAX] (check_monotone),
    so they are enclosed by their values at the end points of the u-range."""
    T = iv(tl,th)
    mn = 0.0 if tl <= 0 <= th else min(abs(tl), abs(th)); mx = max(abs(tl), abs(th))
    ul = max(lo(arb(mn)*arb(mn)), 0.0) if mn > 0 else 0.0   # squares formed in ball arithmetic, outward-rounded
    uh = hi(arb(mx)*arb(mx))
    assert uh <= UMAX
    S = arb.union(Sser(arb(uh)), Sser(arb(ul)))
    Tt = arb.union(Tser(arb(uh)), Tser(arb(ul)))
    g1 = 2*T*S
    g2 = 4*T.cos()*S**3/Tt
    return g1, g2

def term_hess(c0,c1, A, dc, dA, d2A):
    """Hessian enclosure (3x3 list of arb) of phi(c(v),A(v)); dc,dA gradient vectors (arb), d2A hessian of A."""
    C = iv(c0,c1)
    s = A/(C*C)
    tl, th = theta_of_s(lo(s), hi(s))
    g1, g2 = gder(tl, th)
    pcc = (2*s/C)*g1 + 4*s*s*g2/C
    pcA = (-g1 - 2*s*g2)/(C*C)
    pAA = g2/(C**3)
    pA = g1/C
    H = [[arb(0)]*3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            H[i][j] = pcc*dc[i]*dc[j] + pcA*(dc[i]*dA[j]+dA[i]*dc[j]) + pAA*dA[i]*dA[j] + pA*d2A[i][j]
    return H

def hess(box):
    x0,x1,y0,y1,b0,b1 = box
    X = iv(x0,x1); Y = iv(y0,y1); B = iv(b0,b1)
    z = arb(0); h = arb(1)/2
    Al = (THIRD - X*Y - B)/2; Ar = (THIRD - (1-X)*Y + B)/2; Ab = B/2
    Hl = term_hess(x0,x1, Al, [arb(1),z,z], [-Y/2,-X/2,-h], [[z,-h,z],[-h,z,z],[z,z,z]])
    Hr = term_hess(lo(1-arb(x1)),hi(1-arb(x0)), Ar, [arb(-1),z,z], [Y/2,-(1-X)/2,h], [[z,h,z],[h,z,z],[z,z,z]])
    Hb = term_hess(y0,y1, Ab, [z,arb(1),z], [z,z,h], [[z]*3,[z]*3,[z]*3])
    return [[Hl[i][j]+Hr[i][j]+Hb[i][j] for j in range(3)] for i in range(3)]

def pd(H):
    m1 = H[0][0]
    m2 = H[0][0]*H[1][1]-H[0][1]*H[1][0]
    m3 = (H[0][0]*(H[1][1]*H[2][2]-H[1][2]*H[2][1]) - H[0][1]*(H[1][0]*H[2][2]-H[1][2]*H[2][0])
          + H[0][2]*(H[1][0]*H[2][1]-H[1][1]*H[2][0]))
    return (m1 > 0 and m2 > 0 and m3 > 0), (m1,m2,m3)

def run(d=0.05, start=4, maxdepth=12, log=None):
    ys = float(YS.mid())
    # N must contain [ys-d, ys+d] exactly as used in cert_far; widen by 1e-12 for safety
    lo_y, hi_y = ys-d-1e-12, ys+d+1e-12
    mono = check_monotone(); assert mono[0] and mono[1], mono
    t0=time.time(); n=0; mins=[None,None,None]; fails=[]
    stack=[]
    for i in range(start):
        for j in range(start):
            for k in range(start):
                a=0.5-d-1e-12; w=(2*d+2e-12)/start; wy=(hi_y-lo_y)/start
                stack.append((a+i*w,a+(i+1)*w, lo_y+j*wy, lo_y+(j+1)*wy, -d-1e-12+k*w, -d-1e-12+(k+1)*w, 0))
    while stack:
        *box, dep = stack.pop()
        ok, ms = pd(hess(tuple(box)))
        if ok:
            n+=1
            for q in range(3):
                v = lo(ms[q]); mins[q] = v if mins[q] is None else min(mins[q], v)
            continue
        if dep >= maxdepth: fails.append(box); continue
        x0,x1,y0,y1,b0,b1 = box
        xm,ym,bm=(x0+x1)/2,(y0+y1)/2,(b0+b1)/2
        for xa,xb in ((x0,xm),(xm,x1)):
            for ya,yb in ((y0,ym),(ym,y1)):
                for ba,bb in ((b0,bm),(bm,b1)):
                    stack.append((xa,xb,ya,yb,ba,bb,dep+1))
    res=dict(d=d, boxes=n, fails=len(fails), min_minors=mins, secs=round(time.time()-t0,1))
    print(res, flush=True)
    if log: open(log,'w').write(str(res)+'\n')
    return res
if __name__=='__main__':
    run(float(sys.argv[1]) if len(sys.argv)>1 else 0.05, log=sys.argv[2] if len(sys.argv)>2 else None)
