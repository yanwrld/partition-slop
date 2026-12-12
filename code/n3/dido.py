"""Rigorous (Arb ball arithmetic) tools for the Dido function
phi(c,A) = length of the circular arc on a chord of length c that cuts off area A (A>=0).
Parametrisation: half-angle theta in (0,pi); A = c^2 h(theta)/4, phi = c*theta/sin(theta),
h(theta) = (theta - sin(theta)cos(theta))/sin(theta)^2.  phi(c,A) = c*g(A/c^2), g(s)=theta/sin(theta) with h(theta)=4s.
Facts used (proved in the write-up): h is odd and strictly increasing on (-pi,pi); theta/sin(theta) is even
and increasing in |theta|; hence g is even and increasing in |s|.
"""
import math
from flint import arb, ctx
ctx.prec = 80
PI = arb.pi()
PI_UP = math.nextafter(math.pi, math.inf)        # float strictly above pi
HALFPI_UP = math.nextafter(math.pi/2, math.inf)  # float strictly above pi/2
HALFPI_LO = math.nextafter(math.pi/2, -math.inf) # float strictly below pi/2
assert arb(PI_UP) > PI and arb(HALFPI_UP) > PI/2 and arb(HALFPI_LO) < PI/2

def h_float(t):
    if abs(t) < 1e-6: return 2*t/3
    return (t - math.sin(t)*math.cos(t))/math.sin(t)**2

_KS = 16
_F = [arb(math.factorial(n)) for n in range(2*_KS+6)]
def _alt(u, coeffs, rem):
    s = arb(0); p = arb(1)
    for c in coeffs: s += c*p; p = p*u
    return s + arb(0, float((rem*1.0001).mid()) if False else 0) + rem
def h_arb(t):  # t a thin arb, 0<t<pi; certified enclosure of h(t)
    if t < arb(0.5):
        # h = t*U/S^2, U = (t - sin t cos t)/t^3 = sum_{k>=1} (-1)^(k+1) 4^k u^(k-1)/(2k+1)!,
        # S = sin t/t = sum (-1)^k u^k/(2k+1)!, u = t^2 <= 1/4; alternating with decreasing terms,
        # so the tail is bounded by the first omitted term.
        u = t*t
        Uc = [arb((-1)**(k+1)*4**k)/_F[2*k+1] for k in range(1,_KS+1)]
        Sc = [arb((-1)**k)/_F[2*k+1] for k in range(_KS+1)]
        def ev(cs):
            s_ = arb(0); p = arb(1)
            for c in cs: s_ += c*p; p = p*u
            return s_
        Ur = arb(0, float((arb(4)**(_KS+1)*u**_KS/_F[2*_KS+3]).upper())*2)
        Sr = arb(0, float((u**(_KS+1)/_F[2*_KS+3]).upper())*2)
        U = ev(Uc) + Ur; S = ev(Sc) + Sr
        return t*U/(S*S)
    s = t.sin(); c = t.cos()
    return (t - s*c)/(s*s)

def theta_float(k):  # solve h(theta)=k, k>=0, float
    if k <= 0: return 0.0
    lo, hi = 0.0, math.pi
    for _ in range(200):
        mid = 0.5*(lo+hi)
        if h_float(mid) < k: lo = mid
        else: hi = mid
    return 0.5*(lo+hi)

def theta_lower(k):
    """certified float t with h(t) <= k (k>=0 given as float upper-trusted? no: k is an exact float);
    returns t such that theta(k) >= t."""
    if k <= 0: return 0.0
    t = theta_float(k)
    for _ in range(60):
        t = t*(1-1e-12) - 1e-300
        if t <= 0: return 0.0
        v = h_arb(arb(t))
        if v < arb(k): return t   # certified h(t) < k  => theta(k) > t
        t = t*(1-1e-9)
    return 0.0

def theta_upper(k):
    """certified float t with theta(k) <= t (t may be pi)."""
    if k <= 0: return 0.0
    t = theta_float(k)
    for _ in range(60):
        t = t*(1+1e-12) + 1e-300
        if t >= math.pi: return PI_UP
        v = h_arb(arb(t))
        if v > arb(k): return t
        t = t*(1+1e-9)
    return PI_UP

def g_lower_from_theta(t):  # lower bound for theta/sin(theta) at theta=t>=0 (increasing)
    if t <= 0: return arb(1)
    if t >= math.pi: t = math.pi   # float pi < true pi; theta/sin(theta) is increasing, so this stays a lower bound
    a = arb(t)
    return a/a.sin()

def phi_lower(c0, c1, a0, a1=None):
    """lower bound of phi(c,A) for c in [c0,c1] (c0>=0), |A| in [a0, a1] (a0>=0). floats in, arb out.
    Uses: phi>=c (arc >= chord); phi = c g(|A|/c^2) >= c0 g(a0/c1^2); phi >= 2 sqrt(pi|A|) - c."""
    best = arb(c0)
    if c1 > 0 and a0 > 0 and c0 > 0:
        # s_lo = a0/c1^2, rounded down: compute in arb and take lower endpoint
        s = arb(a0)/(arb(c1)*arb(c1))
        k = 4*s
        klo = lo(k)   # outward-rounded lower endpoint
        t = theta_lower(klo)
        b = arb(c0)*g_lower_from_theta(t)
        if b > best: best = b
    if a0 > 0:
        b = 2*(PI*arb(a0)).sqrt() - arb(c1)
        if b > best: best = b
    return best

# ---- outward-rounded float endpoints of arb balls ----
def lo(x):
    v = float(x.lower()); return math.nextafter(v, -math.inf)
def hi(x):
    v = float(x.upper()); return math.nextafter(v, math.inf)

def theta_range(c0, c1, a0, a1):
    """enclosure [tl, tu] (floats) of theta(|A|/c^2) over c in [c0,c1], |A| in [a0,a1]; c0>=0."""
    if a0 <= 0: tl = 0.0
    else:
        k = 4*arb(a0)/(arb(c1)*arb(c1)); tl = theta_lower(lo(k))
    if a1 <= 0: tu = 0.0
    elif c0 <= 0: tu = PI_UP
    else:
        k = 4*arb(a1)/(arb(c0)*arb(c0)); tu = theta_upper(hi(k))
    return tl, tu

def sin_max(tl, tu):
    if tl <= HALFPI_UP and tu >= HALFPI_LO: return arb(1)   # pi/2 may lie in [tl,tu]: 1 is always an upper bound
    # sin is unimodal on [0, pi]; with pi/2 outside [tl, tu] its max is at an endpoint.
    # Compare the exact upper endpoints of the two balls (radius-zero arbs, so the comparison is exact);
    # plain max() of overlapping balls would not be rigorous.
    u1, u2 = arb(tl).sin().upper(), arb(tu).sin().upper()
    return u1 if u1 >= u2 else u2

def cos_range(tl, tu):  # cos decreasing on [0,pi]; tu may be PI_UP > pi, then use -1
    low = arb(tu).cos() if tu < math.pi else arb(-1)
    return low, arb(tl).cos()
