"""Rigorous (arb ball arithmetic) bounds for Kx(theta, t), the least relative
perimeter of a set in the unit disk with area t whose trace on the circle has
measure theta (circular-arc comparison bound), and for
    M(t) = min_theta Kx(theta, t) + lam * theta.
Conventions: c = 2 sin(theta/2) (chord), seg = (theta - sin theta)/2,
D = t - seg (signed chord-arc area); the comparison arc has central angle psi,
D = (c^2/8)(psi - sin psi)/sin^2(psi/2), length c*psi/(2 sin(psi/2))
= sqrt(2D) * psi/sqrt(psi - sin psi).
"""
from flint import arb, ctx
ctx.prec = 80
PI = arb.pi()
TWO_PI = 2*PI

def iv(lo, hi):
    lo, hi = arb(lo), arb(hi)
    return lo.union(hi)

import math
# outward rounding: float() rounds to nearest, so step one ulp outward
def lo(x): return math.nextafter(float(x.lower()), -math.inf)
def hi(x): return math.nextafter(float(x.upper()), math.inf)

def Dfun(c, psi):
    # c, psi arb (points); psi in (0, 2pi)
    s = (psi/2).sin()
    return c*c/8 * (psi - psi.sin()) / (s*s)

def psi_lower(c, D, steps=40):
    """certified psi_l <= psi*(c,D) for D>0 (c point arb >= 0)."""
    if hi(c) <= 0: return TWO_PI  # full circle
    a, b = 0.0, 2*float(PI.mid())
    for _ in range(steps):
        m = (a+b)/2
        v = Dfun(c, arb(m))
        if hi(v) < lo(D): a = m      # D(m) < D  => m < psi*
        else: b = m
    return arb(a)

def psi_upper(c, D, steps=40):
    """certified psi_u >= psi*(c,D)."""
    if hi(c) <= 0: return TWO_PI
    a, b = 0.0, 2*float(PI.mid())
    for _ in range(steps):
        m = (a+b)/2
        v = Dfun(c, arb(m))
        if lo(v) > hi(D): b = m      # D(m) > D => m > psi*
        else: a = m
    return arb(b) if b < 2*float(PI.mid()) else TWO_PI

def g_lo(psil, psiu):
    """lower bound of g(psi)=psi/sqrt(psi-sin psi) on [psil,psiu] (decreasing on
    (0,pi], increasing on [pi,2pi])."""
    pl, pu = float(psil.mid()), float(psiu.mid())
    if pu <= float(PI.mid()): x = psiu
    elif pl >= float(PI.mid()): x = psil
    else: return arb(lo(PI.sqrt()))
    v = x/((x - x.sin()).sqrt())
    return arb(lo(v))

def _pos_lower(c_lo, c_hi, Dl, Du):
    # L lower bound for D in [Dl, Du], Dl > 0
    psil = psi_lower(c_hi, Dl)
    psiu = psi_upper(c_lo, Du)
    b1 = 0.0
    if lo(psil) > 1e-12 and lo(c_lo) > 0:
        f = psil/(2*(psil/2).sin())
        b1 = lo(c_lo*f)
    b2 = lo((2*Dl).sqrt() * g_lo(psil, psiu))
    return max(b1, b2, max(lo(c_lo), 0.0))

def Kx_lower(th_l, th_h, t_l, t_h):
    th = iv(th_l, th_h); t = iv(t_l, t_h)
    c = 2*(th/2).sin(); seg = (th - th.sin())/2
    c_lo = arb(max(lo(c), 0.0)); c_hi = arb(hi(c))
    D = t - seg
    Dl, Du = lo(D), hi(D)
    if Dl <= 0 <= Du: return max(lo(c_lo), 0.0)
    if Dl > 0: return _pos_lower(c_lo, c_hi, arb(Dl), arb(Du))
    return _pos_lower(c_lo, c_hi, arb(-Du), arb(-Dl))

def Kx_upper_pt(theta, t):
    """upper bound of Kx at a point (theta in (0,2pi) exclusive, so c>0)."""
    th = arb(theta); tt = arb(t)
    c = 2*(th/2).sin(); D = tt - (th - th.sin())/2
    if hi(D) < 0: D = -D
    if lo(D) <= 0: D = arb(max(abs(lo(D)), abs(hi(D))))
    psiu = psi_upper(arb(lo(c)), D)
    f = psiu/(2*(psiu/2).sin())
    return hi(arb(hi(c))*f)

def M_lower(t_l, t_h, lam, tol=1e-4, maxit=200000):
    """lower bound of inf_{t in [t_l,t_h], theta in [0,2pi]} Kx + lam*theta."""
    import heapq
    tp = hi(TWO_PI)
    # upper bound of the inf: evaluate at a few points
    ub = min(Kx_upper_pt(th, t_l) + lam*th for th in [0.3*k for k in range(1, 21)])
    heap = [(Kx_lower(0.0, tp, t_l, t_h), 0.0, tp)]
    it = 0
    while heap:
        lb, a, b = heapq.heappop(heap)
        if lb >= ub - tol or it > maxit:
            return lb
        it += 1
        m = (a+b)/2
        for (x, y) in ((a, m), (m, b)):
            v = Kx_lower(x, y, t_l, t_h) + lam*x
            if v < ub:
                heapq.heappush(heap, (v, x, y))
        # point upper bound
        if 0 < m < tp:
            ub = min(ub, Kx_upper_pt(m, t_l) + lam*m)
    return ub - tol

def Kx_upper_box(th_l, th_h, t_l, t_h):
    """upper bound of Kx over a box where D = t - seg > 0 and c > 0."""
    th = iv(th_l, th_h); t = iv(t_l, t_h)
    c = 2*(th/2).sin(); D = t - (th - th.sin())/2
    assert lo(D) > 0 and lo(c) > 0
    psiu = psi_upper(arb(lo(c)), arb(hi(D)))
    f = psiu/(2*(psiu/2).sin())
    return hi(arb(hi(c))*f)

def kappa_upper(th_l, th_h, t_l, t_h):
    """upper bound of d/dt Kx (arc curvature) over a box with D>0."""
    th = iv(th_l, th_h); t = iv(t_l, t_h)
    c = 2*(th/2).sin(); D = t - (th - th.sin())/2
    if not lo(D) > 0: return None
    psiu = psi_upper(arb(max(lo(c), 0.0)), arb(hi(D)))
    return hi(((psiu - psiu.sin())/(2*arb(lo(D)))).sqrt())
