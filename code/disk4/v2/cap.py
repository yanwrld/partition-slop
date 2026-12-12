"""The capillary profile Phi_lambda (v2, independent).

Paper, Proposition `cap': for 0 <= lambda < 1 put beta0 = arccos(-lambda).
Along the line a + b = beta0 (theta = 2a, psi = 2b),
    t(a) = 4 sin^2 a (hh(a) + hh(beta0 - a))   increases from 0 to pi on (0, pi),
    V(a) = 2 sin a gg(beta0 - a) + 2 lambda a,
and Phi_lambda(t) = V(a(t)).  Phi_0 = I, the relative isoperimetric profile.
We bracket a(t) by bisection, deciding each comparison rigorously, and return
V over the bracket.  Phi(0) = 0 and Phi(pi) = 2 pi lambda are exact.
"""
import ia
from mpmath import mpf

def beta0(lam):
    lam = ia.I(lam) if not hasattr(lam, 'a') else lam
    return ia.PI / 2 + ia.atan(lam / ia.sqrt(1 - lam * lam))   # pi/2 + arcsin(lam)

def tfun(a, b0):
    return 4 * ia.sq(ia.sin(a)) * (ia.hh(a) + ia.hh(b0 - a))

def Vfun(a, b0, lam):
    return 2 * ia.sin(a) * ia.gg(b0 - a) + 2 * lam * a

def bracket(t, lam, steps=None):
    """Interval [a_lo, a_hi] with t(a_lo) < t < t(a_hi), proven."""
    lam = ia.I(lam) if not hasattr(lam, 'a') else lam
    b0 = beta0(lam)
    lo, hi = mpf(0), mpf('3.1')
    assert tfun(ia.I(hi), b0).a > t.b, "t too close to pi for this bracket"
    steps = steps or (ia.iv.prec - 8)
    for _ in range(steps):
        m = (lo + hi) / 2
        tm = tfun(ia.I(m), b0)
        if tm.b < t.a:
            lo = m
        elif tm.a > t.b:
            hi = m
        else:
            break          # t(m) and t overlap: the bracket is as tight as the arithmetic allows
    return ia.I(lo, hi), b0, lam

def Phi(t, lam):
    t = ia.I(t) if not hasattr(t, 'a') else t
    lam = ia.I(lam) if not hasattr(lam, 'a') else lam
    if t.a <= 0:
        raise ValueError("use Phi(0) = 0 symbolically")
    A, b0, lam = bracket(t, lam)
    return Vfun(A, b0, lam)

def I(t):
    return Phi(t, 0)

def a_of(t, lam):
    return bracket(ia.I(t) if not hasattr(t, 'a') else t, lam)[0]
