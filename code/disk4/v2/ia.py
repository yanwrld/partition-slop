"""Interval layer for the second, independent implementation (code/disk4/v2).

Built on mpmath's interval context `iv` (directed-rounding interval arithmetic),
not on python-flint/Arb, which the first implementation used.  Nothing here
imports any module from code/disk4/.
"""
from mpmath import iv, mpf
iv.prec = 80
from mpmath import mp as _mp; _mp.prec = 80

def I(a, b=None):
    """Interval [a,b] (or the point a).  Strings are read exactly by mpmath."""
    if b is None:
        return iv.mpf(a)
    return iv.mpf([a, b])

PI = iv.pi
ZERO = I(0)
ONE = I(1)

def lo(x): return mpf(x.a)
def hi(x): return mpf(x.b)
def mid(x): return x.mid            # a thin interval
def width(x): return mpf(x.b) - mpf(x.a)  # rounded; used only for decisions
def hull(x, y): return iv.mpf([min(x.a, y.a), max(x.b, y.b)])
def isect(x, y):
    a, b = max(x.a, y.a), min(x.b, y.b)
    return iv.mpf([a, b]) if a <= b else None
def sq(x):
    """x^2 with the dependency on the sign of x removed."""
    if x.a >= 0: return x * x
    if x.b <= 0: return (-x) * (-x)
    m = max(-x.a, x.b)
    return iv.mpf([0, (iv.mpf(m) * m).b])
def absv(x):
    if x.a >= 0: return x
    if x.b <= 0: return -x
    return iv.mpf([0, max(-x.a, x.b)])
def sqrt(x): return iv.sqrt(x)
def sin(x): return iv.sin(x)
def cos(x): return iv.cos(x)
def atan2(y, x): return iv.atan2(y, x)
def atan(x): return iv.atan2(x, ONE)

# --- the arc functions, with rigorous handling of small arguments ---------
# gg(b) = b/sin b, hh(b) = (2b - sin 2b)/(8 sin^2 b), and their derivatives.
# For |b| <= 1 we use alternating power series in u = b^2 whose terms decrease
# in absolute value (the ratio of consecutive terms is below 1 for u <= 1), so
# the error after N terms lies between 0 and the next term:
#   sin b / b             = sum_k (-1)^k u^k/(2k+1)!
#   (2b - sin 2b)/(8b^3)  = sum_j (-1)^j 4^j u^j/(2j+3)!
#   (sin b - b cos b)/b^3 = sum_{k>=1} (-1)^(k+1) 2k u^(k-1)/(2k+1)!
from math import factorial
NTERMS = 14

def _coeffs(kind):
    if kind == 'sinc':
        return [iv.mpf((-1)**k) / factorial(2*k + 1) for k in range(NTERMS + 1)]
    if kind == 'h3':
        return [iv.mpf((-1)**j * 4**j) / factorial(2*j + 3) for j in range(NTERMS + 1)]
    if kind == 'd3':
        return [iv.mpf((-1)**(k + 1) * 2*k) / factorial(2*k + 1) for k in range(1, NTERMS + 2)]
_C = {k: _coeffs(k) for k in ('sinc', 'h3', 'd3')}

def _series(kind, u):
    c = _C[kind]
    acc = c[NTERMS - 1]
    for k in range(NTERMS - 2, -1, -1):
        acc = acc * u + c[k]
    tail = c[NTERMS] * u**NTERMS            # the first omitted term
    return acc + iv.mpf([min(0, tail.a), max(0, tail.b)])

def _split(b, small, big):
    """Evaluate small() on the part of b in [-1,1] and big() on the rest."""
    lo_, hi_ = mpf(b.a), mpf(b.b)
    parts = []
    if hi_ >= -1 and lo_ <= 1:
        parts.append(small(iv.mpf([max(lo_, -1), min(hi_, 1)])))
    if hi_ > 1:
        parts.append(big(iv.mpf([max(lo_, 1), hi_])))
    if lo_ < -1:
        parts.append(big(iv.mpf([lo_, min(hi_, -1)])))
    r = parts[0]
    for p in parts[1:]:
        r = hull(r, p)
    return r

def sinc(b):
    return _split(b, lambda x: _series('sinc', sq(x)), lambda x: iv.sin(x) / x)

def gg(b):
    return ONE / sinc(b)

def hh(b):
    def small(x):
        return x * _series('h3', sq(x)) / sq(_series('sinc', sq(x)))
    return _split(b, small, lambda x: (2*x - iv.sin(2*x)) / (8 * sq(iv.sin(x))))

def dgg(b):
    """gg'(b) = (sin b - b cos b)/sin^2 b."""
    def small(x):
        return x * _series('d3', sq(x)) / sq(_series('sinc', sq(x)))
    return _split(b, small, lambda x: (iv.sin(x) - x*iv.cos(x)) / sq(iv.sin(x)))

def dhh(b):
    """hh'(b) = (sin b - b cos b)/(2 sin^3 b)."""
    def small(x):
        c = _series('sinc', sq(x))
        return _series('d3', sq(x)) / (2 * c * c * c)
    def big(x):
        sb = iv.sin(x)
        return (sb - x*iv.cos(x)) / (2 * sb * sb * sb)
    return _split(b, small, big)

def set_prec(p):
    from mpmath import mp
    mp.prec = p
    """Change the working precision (bits) and refresh the cached constants."""
    global PI, ZERO, ONE, _C
    iv.prec = p
    PI = iv.pi; ZERO = I(0); ONE = I(1)
    _C = {k: _coeffs(k) for k in ('sinc', 'h3', 'd3')}
