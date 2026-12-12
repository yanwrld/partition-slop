"""Forward-mode automatic differentiation over mpmath intervals (v2).

An AD number carries an interval value and an interval gradient with respect
to n variables.  Evaluated over a box, the gradient part encloses the range of
the true gradient over the box, which is what the mean-value form needs.
"""
from mpmath import iv
import ia

class AD:
    __slots__ = ('v', 'g')
    def __init__(self, v, g):
        self.v = v; self.g = g
    @staticmethod
    def const(c, n):
        return AD(c if isinstance(c, iv.mpf.__class__) or hasattr(c, 'a') else iv.mpf(c), [ia.ZERO]*n)
    @staticmethod
    def var(x, i, n):
        g = [ia.ZERO]*n; g[i] = ia.ONE
        return AD(x, g)
    def _lift(self, o):
        if isinstance(o, AD): return o
        return AD(o if hasattr(o, 'a') else iv.mpf(o), [ia.ZERO]*len(self.g))
    def __add__(self, o):
        o = self._lift(o); return AD(self.v + o.v, [a + b for a, b in zip(self.g, o.g)])
    __radd__ = __add__
    def __neg__(self): return AD(-self.v, [-a for a in self.g])
    def __sub__(self, o):
        o = self._lift(o); return AD(self.v - o.v, [a - b for a, b in zip(self.g, o.g)])
    def __rsub__(self, o): return self._lift(o) - self
    def __mul__(self, o):
        o = self._lift(o)
        return AD(self.v * o.v, [a * o.v + self.v * b for a, b in zip(self.g, o.g)])
    __rmul__ = __mul__
    def __truediv__(self, o):
        o = self._lift(o)
        q = self.v / o.v
        return AD(q, [(a - q * b) / o.v for a, b in zip(self.g, o.g)])
    def __rtruediv__(self, o): return self._lift(o) / self
    def chain(self, fv, dv):
        return AD(fv, [dv * a for a in self.g])

def lift(x, n):
    return x if isinstance(x, AD) else AD(x if hasattr(x, 'a') else iv.mpf(x), [ia.ZERO]*n)

def sq(x): return x.chain(ia.sq(x.v), 2 * x.v)
def sin(x): return x.chain(ia.sin(x.v), ia.cos(x.v))
def cos(x): return x.chain(ia.cos(x.v), -ia.sin(x.v))
def sqrt(x):
    r = ia.sqrt(x.v); return x.chain(r, 1 / (2 * r))
def atan(x): return x.chain(ia.atan(x.v), 1 / (1 + ia.sq(x.v)))
def hh(x): return x.chain(ia.hh(x.v), ia.dhh(x.v))
def gg(x): return x.chain(ia.gg(x.v), ia.dgg(x.v))

# plain-interval versions with the same names, so geometry code can run on
# either kind of number
class P:
    sq = staticmethod(ia.sq); sin = staticmethod(ia.sin); cos = staticmethod(ia.cos)
    sqrt = staticmethod(ia.sqrt); atan = staticmethod(ia.atan)
    hh = staticmethod(ia.hh); gg = staticmethod(ia.gg)
class A:
    sq = staticmethod(sq); sin = staticmethod(sin); cos = staticmethod(cos)
    sqrt = staticmethod(sqrt); atan = staticmethod(atan)
    hh = staticmethod(hh); gg = staticmethod(gg)
