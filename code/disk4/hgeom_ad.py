"""Forward-mode automatic differentiation (3 directions: s, Re p, Im p) on top of arb/acb balls,
used to enclose the Jacobian of the area map over a whole box (mean-value form, Krawczyk)."""
from flint import arb, acb
from hgeom import Hiv, Hpt

NV = 3

def _c(x):
    if isinstance(x, D): return x
    return D(acb(x), [acb(0)] * NV)

class D:
    __slots__ = ("v", "g")
    def __init__(self, v, g): self.v = v; self.g = g
    def __add__(a, b): b = _c(b); return D(a.v + b.v, [x + y for x, y in zip(a.g, b.g)])
    __radd__ = __add__
    def __sub__(a, b): b = _c(b); return D(a.v - b.v, [x - y for x, y in zip(a.g, b.g)])
    def __rsub__(a, b): return _c(b) - a
    def __neg__(a): return D(-a.v, [-x for x in a.g])
    def __mul__(a, b): b = _c(b); return D(a.v * b.v, [a.v * y + b.v * x for x, y in zip(a.g, b.g)])
    __rmul__ = __mul__
    def __truediv__(a, b):
        b = _c(b); q = a.v / b.v
        return D(q, [(x - q * y) / b.v for x, y in zip(a.g, b.g)])
    def __rtruediv__(a, b): return _c(b) / a
    def conj(a): return D(a.v.conjugate(), [x.conjugate() for x in a.g])
    def re(a): return D(acb(a.v.real), [acb(x.real) for x in a.g])
    def im(a): return D(acb(a.v.imag), [acb(x.imag) for x in a.g])

def sqrt_r(a):
    r = acb(a.v.real.sqrt())
    return D(r, [x / (2 * r) for x in a.g])

def atan2_r(y, x):
    yv, xv = y.v.real, x.v.real
    val = acb(arb.atan2(yv, xv)); den = xv * xv + yv * yv
    return D(val, [acb((xv * dy.real - yv * dx.real) / den) for dx, dy in zip(x.g, y.g)])

def Hd_pt(u):
    """H'(u) at an arb ball u (|u|<1): series sum c_n (2n+1) u^{2n} or closed form."""
    a = abs(u)
    if a.upper() < 0.25:
        N = 30; tot = arb(0); c = arb(1); u2 = u * u; up = arb(1)
        for n in range(N + 1):
            tot += 2 * c / (2 * n + 3) * (2 * n + 1) * up
            up *= u2; c = c * (2 * n + 1) / (2 * n + 2)
        return tot + arb(0, 3 * a.upper() ** (2 * N + 2) / (1 - a.upper() ** 2) ** 2)
    return 2 / (1 - u * u).sqrt() - 2 * Hpt(u) / u

def Hd_iv(u):
    """Enclosure of H' over ball u: H' is even and increasing in |u| (positive coefficients)."""
    lo_abs = arb(0) if (u.lower() <= 0 <= u.upper()) else arb(min(abs(arb(u.lower())).lower(), abs(arb(u.upper())).lower()))
    hi_abs = arb(max(abs(arb(u.lower())).upper(), abs(arb(u.upper())).upper()))
    if not hi_abs < 1: return None
    return Hd_pt(lo_abs).union(Hd_pt(hi_abs))

def H_ad(u):
    ur = u.v.real
    h = Hiv(ur); hd = Hd_iv(ur)
    if h is None or hd is None: return None
    return D(acb(h), [acb(hd * x.real) for x in u.g])

I = acb(0, 1)

def cexp_i(theta): return acb(theta.cos(), theta.sin())

def Mx(w, x): return (w + x) / (1 + x.conj() * w)
def Mp(w, p): return (w - p) / (1 - p.conj() * w)
def dirfac(w, p):
    z = 1 - p.conj() * w; zc = z.conj()
    return zc * zc / (z * zc).re()

def curv(P, t):
    n = I * t
    return 2 * (P.conj() * n).re() / (1 - (P * P.conj()).re())

def edge_int(P, Q, k):
    d2 = ((Q - P) * (Q - P).conj()).re(); d = sqrt_r(d2)
    h = H_ad(k * d / 2)
    if h is None: return None
    return (P.conj() * Q).im() / 2 + d2 / 4 * h

def circ_int(Q1, Q2):
    z = Q1.conj() * Q2
    return (arb.pi() + 2 * atan2_r(-z.im(), 1 - z.re())) / 2

def areas_ad(s, px, py):
    """s, px, py: arb balls. Returns list of D (value enclosure over box + gradient enclosure)."""
    S = D(acb(s), [acb(1), acb(0), acb(0)])
    P = D(acb(px), [acb(0), acb(1), acb(0)]) + D(acb(0, py), [acb(0), acb(0), acb(0, 1)])
    w120 = _c(cexp_i(2 * arb.pi() / 3)); w60 = _c(cexp_i(arb.pi() / 3))
    J1c, J2c = -S, S
    q1c = Mx(w120, J1c); q2c = Mx(w120.conj(), J1c); q3c = Mx(w60, J2c); q4c = Mx(w60.conj(), J2c)
    f1 = dirfac(J1c, P); f2 = dirfac(J2c, P)
    J1 = Mp(J1c, P); J2 = Mp(J2c, P)
    t0 = f1; t1 = f1 * w120; t2 = f1 * w120.conj(); t3 = f2 * w60; t4 = f2 * w60.conj()
    q1, q2, q3, q4 = [Mp(q, P) for q in (q1c, q2c, q3c, q4c)]
    E0 = edge_int_smooth(J1, J2, curv(J1, t0)); E1 = edge_int(J1, q1, curv(J1, t1)); E2 = edge_int(J1, q2, curv(J1, t2))
    E3 = edge_int(J2, q3, curv(J2, t3)); E4 = edge_int(J2, q4, curv(J2, t4))
    if None in (E0, E1, E2, E3, E4): return None
    A = E1 + circ_int(q1, q2) - E2
    C = E0 + E3 + circ_int(q3, q1) - E1
    B = E4 + circ_int(q4, q3) - E3
    arcs = [2 * circ_int(q1, q2), 2 * circ_int(q4, q3), 2 * circ_int(q3, q1)]
    return [A, B, C], arcs

# ---- smooth treatment of the central wall e0 near s = 0 (J1 = J2) ----------------------------
# Green integral of an arc of curvature k with chord^2 = d2:
#   (1/2) Im(conj P Q) + (d2/4) H(k d/2) = (1/2) Im(conj P Q) + (k/8) d2^{3/2} G(k^2 d2 / 4),
# with G(v) = H(sqrt v)/sqrt v = sum c_n v^n, c_n = 2 binom(2n,n)/(4^n (2n+3)) > 0; G, G' increasing on [0,1).

def _G_series(v, deriv=False):
    N = 40; tot = arb(0); c = arb(1); vp = arb(1)
    for n in range(N + 1):
        cn = 2 * c / (2 * n + 3)
        if deriv:
            if n >= 1: tot += n * cn * vp; vp *= v
        else:
            tot += cn * vp; vp *= v
        c = c * (2 * n + 1) / (2 * n + 2)
    a = abs(v).upper()
    tail = (arb(N + 2) * a ** (N + 1) / (1 - a) ** 2) if deriv else (a ** (N + 1) / (1 - a))
    return tot + arb(0, tail)

def _G_pt(v, deriv=False):
    if abs(v).upper() < 0.25:
        return _G_series(v, deriv)
    t = v.sqrt(); h = Hpt(t)
    if not deriv: return h / t
    return (Hd_pt(t) / t - h / (t * t)) / (2 * t)

def _G_iv(v, deriv=False):
    lo = max(arb(v.lower()), arb(0)) if v.lower() > 0 else arb(0)
    hi = arb(v.upper())
    if not hi < 1: return None
    return _G_pt(lo, deriv).union(_G_pt(hi, deriv))

def _pow32(x):
    """x^{3/2} for a real dual x >= 0 (ball may dip below 0 by rounding): enclosure + derivative 1.5 sqrt(x)."""
    xv = x.v.real
    lo = arb(xv.lower()) if xv.lower() > 0 else arb(0)
    hi = arb(xv.upper())
    val = (lo * lo.sqrt()).union(hi * hi.sqrt())
    der = (1.5 * lo.sqrt()).union(1.5 * hi.sqrt())
    return D(acb(val), [acb(der * g.real) for g in x.g])

def edge_int_smooth(P, Q, k):
    d2 = ((Q - P) * (Q - P).conj()).re()
    v = k * k * d2 / 4
    G = _G_iv(v.v.real); Gd = _G_iv(v.v.real, True)
    if G is None or Gd is None: return None
    Gdual = D(acb(G), [acb(Gd * g.real) for g in v.g])
    return (P.conj() * Q).im() / 2 + k / 8 * _pow32(d2) * Gdual

# ---- wall length with derivatives (used by hpen.py) -------------------------------------------
# Euclidean length of the arc of curvature k on a chord of length d: d * S(u), u = k d / 2,
# S(u) = asin(u)/u = sum b_n u^{2n}, b_n = binom(2n,n) / (4^n (2n+1)) > 0; S, S' monotone in |u|.

def _S_pt(u, deriv=False):
    a = abs(u)
    if a.upper() < 0.25:
        N = 30; tot = arb(0); c = arb(1); u2 = u * u; up = arb(1) if not deriv else u
        for n in range(N + 1):
            bn = c / (2 * n + 1)
            if deriv:
                if n >= 1: tot += 2 * n * bn * up; up *= u2
            else:
                tot += bn * up; up *= u2
            c = c * (2 * n + 1) / (2 * n + 2)
        au = a.upper()
        tail = (arb(2 * N + 4) * au ** (2 * N + 3) / (1 - au * au) ** 2) if deriv else (au ** (2 * N + 2) / (1 - au * au))
        return tot + arb(0, tail)
    if not deriv: return u.asin() / u
    return (1 / (1 - u * u).sqrt() - u.asin() / u) / u

def _S_iv(u, deriv=False):
    """S is even and increasing in |u|; S' is odd and increasing on (-1, 1)."""
    lo, hi = arb(u.lower()), arb(u.upper())
    if not (abs(lo) < 1 and abs(hi) < 1): return None
    if deriv:
        return _S_pt(lo, True).union(_S_pt(hi, True))
    m = max(abs(lo).upper(), abs(hi).upper())
    mn = arb(0) if (u.lower() <= 0 <= u.upper()) else arb(min(abs(lo).lower(), abs(hi).lower()))
    return _S_pt(mn).union(_S_pt(arb(m)))

def arc_len_ad(P, Q, k):
    d2 = ((Q - P) * (Q - P).conj()).re()
    if not d2.v.real > 0: return None
    d = sqrt_r(d2)
    u = k * d / 2
    S = _S_iv(u.v.real); Sd = _S_iv(u.v.real, True)
    if S is None or Sd is None: return None
    return d * D(acb(S), [acb(Sd * g.real) for g in u.g])

def length_ad(s, px, py):
    """Total wall length with gradient enclosure over the box (None if the central chord can vanish)."""
    S = D(acb(s), [acb(1), acb(0), acb(0)])
    P = D(acb(px), [acb(0), acb(1), acb(0)]) + D(acb(0, py), [acb(0), acb(0), acb(0, 1)])
    w120 = _c(cexp_i(2 * arb.pi() / 3)); w60 = _c(cexp_i(arb.pi() / 3))
    J1c, J2c = -S, S
    q1c = Mx(w120, J1c); q2c = Mx(w120.conj(), J1c); q3c = Mx(w60, J2c); q4c = Mx(w60.conj(), J2c)
    f1 = dirfac(J1c, P); f2 = dirfac(J2c, P)
    J1 = Mp(J1c, P); J2 = Mp(J2c, P)
    t0 = f1; t1 = f1 * w120; t2 = f1 * w120.conj(); t3 = f2 * w60; t4 = f2 * w60.conj()
    q1, q2, q3, q4 = [Mp(q, P) for q in (q1c, q2c, q3c, q4c)]
    L = None
    for (A, t, B) in ((J1, t0, J2), (J1, t1, q1), (J1, t2, q2), (J2, t3, q3), (J2, t4, q4)):
        e = arc_len_ad(A, B, curv(A, t))
        if e is None: return None
        L = e if L is None else L + e
    return L
