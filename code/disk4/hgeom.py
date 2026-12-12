"""Rigorous (arb/acb ball arithmetic, python-flint) evaluation of the four region areas of a
stationary 'H' partition of the unit disk.

A stationary H (two triple junctions, four walls to the circle, regions connected) has all five
edges on Poincare-disk geodesics (see doc, Lemma H1).  Every such configuration is the image of
the canonical symmetric tree H_s (junctions at -s and +s on the real axis) under a Moebius
automorphism of the disk, M(w) = e^{i a} (w - p)/(1 - conj(p) w); rotation does not change areas,
so the areas are functions of (s, p).

Region labels (canonical frame): A = end region at J1=-s, B = end region at J2=+s,
C = upper middle region, D = lower middle region.
"""
from flint import arb, acb


I = acb(0, 1)

def cexp_i(theta):          # e^{i theta}, theta arb
    return acb(theta.cos(), theta.sin())

def Mx(w, x):               # Moebius map sending 0 -> x
    return (w + x) / (1 + x.conjugate() * w)

def Mp(w, p):               # Moebius map sending p -> 0
    return (w - p) / (1 - p.conjugate() * w)

def dirfac(w, p):           # unit complex number = arg of Mp'(w)
    z = (1 - p.conjugate() * w)
    zc = z.conjugate()
    return zc * zc / (z * zc).real

def Hpt(u):
    """H(u) = (asin u - u sqrt(1-u^2))/u^2 for an arb ball u with |u|<1 (rigorous enclosure)."""
    a = abs(u)
    if a.upper() < 0.25:
        # power series H(u) = sum c_n u^{2n+1}, c_n = 2 binom(2n,n) / (4^n (2n+3)), 0<c_n<=1
        N = 30
        s = arb(0); term_coef = arb(1)  # binom(2n,n)/4^n
        u2 = u * u; up = u
        for n in range(N + 1):
            s += 2 * term_coef / (2 * n + 3) * up
            up *= u2
            term_coef = term_coef * (2 * n + 1) / (2 * n + 2)
        tail = a.upper() ** (2 * N + 3) / (1 - a.upper() ** 2)
        return s + arb(0, tail)
    return (u.asin() - u * (1 - u * u).sqrt()) / (u * u)

def Hiv(u):
    """Enclosure of H over the ball u, using that H is increasing on (-1,1)."""
    if not (abs(u).upper() < 1):
        return None
    lo = Hpt(arb(u.lower())); hi = Hpt(arb(u.upper()))
    return lo.union(hi)

def curv(P, t):             # curvature of the geodesic through P with unit tangent t
    n = I * t
    return 2 * (P.conjugate() * n).real / (1 - (P * P.conjugate()).real)

def edge_int(P, Q, k):
    """Green integral (1/2) int x dy - y dx along the circular arc of curvature k from P to Q."""
    d2 = ((Q - P) * (Q - P).conjugate()).real
    d = d2.sqrt()
    h = Hiv(k * d / 2)
    if h is None:
        return None
    return (P.conjugate() * Q).imag / 2 + d2 / 4 * h

def circ_int(Q1, Q2):
    """(1/2) * ccw angle from Q1 to Q2 on the unit circle (angle in (0, 2pi))."""
    z = Q1.conjugate() * Q2
    delta = arb.pi() + 2 * arb.atan2(-z.imag, 1 - z.real)
    return delta / 2

def config(s, p):
    """Return dict of junctions, tangents, ideal points of the image configuration."""
    s = acb(s)
    w120 = cexp_i(2 * arb.pi() / 3); w60 = cexp_i(arb.pi() / 3)
    J1c, J2c = -s, s
    q1c = Mx(w120, J1c); q2c = Mx(w120.conjugate(), J1c)
    q3c = Mx(w60, J2c); q4c = Mx(w60.conjugate(), J2c)
    f1 = dirfac(J1c, p); f2 = dirfac(J2c, p)
    J1 = Mp(J1c, p); J2 = Mp(J2c, p)
    t0 = f1                       # tangent of e0 at J1
    t1 = f1 * w120; t2 = f1 * w120.conjugate()
    t3 = f2 * w60; t4 = f2 * w60.conjugate()
    q = [Mp(q, p) for q in (q1c, q2c, q3c, q4c)]
    return J1, J2, (t0, t1, t2, t3, t4), q

def areas(s, p):
    J1, J2, (t0, t1, t2, t3, t4), (q1, q2, q3, q4) = config(s, p)
    k0, k1, k2 = curv(J1, t0), curv(J1, t1), curv(J1, t2)
    k3, k4 = curv(J2, t3), curv(J2, t4)
    E0 = edge_int(J1, J2, k0); E1 = edge_int(J1, q1, k1); E2 = edge_int(J1, q2, k2)
    E3 = edge_int(J2, q3, k3); E4 = edge_int(J2, q4, k4)
    if None in (E0, E1, E2, E3, E4):
        return None
    A = E1 + circ_int(q1, q2) - E2
    C = E0 + E3 + circ_int(q3, q1) - E1
    B = E4 + circ_int(q4, q3) - E3
    D = E2 + circ_int(q2, q4) - E4 - E0
    return A, B, C, D

def arc_len(P, Q, k):
    """Euclidean length of the arc of curvature k from P to Q: d * asin(u)/u, u = k d/2."""
    d = (((Q - P) * (Q - P).conjugate()).real).sqrt()
    u = k * d / 2
    if not (abs(u).upper() < 1):
        return None
    def S(v):  # asin(v)/v, even, increasing in |v|
        if abs(v).upper() < 0.25:
            N = 30; tot = arb(0); c = arb(1); v2 = v * v; vp = arb(1)
            for n in range(N + 1):
                tot += c / (2 * n + 1) * vp
                vp *= v2; c = c * (2 * n + 1) / (2 * n + 2)
            return tot + arb(0, abs(v).upper() ** (2 * N + 2) / (1 - abs(v).upper() ** 2))
        return v.asin() / v
    if u.lower() <= 0 <= u.upper():
        m = max(abs(arb(u.lower())).upper(), abs(arb(u.upper())).upper())
        r = S(arb(0)).union(S(arb(m)))
    else:
        r = S(arb(u.lower())).union(S(arb(u.upper())))
    return d * r

def length(s, p):
    J1, J2, (t0, t1, t2, t3, t4), (q1, q2, q3, q4) = config(s, p)
    L = arc_len(J1, J2, curv(J1, t0))
    for (P, t, Q) in ((J1, t1, q1), (J1, t2, q2), (J2, t3, q3), (J2, t4, q4)):
        L += arc_len(P, Q, curv(P, t))
    return L
