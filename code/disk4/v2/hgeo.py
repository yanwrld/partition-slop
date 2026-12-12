"""Geometry of the H family e^{i alpha} M_b(H_s) (v2, independent).

Formulas (all derived in the paper, Section 3):
  * leg endpoint of H_s: P = (w + s)/(1 + s w), w = e^{i pi/3}; its angle is
    g = gamma(s) = atan((sqrt3/2)/(1/2 + s)) - atan((sqrt3/2) s/(1 + s/2)).
  * M_b(w) = (w - b)/(1 - conj(b) w); the image of e^{it} is e^{i Theta(t)},
    Theta(t) = t - 2 atan((v cos t - u sin t)/(1 - u cos t - v sin t)), b = u + iv.
  * geodesic from z1 to z2: beta = -arg(1 - conj(z1) z2), c = |z2 - z1|,
    length c * beta/sin(beta), Green term Im(conj(z1) z2)/2 - c^2 hh(beta).
  * arc of the unit circle of angle Delta (counterclockwise): Green term Delta/2.
Region order: R (end, arc around angle 0), T (middle, top), Lf (end), Bo (middle).
"""
import ia
SQ3H = ia.sqrt(ia.I(3)) / 2

def cmul(a, b):  # complex numbers as (re, im)
    return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])

def geod(z1, z2, F):
    """(Green term, length^2 factor) pieces of the geodesic z1 -> z2."""
    re_w = 1 - (z1[0]*z2[0] + z1[1]*z2[1])          # Re(1 - conj(z1) z2)
    im_w = -(z1[0]*z2[1] - z1[1]*z2[0])             # Im(1 - conj(z1) z2)
    beta = -F.atan(im_w / re_w)                      # Re w > 0 inside the disk
    dx = z2[0] - z1[0]; dy = z2[1] - z1[1]
    c2 = F.sq(dx) + F.sq(dy)
    green = (z1[0]*z2[1] - z1[1]*z2[0]) / 2 - c2 * F.hh(beta)
    return green, c2, beta

def mobius_real(w, u, v):
    """M_b(w) for real w, b = u + iv."""
    nr, ni = w - u, -v
    dr, di = 1 - u*w, v*w
    den = dr*dr + di*di
    return ((nr*dr + ni*di) / den, (ni*dr - nr*di) / den)

def gamma(s, F):
    # (mpmath intervals must not stand left of an AD number, so constants go right)
    return F.atan(1 / (s + ia.I(1)/2) * SQ3H) - F.atan(s * SQ3H / (1 + s/2))

def theta(t_cos, t_sin, t, u, v, F):
    return t - 2 * F.atan((v*t_cos - u*t_sin) / (1 - u*t_cos - v*t_sin))

def hfamily(s, u, v, F):
    """Areas (R, T, Lf, Bo), total wall length, and arc angles for M_b(H_s)."""
    g = gamma(s, F)
    cg, sg = F.cos(g), F.sin(g)
    PI = ia.PI
    # parameter angles of the four leg endpoints: g, pi-g, pi+g, 2pi-g
    th1 = theta(cg, sg, g, u, v, F)
    th2 = theta(-cg, sg, -g + PI, u, v, F)
    th3 = theta(-cg, -sg, g + PI, u, v, F)
    th4 = theta(cg, -sg, -g + 2*PI, u, v, F)
    th0 = th4 - 2*PI                                  # angle of the point at -g
    W = [(F.cos(t), F.sin(t)) for t in (th1, th2, th3, th4)]
    Jp = mobius_real(s, u, v); Jm = mobius_real(-s, u, v)
    G = {}
    legs = 0
    for name, a, b in [('1p', W[0], Jp), ('p4', Jp, W[3]), ('2m', W[1], Jm), ('m3', Jm, W[2])]:
        gr, c2, be = geod(a, b, F)
        G[name] = gr
        legs = legs + F.sqrt(c2) * F.gg(be)
    gr, c2, be = geod(Jm, Jp, F)          # central wall J- -> J+
    G['mp'] = gr
    # central length: |J+ - J-| = 2 s (1-|b|^2)/|1 - conj(b)^2 s^2|, no root of a small number
    br2 = u*u - v*v; bi2 = -2*u*v                     # conj(b)^2 = (u - iv)^2
    m2 = F.sq(1 - br2*s*s) + F.sq(bi2*s*s)
    cen = 2*s*(1 - u*u - v*v) / F.sqrt(m2) * F.gg(be)
    aR = (th1 - th0)/2 + G['1p'] + G['p4']
    # T boundary: arc W1->W2, then W2->Jm, Jm->Jp, Jp->W1 (and similarly for the others)
    aT = (th2 - th1)/2 + G['2m'] + G['mp'] - G['1p']
    aL = (th3 - th2)/2 - G['m3'] - G['2m']
    aB = (th4 - th3)/2 - G['p4'] - G['mp'] + G['m3']
    return (aR, aT, aL, aB), legs + cen, (th1 - th0, th2 - th1, th3 - th2, th4 - th3)
