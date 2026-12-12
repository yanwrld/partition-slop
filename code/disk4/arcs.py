"""Boundary-arc angles of the image configuration in closed form.
Image of e^{i a} under M_p(w) = (w-p)/(1-conj(p) w) has angle a + 2 arg(1 - p e^{-i a}) (no branch issue:
Re(1 - p e^{-ia}) >= 1 - |p| > 0).  Canonical ideal points: q3 = e^{i g}, q1 = e^{i(pi-g)}, q2 = e^{i(pi+g)},
q4 = e^{-i g}, with g = gamma(s) = arg(e^{i pi/3} + s) - arg(1 + s e^{i pi/3})."""
from flint import arb

def argw(px, py, a):
    """arg(1 - p e^{-ia}), p = px + i py; real part > 0 for |p|<1."""
    c, s = a.cos(), a.sin()
    # p e^{-ia} = (px + i py)(c - i s) = (px c + py s) + i(py c - px s)
    re = 1 - (px * c + py * s)
    im = -(py * c - px * s)
    return arb.atan(im / re)

def gamma(s):
    c, sn = (arb.pi() / 3).cos(), (arb.pi() / 3).sin()
    return arb.atan(sn / (c + s)) - arb.atan(s * sn / (1 + s * c))

def image_arcs(s, px, py):
    """Return the image arc angles (A, B, C, D)."""
    g = gamma(s); pi = arb.pi()
    pts = {'q3': g, 'q1': pi - g, 'q2': pi + g, 'q4': -g}
    phi = {k: v + 2 * argw(px, py, v) for k, v in pts.items()}
    A = phi['q2'] - phi['q1']
    B = phi['q3'] - phi['q4']
    C = phi['q1'] - phi['q3']
    D = 2 * pi - A - B - C
    return A, B, C, D
