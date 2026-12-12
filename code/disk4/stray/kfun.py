"""K(theta, a): least relative perimeter of a set of area a in the unit disk whose trace on the circle has
length at most theta (float version, for exploration)."""
import numpy as np
from scipy.optimize import brentq
def seg(th):  # area of unit-disk segment cut by chord with central angle th
    return (th - np.sin(th)) / 2
def arc_len_area(c, D):
    """circular arc on chord c enclosing signed area D (D>0) between chord and arc: return length (any size)"""
    if D <= 0: return c
    # central angle psi in (0, 2pi): area = rho^2 (psi - sin psi)/2, rho = c/(2 sin(psi/2))
    f = lambda psi: (c / (2 * np.sin(psi / 2)))**2 * (psi - np.sin(psi)) / 2 - D
    hi = 2*np.pi - 1e-12
    if f(hi) < 0: return 2*np.sqrt(np.pi*D)
    psi = brentq(f, 1e-12, hi)
    return c / (2 * np.sin(psi / 2)) * psi
def capI(a):
    """relative isoperimetric profile I(a), a<=pi/2: arc orthogonal to circle; returns (length, trace angle)"""
    # orthogonal circle center at distance sqrt(1+r^2), radius r; trace angle 2*atan(r)
    def area(r):
        al = np.arctan(r); return al + (np.pi/2 - al) * r * r - r
    if a > np.pi/2: L, th = capI(np.pi - a); return L, 2*np.pi - th
    r = brentq(lambda r: area(r) - a, 1e-12, 1e8)
    return 2 * r * np.arctan(1 / r), 2 * np.arctan(r)
def K(th, a):
    if a <= 0: return 0.0
    if th <= 1e-14: return 2 * np.sqrt(np.pi * a)
    L, thc = capI(a)
    if th >= thc: return L
    c = 2 * np.sin(th / 2); s = seg(th)
    if a >= s:
        return arc_len_area(c, a - s)
    else:  # curve bulging toward the trace arc, inside the segment: arc with area s - a on the arc's side
        return arc_len_area(c, s - a)  # minor arc, area between chord and arc = s - a (stays inside segment)
if __name__ == '__main__':
    Lstar = 3.9457029672671857
    print('I(pi/4)', capI(np.pi/4))
    print('4K(pi/2,pi/4)/2 =', 2*K(np.pi/2, np.pi/4), ' L* =', Lstar)

def Kx(th, a):
    """exact-trace bound: set of area a whose trace on the circle has measure exactly th (Dido + signed isoperimetry)"""
    if a <= 0 and th <= 0: return 0.0
    if th <= 1e-14: return 2 * np.sqrt(np.pi * max(a, 0))
    if th >= 2*np.pi - 1e-14: return 2*np.sqrt(np.pi*max(np.pi - a, 0))
    c = 2 * np.sin(th / 2); D = a - seg(th)
    return arc_len_area(c, abs(D))
