"""Numerical checks for the pressure-duality route to Lemma 7.1 and the main case of Theorem 9.1
(square into 3). See PRESSURE_DUAL.md. Plain floating point: these are NUMERICAL checks, not a proof.
Run: python3 pressure_dual.py   (needs only the standard library)."""
import math, random

L = 2/3 + math.pi/6 + math.sqrt(3)/4          # L_3
Y0 = L - 1                                    # Phi >= 1 + y, so only y <= Y0 matters
Fm = lambda t: 0.5*(math.asin(t) + t*math.sqrt(1 - t*t))   # F_min(t) = int_0^t sqrt(1-s^2) ds

def pressures(x):                             # x in (0, 1/2]
    return 2 - 2*x, 1/(2*(1 - x))

def G(x, y, p1, p2):
    q = p1 - p2
    stem = y if abs(q) < 1e-15 else Fm(abs(q)*y)/abs(q)
    return Fm(p1*x)/p1 + Fm(p2*(1 - x))/p2 + stem + (p1 + p2)/3 - (p1*x + p2*(1 - x))*y

def h(t): return (t - math.sin(t)*math.cos(t))/math.sin(t)**2
def phi(c, A):
    A = abs(A)
    if c <= 0: return 2*math.sqrt(math.pi*A)
    k = 4*A/c**2
    if k < 1e-12: return c + 6*A*A/c**3
    lo, hi = 1e-12, math.pi - 1e-12
    for _ in range(80):
        m = (lo + hi)/2
        lo, hi = (m, hi) if h(m) < k else (lo, m)
    t = (lo + hi)/2
    return c*t/math.sin(t)
def Phi(x, y, b):
    return phi(x, (1/3 - x*y - b)/2) + phi(1 - x, (1/3 - (1 - x)*y + b)/2) + phi(y, b/2)

N = 100000
r0 = r1 = 1e9; fail_len = 1e9; mono = True; prev = None
for k in range(1, N):
    x = 0.5*k/N; p1, p2 = pressures(x); q = p1 - p2
    assert 0 <= p1*x <= 1 and 0 <= p2*(1 - x) <= 1 and 0 <= q*Y0 <= 1
    g0, g1 = G(x, 0, p1, p2) - L, G(x, Y0, p1, p2) - L
    r0 = min(r0, g0/(0.5 - x)**2); r1 = min(r1, g1/(0.5 - x)**2)
    if prev and (g0 > prev[0] + 1e-15 or g1 > prev[1] + 1e-15): mono = False
    prev = (g0, g1)
    fail_len = min(fail_len, (math.pi - math.asin(p1*x))/p1 + (1 - x),
                   (math.pi - math.asin(p2*(1 - x)))/p2 + x,
                   (math.pi - math.asin(q*Y0))/q + 1)
print(f"min (G(x,0)-L)/(x-1/2)^2  = {r0:.5f}")
print(f"min (G(x,Y0)-L)/(x-1/2)^2 = {r1:.5f}")
print(f"both decreasing in x on (0,1/2): {mono}")
print(f"smallest L in a 'bracket fails' case: {fail_len:.4f} > L = {L:.4f}")
print(f"max pressure {max(pressures(1e-9)):.3f} <= 2.8 (Theorem 9.1 penalty)")

random.seed(3); viol = 0
for _ in range(100000):
    x = random.uniform(0.001, 0.5); y = random.uniform(0, Y0); b = random.uniform(-1.2, 1.2)
    if Phi(x, y, b) < G(x, y, *pressures(x)) - 1e-9: viol += 1
print(f"random points with Phi < G: {viol} of 100000")
