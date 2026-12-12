"""Referee's own checks of the constants and the calibration geometry in the four-region v2."""
from mpmath import mp, mpf, pi, sqrt, sin, cos, asin, quad
import random, math
mp.dps = 40
t0 = pi/12; c = 1/sqrt(2); s = sin(t0)
K = 1 + (t0 - s*cos(t0))/s**2; u = 1/(2*sqrt(K)); R = u/s; a = mpf(1)/2 - u
P0 = pi*R/3 + 2*sqrt(2)*a; k = sqrt(1 + pi/3 - sqrt(3))
print("k =", mp.nstr(k, 20), " paper 0.5613793")
print("P0 - (sqrt2 + k) =", mp.nstr(P0 - sqrt(2) - k, 5))
print("R*k - 1 =", mp.nstr(R*k - 1, 5))
print("cos t0 - sin t0 - c =", mp.nstr(cos(t0) - s - c, 5))
f = lambda y: sqrt(1 - y**2) - c
quarter = 2*quad(f, [0, s]) - s**2
print("|W| by quadrature formula =", mp.nstr(4*quarter, 20), " k^2 =", mp.nstr(k**2, 20))
print("theta0 - c*sigma =", mp.nstr(t0 - c*s, 20), " quarter =", mp.nstr(quarter, 20))
print("2 sqrt2 sin(pi/12) - (sqrt3-1) =", mp.nstr(2*sqrt(2)*s - (sqrt(3)-1), 5))
r = sqrt(mpf('0.25') - mpf('0.13835')); print("sqrt(0.11165) =", mp.nstr(r, 10), " k/(1/2+that) =", mp.nstr(k/(mpf(1)/2 + r), 10), " paper 0.6730 < 0.674")
# |W| by Monte Carlo-free grid count (independent of the boundary description)
cs = float(c); N = 4000; cnt = 0
for i in range(N):
    x = -0.5 + (i + 0.5)/N
    for j in range(N):
        y = -0.5 + (j + 0.5)/N
        if (x-cs)**2+y*y<=1 and (x+cs)**2+y*y<=1 and x*x+(y-cs)**2<=1 and x*x+(y+cs)**2<=1: cnt += 1
print("|W| by grid count =", cnt/N**2)
# support function of W + z <= 1 for z in {+-c e1, +-c e2}: sample boundary of W densely
pts = []
for i in range(4000):
    th = 2*math.pi*i/4000
    lo_, hi_ = 0.0, 1.0
    for _ in range(60):
        m = (lo_+hi_)/2; x, y = m*math.cos(th), m*math.sin(th)
        if (x-cs)**2+y*y<=1 and (x+cs)**2+y*y<=1 and x*x+(y-cs)**2<=1 and x*x+(y+cs)**2<=1: lo_ = m
        else: hi_ = m
    pts.append((lo_*math.cos(th), lo_*math.sin(th)))
worst = max(math.hypot(px+zx, py+zy) for (px, py) in pts for (zx, zy) in [(cs,0),(-cs,0),(0,cs),(0,-cs)])
print("max |w + z| over W, all four z (must be <= 1):", worst)
