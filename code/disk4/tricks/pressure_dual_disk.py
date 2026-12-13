"""NEGATIVE-result check for code/disk4/tricks/PRESSURE_DUAL.md: a constant-pressure (Lagrangian) lower bound
G = L - p (a_end1 + a_end2) >= G(x*) fails on the H family e^{i alpha} M_b(H_s) of papers/disk4.tex, because G has a
local MAXIMUM at x* in (s,u,v).  Floating point, numpy+scipy.  Geometry copied from code/disk4/v2/hgeo.py (floats)."""
import numpy as np
from scipy.optimize import brentq
PI = np.pi
def hh(x): return x/6 if abs(x) < 1e-3 else (x-np.sin(x)*np.cos(x))/(4*np.sin(x)**2)
def gg(x): return 1.0 if abs(x) < 1e-9 else x/np.sin(x)
def gamma(s): return np.arctan((np.sqrt(3)/2)/(.5+s))-np.arctan(s*np.sqrt(3)/2/(1+s/2))
def theta(c, sn, t, u, v): return t-2*np.arctan2(v*c-u*sn, 1-u*c-v*sn)
def mob(w, u, v):
    nr, ni = w-u, -v; dr, di = 1-u*w, v*w; den = dr*dr+di*di
    return ((nr*dr+ni*di)/den, (ni*dr-nr*di)/den)
def geod(z1, z2):
    re = 1-(z1[0]*z2[0]+z1[1]*z2[1]); im = -(z1[0]*z2[1]-z1[1]*z2[0])
    be = -np.arctan2(im, re); c2 = (z2[0]-z1[0])**2+(z2[1]-z1[1])**2
    return (z1[0]*z2[1]-z1[1]*z2[0])/2-c2*hh(be), c2, be
def fam(s, u, v):
    g = gamma(s); cg, sg = np.cos(g), np.sin(g)
    th1 = theta(cg, sg, g, u, v); th2 = theta(-cg, sg, -g+PI, u, v)
    th3 = theta(-cg, -sg, g+PI, u, v); th4 = theta(cg, -sg, -g+2*PI, u, v); th0 = th4-2*PI
    W = [(np.cos(t), np.sin(t)) for t in (th1, th2, th3, th4)]
    Jp = mob(s, u, v); Jm = mob(-s, u, v); G = {}; legs = 0
    for n, a, b in [('1p', W[0], Jp), ('p4', Jp, W[3]), ('2m', W[1], Jm), ('m3', Jm, W[2])]:
        gr, c2, be = geod(a, b); G[n] = gr; legs += np.sqrt(c2)*gg(be)
    gr, c2, be = geod(Jm, Jp); G['mp'] = gr
    br2 = u*u-v*v; bi2 = -2*u*v; m2 = (1-br2*s*s)**2+(bi2*s*s)**2
    cen = 2*s*(1-u*u-v*v)/np.sqrt(m2)*gg(be)
    aR = (th1-th0)/2+G['1p']+G['p4']; aT = (th2-th1)/2+G['2m']+G['mp']-G['1p']
    aL = (th3-th2)/2-G['m3']-G['2m']; aB = (th4-th3)/2-G['p4']-G['mp']+G['m3']
    return np.array([aR, aT, aL, aB]), legs+cen
s_star = brentq(lambda s: fam(s, 0, 0)[0][0]-PI/4, .05, .3, xtol=1e-15)
a0, Ls = fam(s_star, 0, 0)
print(f"s*={s_star:.15f}  L*={Ls:.15f}  areas-pi/4 max={np.abs(a0-PI/4).max():.1e}")
Lg = lambda x: fam(*x)[1]; Ae = lambda x: (lambda a: a[0]+a[2])(fam(*x)[0])
h = 1e-5; x0 = np.array([s_star, 2e-3, 2e-3])
grad = lambda f, x: np.array([(f(x+h*e)-f(x-h*e))/(2*h) for e in np.eye(3)])
print("pressure from stationarity (dL/da_ends along s):", (grad(Lg, x0)/grad(Ae, x0))[0], " (paper: 0.21452126)")
p = 0.21452126; Gf = lambda x: Lg(x)-p*Ae(x); Gs = Ls-p*(a0[0]+a0[2])
def hess(f, x, h=2e-3):
    H = np.zeros((3, 3))
    for i in range(3):
        for j in range(3):
            ei, ej = np.eye(3)[i]*h, np.eye(3)[j]*h
            H[i, j] = (f(x+ei+ej)-f(x+ei-ej)-f(x-ei+ej)+f(x-ei-ej))/(4*h*h)
    return H
print("eigenvalues of Hess_{(s,u,v)} G at x*:", np.linalg.eigvalsh(hess(Gf, np.array([s_star, .01, .01]))), "(all negative: local MAX)")
rng = np.random.default_rng(0); best = (1e9, None)
for _ in range(80000):
    s = rng.uniform(0, .6); r = np.sqrt(rng.uniform(0, .5)); ph = rng.uniform(0, PI/2)
    x = np.array([s, r*np.cos(ph), r*np.sin(ph)])
    a, L = fam(*x)
    if np.all((a > .64) & (a < .93)):
        d = Gf(x)-Gs
        if d < best[0]: best = (d, x, a, L)
d, x, a, L = best
print(f"in the area window [0.64,0.93]: min G-G* = {d:.4f} at (s,u,v)={x.round(4)}, areas={a.round(3)}, L-L*={L-Ls:+.4f}, Delta={np.abs(a-PI/4).sum()/2:.3f}")
print("so L - p*(a_ends - pi/2) < L* is possible; only the penalty mu*Delta (mu=2.2) restores F >= L*.")
