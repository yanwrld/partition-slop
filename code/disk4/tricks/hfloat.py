"""Fast float version of the H family geometry (mirrors v2/hgeo.py). x=(s,u,v) -> areas (R,T,Lf,Bo), L."""
import numpy as np
from numpy import pi, arctan, cos, sin, sqrt
SQ3H = sqrt(3)/2
LSTAR = 3.94570296726718571384
SSTAR = 0.12201015667671759164
Q = pi/4; MU = 2.2; W1, W2 = 0.64, 0.93
def hh(b):
    b = np.asarray(b, float)
    x = 2*b
    num_s = x**3/6 - x**5/120 + x**7/5040 - x**9/362880 + x**11/39916800 - x**13/6227020800 + x**15/1307674368000
    small = np.abs(b) < 0.1
    bb = np.where(small, 1.0, b)
    ex = (2*bb-np.sin(2*bb))/(8*np.sin(bb)**2)
    bs = np.where(small, b, 1.0)
    sm = num_s/(8*np.where(small, np.sin(b), 1.0)**2+1e-300)
    return np.where(small, sm, ex)
def gg(b):
    b = np.asarray(b, float)
    return np.where(np.abs(b) < 1e-8, 1.0, b/np.where(np.abs(b)<1e-8,1,np.sin(b)))
def geod(z1, z2):
    re_w = 1-(z1[0]*z2[0]+z1[1]*z2[1]); im_w = -(z1[0]*z2[1]-z1[1]*z2[0])
    beta = -arctan(im_w/re_w)
    c2 = (z2[0]-z1[0])**2+(z2[1]-z1[1])**2
    return (z1[0]*z2[1]-z1[1]*z2[0])/2 - c2*hh(beta), c2, beta
def mob(w, u, v):
    nr, ni = w-u, -v; dr, di = 1-u*w, v*w; den = dr*dr+di*di
    return ((nr*dr+ni*di)/den, (ni*dr-nr*di)/den)
def gamma(s):
    return arctan(SQ3H/(s+.5)) - arctan(s*SQ3H/(1+s/2))
def theta(c, sn, t, u, v):
    return t - 2*arctan((v*c-u*sn)/(1-u*c-v*sn))
def H(s, u, v):
    g = gamma(s); cg, sg = cos(g), sin(g)
    th1 = theta(cg, sg, g, u, v); th2 = theta(-cg, sg, pi-g, u, v)
    th3 = theta(-cg, -sg, g+pi, u, v); th4 = theta(cg, -sg, 2*pi-g, u, v)
    th0 = th4-2*pi
    W = [(cos(t), sin(t)) for t in (th1, th2, th3, th4)]
    Jp = mob(s, u, v); Jm = mob(-s, u, v)
    G = {}; legs = 0
    for n, a, b in [('1p', W[0], Jp), ('p4', Jp, W[3]), ('2m', W[1], Jm), ('m3', Jm, W[2])]:
        gr, c2, be = geod(a, b); G[n] = gr; legs = legs + sqrt(c2)*gg(be)
    gr, c2, be = geod(Jm, Jp); G['mp'] = gr
    br2 = u*u-v*v; bi2 = -2*u*v
    m2 = (1-br2*s*s)**2+(bi2*s*s)**2
    cen = 2*s*(1-u*u-v*v)/sqrt(m2)*gg(be)
    aR = (th1-th0)/2+G['1p']+G['p4']; aT = (th2-th1)/2+G['2m']+G['mp']-G['1p']
    aL = (th3-th2)/2-G['m3']-G['2m']; aB = (th4-th3)/2-G['p4']-G['mp']+G['m3']
    return np.array([aR, aT, aL, aB]), legs+cen
def Fval(s, u, v):
    a, L = H(s, u, v)
    return L + MU*0.5*np.sum(np.abs(a-Q), axis=0), L, a
if __name__ == '__main__':
    a, L = H(SSTAR, 0., 0.)
    print(a, pi/4, L, LSTAR)
