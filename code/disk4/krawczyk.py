"""Krawczyk test: the area map F(s,px,py) = (area A, area B, area C) - pi/4 has exactly one zero in
N = [s*-d, s*+d] x [-d, d]^2 (Krawczyk 1969; Moore 1977: K(N) inside int(N) => unique zero in N)."""
import sys
import numpy as np
from flint import arb, acb
from hgeom import areas
from hgeom_ad import areas_ad

def run(d):
    d = arb(d)
    ss = arb('0.12201015667671759164')
    X = [ss + arb(0, d.mid()), arb(0, d.mid()), arb(0, d.mid())]
    m = [arb(x.mid()) for x in X]
    Fm = [a - arb.pi() / 4 for a in areas(m[0], acb(m[1], m[2]))[:3]]
    F, _ = areas_ad(*X)
    JX = [[F[i].g[j].real for j in range(3)] for i in range(3)]
    Jm_f = np.array([[float(JX[i][j].mid()) for j in range(3)] for i in range(3)])
    Y = np.linalg.inv(Jm_f)
    Y = [[arb(float(Y[i][j])) for j in range(3)] for i in range(3)]
    K = []
    for i in range(3):
        v = m[i] - sum(Y[i][k] * Fm[k] for k in range(3))
        for j in range(3):
            Mij = (1 if i == j else 0) - sum(Y[i][k] * JX[k][j] for k in range(3))
            v += Mij * (X[j] - m[j])
        K.append(v)
    inside = all(K[i].lower() > X[i].lower() and K[i].upper() < X[i].upper() for i in range(3))
    for i in range(3): print(i, 'X', X[i], 'K', K[i])
    print('Krawczyk inside:', inside)
    return inside



def run_sub(d, n):
    """Same test, with the Jacobian enclosure over N taken as the hull of enclosures over n^3 sub-boxes."""
    d = arb(d); dd = float(d.mid())
    ss = arb('0.12201015667671759164')
    X = [ss + arb(0, dd), arb(0, dd), arb(0, dd)]
    m = [arb(x.mid()) for x in X]
    Fm = [a - arb.pi() / 4 for a in areas(m[0], acb(m[1], m[2]))[:3]]
    lo = [arb(x.lower()) for x in X]; hi = [arb(x.upper()) for x in X]
    JX = None
    for a in range(n):
        for b in range(n):
            for c in range(n):
                idx = (a, b, c)
                sub = []
                for t in range(3):
                    # exact tiling of [lo, hi]: endpoints are arb balls, sub-box = hull of its two endpoint balls
                    l = lo[t] + (hi[t] - lo[t]) * idx[t] / n
                    h = lo[t] + (hi[t] - lo[t]) * (idx[t] + 1) / n
                    sub.append(l.union(h))
                F, _ = areas_ad(*sub)
                J = [[F[i].g[j].real for j in range(3)] for i in range(3)]
                JX = J if JX is None else [[JX[i][j].union(J[i][j]) for j in range(3)] for i in range(3)]
    Jm_f = np.array([[float(JX[i][j].mid()) for j in range(3)] for i in range(3)])
    Yf = np.linalg.inv(Jm_f)
    Y = [[arb(float(Yf[i][j])) for j in range(3)] for i in range(3)]
    K = []
    for i in range(3):
        v = m[i] - sum(Y[i][k] * Fm[k] for k in range(3))
        for j in range(3):
            Mij = (1 if i == j else 0) - sum(Y[i][k] * JX[k][j] for k in range(3))
            v += Mij * (X[j] - m[j])
        K.append(v)
    # the sub-box hull covers N only if sub-boxes cover N: they do (closed sub-boxes tile N)
    inside = all(K[i].lower() > X[i].lower() and K[i].upper() < X[i].upper() for i in range(3))
    for i in range(3): print(i, 'X', X[i], 'K', K[i])
    print(f'Krawczyk (d={dd}, {n}^3 sub-boxes) inside:', inside)
    return inside

if __name__ == '__main__':
    ok1 = run('0.002')
    ok2 = run_sub('0.01', 6)
    print('RESULT', ok1 and ok2)
