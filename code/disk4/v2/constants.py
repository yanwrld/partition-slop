"""Certificate: the equal-area H partition H_{s*} and its wall length L* (v2).

At b = 0 the right end region has area f(s); by symmetry the four areas are
f, pi/2 - f, f, pi/2 - f, so H_s has equal areas iff f(s) = pi/4.  We bracket a
sign change of f(s) - pi/4 by bisection with rigorous sign decisions and
enclose the wall length over the bracket.  Prints the enclosures.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ia
ia.set_prec(160)
from ad import P
from hgeo import hfamily
from mpmath import mpf

def f(s):
    A, L, th = hfamily(s, ia.ZERO, ia.ZERO, P)
    return A[0] - ia.PI / 4, L, A

def certify():
    lo, hi = mpf('0.1'), mpf('0.15')
    assert f(ia.I(lo))[0].a > 0 and f(ia.I(hi))[0].b < 0
    for _ in range(150):
        m = (lo + hi) / 2
        v = f(ia.I(m))[0]
        if v.a > 0: lo = m
        elif v.b < 0: hi = m
        else: break
    S = ia.I(lo, hi)
    _, L, A = f(S)
    return S, L, A

if __name__ == '__main__':
    S, L, A = certify()
    print('f(s) - pi/4 changes sign on S, so H_s has four equal areas for some s in S:')
    print('  S  =', S, ' width %.1e' % float(ia.width(S)))
    print('  L* in', L, ' width %.1e' % float(ia.width(L)))
    print('  paper: s* = 0.12201015667671759164..., L* = 3.94570296726718571384...')
    ok_s = S.a <= ia.I('0.12201015667671759165').a and S.b >= ia.I('0.12201015667671759164').b
    ok_L = L.a >= ia.I('3.94570296726718571384').a and L.b <= ia.I('3.94570296726718571385').b
    print('  digits agree with the paper:', ok_s and ok_L)
    print('  L* <', ia.I('3.9457029672671858'), ':', L.b < ia.I('3.9457029672671858').a)
