"""Certificate: every explicit inequality of the hand proofs (v2).

Each line checks one inequality between closed-form numbers, enclosed in
interval arithmetic.  The proofs that reduce the claims to these inequalities
are in the paper (Section 5 of the condensed paper); numbering follows the paper.
"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ia
ia.set_prec(120)
import cap
from constants import certify
from hgeo import gamma
from ad import P
ia.set_prec(120)   # constants.py (imported above) sets 160; fix the working precision explicitly here

LAM, MU, NU, T0 = ia.I('0.45'), ia.I('2.2'), ia.I('-1.4'), ia.I('0.065')
W1, W2 = ia.I('0.64'), ia.I('0.93')        # the area window [w1, w2]
pi = ia.PI; q = pi / 4
_, LSTAR, _ = certify()
OK = True
def check(name, val, rhs=ia.ZERO):
    """Prove val > rhs and print the margin."""
    global OK
    d = val - rhs
    good = d.a > 0
    OK &= good
    print('%-58s margin >= %.4f  %s' % (name, float(ia.lo(d)), 'ok' if good else 'FAIL'))
    return d

def Phi(t):
    if isinstance(t, int) and t == 0: return ia.ZERO
    return cap.Phi(t, LAM)
def Ifun(t): return cap.I(t)

print('Constants: L* in', LSTAR)
Pq = Phi(q)
B = 2 * LSTAR + 2 * pi * LAM - 4 * Pq
print('Phi(q) in', Pq, '\nB in', B)

print('\n-- Stray area (Proposition stray), lambda=0.45, mu=2.2, nu=-1.4, t0=0.065')
PhiPi = 2 * pi * LAM          # Phi(pi) = 2 pi lambda exactly
check('(S1) psi(0) = (mu-nu) q > Phi(q)', (MU - NU) * q, Pq)
check('(S2) psi(pi) = 2 pi lam + 3(mu+nu) q > Phi(q)', PhiPi + 3 * (MU + NU) * q, Pq)
check('(S3) (mu-nu)(q-t0) + 2 Phi(t0/2) - Phi(q) > B', (MU - NU) * (q - T0) + 2 * Phi(T0 / 2) - Pq, B)
check('(S4) (mu-nu)(q-2t0) + 2 Phi(t0) - Phi(q) > B', (MU - NU) * (q - 2 * T0) + 2 * Phi(T0) - Pq, B)
check('(S5) Phi(q-t0) + Phi(t0) - Phi(q) > B', Phi(q - T0) + Phi(T0) - Pq, B)
check('(S6) 3(mu+nu) q + Phi(pi-t0) + Phi(t0) - Phi(q) > B', 3 * (MU + NU) * q + Phi(pi - T0) + Phi(T0) - Pq, B)
check('(M)  I(t0)/(4 t0) > mu  (merge)', Ifun(T0) / (4 * T0), MU)

print('\n-- Area window (Lemma window): vertex enumeration')
def chi_at(m, n, k):
    """chi(a) at a = m q + n w1 + k w2 (integers), chi(a) = Phi(a) + mu|a-q| - Phi(q)."""
    a = m * q + n * W1 + k * W2
    if (m, n, k) == (0, 0, 0): return MU * q - Pq
    if (m, n, k) == (4, 0, 0): return PhiPi + 3 * MU * q - Pq
    if (m, n, k) == (1, 0, 0): return ia.ZERO
    return Phi(a) + MU * ia.absv(a - q) - Pq
def window_min(first_piece):
    """min of chi(a1)+...+chi(a4) over sum a_i = 4q with a1 in first_piece and the
    others each in [0,q] or [q,pi]: attained at a vertex, where at most one
    coordinate is not an endpoint of its piece.  Points are kept as exact
    integer combinations (m, n, k) of q, w1, w2."""
    ends = {'0q': [(0, 0, 0), (1, 0, 0)], 'qp': [(1, 0, 0), (4, 0, 0)]}
    first_ends = {'low': [(0, 0, 0), (0, 1, 0)], 'high': [(0, 0, 1), (4, 0, 0)]}[first_piece]
    num = lambda p: p[0] * q + p[1] * W1 + p[2] * W2
    def inside(p, piece):          # may p lie in the piece?  (conservative: keep if unsure)
        x = num(p)
        lo_, hi_ = {'0q': (ia.ZERO, q), 'qp': (q, pi), 'low': (ia.ZERO, W1), 'high': (W2, pi)}[piece]
        return not (x.b < lo_.a or x.a > hi_.b)
    best = None; arg = None; count = 0
    for pieces in itertools.product(['0q', 'qp'], repeat=3):
        allp = [first_piece] + list(pieces)
        for free in range(4):
            opts = [(first_ends if i == 0 else ends[allp[i]]) for i in range(4) if i != free]
            for choice in itertools.product(*opts):
                tot = (4 - sum(c[0] for c in choice), -sum(c[1] for c in choice), -sum(c[2] for c in choice))
                if not inside(tot, allp[free]): continue
                pts = list(choice); pts.insert(free, tot)
                count += 1
                val = sum((chi_at(*p) for p in pts), ia.ZERO)
                if best is None or val.a < best.a: best, arg = val, pts
    return best, arg, count
for piece, label in [('low', 'a1 in [0, w1]  (w1 = 0.64)'), ('high', 'a1 in [w2, pi] (w2 = 0.93)')]:
    v, arg, n = window_min(piece)
    check('(W) %s: min sum chi > B  (%d vertices)' % (label, n), v, B)
    print('     smallest at a = (m q + n w1 + k w2) for', arg)

print('\n-- Layouts (Proposition layouts), areas in [w1, w2]')
Iw = [Ifun(W1), Ifun(W2)]; Imin = ia.I(min(ia.lo(Iw[0]), ia.lo(Iw[1])))
I2 = [Ifun(2 * W1), Ifun(2 * W2)]; I2min = ia.I(min(ia.lo(I2[0]), ia.lo(I2[1])))
isl = lambda a: 2 * ia.sqrt(pi * a)
check('n<=2: 2 sqrt(pi w1)*2 + 2 min I  > 2 L*', 2 * isl(W1) + 2 * Imin, 2 * LSTAR)
check('star: 3 min I > L*', 3 * Imin, LSTAR)
check('path: 2 min I + min(I(2w1), I(2w2)) > L*', 2 * Imin + I2min, LSTAR)
check('Y plus chord: min I + (min I(2w) + 2 min I)/2 > L*', Imin + (I2min + 2 * Imin) / 2, LSTAR)
check('n=3: island chord slope (2sqrt(pi q)-2sqrt(pi w1))/(q-w1) < mu', MU, (isl(q) - isl(W1)) / (q - W1))
check('n=3: I chord slope (I(q)-I(w1))/(q-w1) < mu', MU, (Ifun(q) - Iw[0]) / (q - W1))
check('n=3: I chord slope (I(w2)-I(q))/(w2-q) > -mu', (Iw[1] - Ifun(q)) / (W2 - q), -MU)
check('n=3: 2 sqrt(pi q) + 3 I(q) > 2 L*', isl(q) + 3 * Ifun(q), 2 * LSTAR)

print('\n-- The H family, outer region (Proposition H)')
def hcap(th):
    psi = 4 * pi / 3 - th
    rho = ia.sin(th / 2) / ia.sin(psi / 2)
    return (th - ia.sin(th)) / 2 + ia.sq(rho) * (psi - ia.sin(psi)) / 2
g04 = gamma(ia.I('0.4'), P)
arc1 = 2 * g04 / ia.sq(ia.cos(g04))
print('  gamma(0.4) in', g04, '; 2g/cos^2 g in', arc1)
check('s >= 0.4: hcap(2g/cos^2 g at s=0.4) < w1', W1, hcap(arc1))
r = ia.I('0.65'); k = (1 + r) / (1 - r)
thB = 2 * (ia.atan(k * ia.sin(5 * pi / 12) / ia.cos(5 * pi / 12)) - ia.atan(k * ia.sin(pi / 12) / ia.cos(pi / 12)))
print('  theta_B(0.65, pi/3) in', thB)
check('|b| >= 0.65: 2r/(1+r^2) > cos(pi/6) at r = 0.65', 2 * r / (1 + r * r), ia.cos(pi / 6))
check('|b| >= 0.65: hcap(theta_B(0.65, pi/3)) < w1', W1, hcap(thB))

print('\n-- Values used in the paper for comparison with the first implementation')
print('  Phi_0.4(pi/4) =', cap.Phi(q, ia.I('0.4')), ' (paper: m >= 2.45396682)')
print('  I(0.06)/(0.24) =', cap.I(ia.I('0.06')) / ia.I('0.24'), ' (paper: >= 2.4427)')
print('  hcap(1.262)   =', hcap(ia.I('1.262')), ' (paper: <= 0.63485)')
print('  I(pi/4)       =', cap.I(q), ' (paper: > 1.75)')
print('\nALL OK' if OK else '\nSOME CHECK FAILED')
