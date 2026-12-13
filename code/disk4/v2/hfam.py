"""Certificate: the H family at unequal areas, inner part and near H_{s*} (v2).

Variables x = (s, u, v), b = u + iv, with u, v >= 0 (reflections).  Region
s in [0, 0.4], |b| <= 0.65; the rest is excluded by hand (paper, Prop. H).

Near x* = (s*, 0, 0), on N = [s*-0.01, s*+0.01] x [0, 0.01]^2, a local lemma:
  F - L* >= (mu - varpi - kappa ||R0|| / (1 - delta)) Delta,
so F > L* on N unless x = x*.  Elsewhere a branch and bound discards boxes on
which an area leaves the window [w1, w2] or a lower bound of F exceeds L*.
Two lower bounds of F are used: L + mu Delta, and
  L* + (G(x) - G(x*)) + (mu - varpi) Delta,  G = L - sum_i p_i a_i,
both with mean-value enclosures (gradients by forward-mode AD).
"""
import sys, os, time, multiprocessing as mp_
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ia
ia.set_prec(64)
from mpmath import mpf
import ad
from ad import AD, P, A
from hgeo import hfamily

MU = ia.I('2.2'); W1, W2 = ia.I('0.64'), ia.I('0.93')
SSTAR = ia.I('0.1220101566767175916439881226942240704721')   # within 1e-40 of the certified s*
LSTAR = ia.I('3.94570296726718571384', '3.94570296726718571385')
Q = ia.PI / 4
PEND = ia.I('0.21452126')                     # approximate pressure of the end regions
PT = [PEND, ia.ZERO, PEND, ia.ZERO]            # order R, T, Lf, Bo
VARPI = PEND
GSTAR = LSTAR - 2 * PEND * Q                   # G(x*) = L* - sum p_i q
NBOX = (ia.I(mpf(SSTAR.a) - mpf('0.01'), mpf(SSTAR.b) + mpf('0.01')), ia.I(0, '0.01'), ia.I(0, '0.01'))
RB2 = ia.I('0.65') ** 2

def evaluate(box):
    """Interval enclosures (areas, L, G) on the box, as naive AD values
    intersected with mean-value forms."""
    n = 3
    X = [AD.var(box[i], i, n) for i in range(3)]
    Ad, Ld, _ = hfamily(X[0], X[1], X[2], A)
    Gd = Ld - Ad[0] * PEND - Ad[2] * PEND
    C = [ia.mid(x) for x in box]
    Ac, Lc, _ = hfamily(C[0], C[1], C[2], P)
    Gc = Lc - sum((p * a for p, a in zip(PT, Ac)), ia.ZERO)
    D = [x - c for x, c in zip(box, C)]
    def mv(fd, fc):
        e = fc + fd.g[0] * D[0] + fd.g[1] * D[1] + fd.g[2] * D[2]
        r = ia.isect(e, fd.v)
        return r if r is not None else e      # cannot be empty; guard anyway
    return [mv(a, c) for a, c in zip(Ad, Ac)], mv(Ld, Lc), mv(Gd, Gc), Ad, Ld, Gd

def classify(box):
    s, u, v = box
    if (ia.sq(u) + ia.sq(v)).a >= RB2.b:
        return 'outer'                        # |b| >= 0.65 on the whole box: excluded by hand
    if all(x.a >= y.a and x.b <= y.b for x, y in zip(box, NBOX)):
        return 'near'
    areas, L, G, *_ = evaluate(box)
    for a in areas:
        if a.b < W1.a or a.a > W2.b:
            return 'window'
    dl = sum((ia.absv(a - Q) for a in areas), ia.ZERO) / 2
    d_lo = ia.I(max(mpf(0), ia.lo(dl)))
    if (L + MU * d_lo).a > LSTAR.b:
        return 'F'
    if (LSTAR + (G - GSTAR) + (MU - VARPI) * d_lo).a > LSTAR.b:
        return 'G'
    return None

def split(box):
    widths = [ia.width(box[0]), ia.width(box[1]), ia.width(box[2])]
    k = widths.index(max(widths))
    x = box[k]; m = ia.lo(ia.mid(x))
    b1 = list(box); b2 = list(box)
    b1[k] = ia.I(ia.lo(x), m); b2[k] = ia.I(m, ia.hi(x))
    return tuple(b1), tuple(b2)

def worker(spec, maxdepth=40):
    """Depth-first branch and bound on one starting box, given as endpoint
    strings (mpmath intervals do not pickle); returns counts and failures."""
    box = tuple(ia.I(a, b) for a, b in spec)
    stack = [(box, 0)]; counts = {}; fails = []
    while stack:
        b, d = stack.pop()
        c = classify(b)
        if c is None:
            if d >= maxdepth:
                fails.append(b); continue
            for bb in split(b): stack.append((bb, d + 1))
            continue
        counts[c] = counts.get(c, 0) + 1
    return counts, [tuple((str(ia.lo(x)), str(ia.hi(x))) for x in b) for b in fails]

def _pt(N, t, k):
    """Interval enclosing lo(N) + (hi(N)-lo(N)) t/k, computed in interval arithmetic
    (so .a rounds down and .b rounds up; exact for t = 0 and t = k up to the enclosure)."""
    L, H = ia.I(ia.lo(N)), ia.I(ia.hi(N))
    return L + (H - L) * ia.I(t) / ia.I(k)

def local_lemma(k=8):
    """kappa, ||R0||, delta over N, with N cut into k^3 sub-boxes."""
    import mpmath
    cells = []
    for i in range(k):
        for j in range(k):
            for l in range(k):
                cells.append(tuple(ia.I(_pt(N, t, k).a, _pt(N, t + 1, k).b)   # outward-rounded sub-box
                                   for N, t in zip(NBOX, (i, j, l))))
    gradG = [None] * 3; J = [[None] * 3 for _ in range(3)]
    for c in cells:
        X = [AD.var(c[i], i, 3) for i in range(3)]
        Ad, Ld, _ = hfamily(X[0], X[1], X[2], A)
        Gd = Ld - Ad[0] * PEND - Ad[2] * PEND
        for j in range(3):
            gradG[j] = Gd.g[j] if gradG[j] is None else ia.hull(gradG[j], Gd.g[j])
            for r, a in enumerate(Ad[:3]):          # areas R, T, Lf
                J[r][j] = a.g[j] if J[r][j] is None else ia.hull(J[r][j], a.g[j])
    kappa = sum((ia.absv(g) for g in gradG), ia.ZERO)
    Mmid = mpmath.matrix([[float(ia.lo(ia.mid(J[r][j]))) for j in range(3)] for r in range(3)])
    R0f = Mmid ** -1
    R0 = [[ia.I(mpmath.mpf(R0f[r, j])) for j in range(3)] for r in range(3)]
    normR0 = max(sum((ia.absv(R0[r][j]) for j in range(3)), ia.ZERO).b for r in range(3))
    E = [[(ia.ONE if r == j else ia.ZERO) - sum((R0[r][m] * J[m][j] for m in range(3)), ia.ZERO) for j in range(3)] for r in range(3)]
    delta = max(sum((ia.absv(E[r][j]) for j in range(3)), ia.ZERO).b for r in range(3))
    return kappa, ia.I(normR0), ia.I(delta), gradG, J

if __name__ == '__main__':
    t = time.time()
    kappa, nR0, delta, gG, J = local_lemma()
    coef = MU - VARPI - kappa * nR0 / (1 - delta)
    print('Near H_{s*}: N = [s*-0.01, s*+0.01] x [0, 0.01]^2, p_end =', PEND)
    print('  kappa <= %.4f, ||R0|| <= %.4f, delta <= %.4f' % (float(kappa.b), float(nR0.b), float(delta.b)))
    print('  F - L* >= c Delta with c >= %.4f  %s' % (float(coef.a), 'ok' if coef.a > 0 and delta.b < 1 else 'FAIL'))
    print('  (%.1f s)' % (time.time() - t))
    # inner branch and bound
    t = time.time()
    starts = []
    ns, nu = 8, 8
    for i in range(ns):
        for j in range(nu):
            for l in range(nu):
                starts.append(((str(mpf('0.4') * i / ns), str(mpf('0.4') * (i + 1) / ns)),
                               (str(mpf('0.65') * j / nu), str(mpf('0.65') * (j + 1) / nu)),
                               (str(mpf('0.65') * l / nu), str(mpf('0.65') * (l + 1) / nu))))
    with mp_.Pool(int(os.environ.get('NPROC', '4'))) as pool:
        res = pool.map(worker, starts, chunksize=1)
    tot = {}; fails = []
    for c, f in res:
        for k, v in c.items(): tot[k] = tot.get(k, 0) + v
        fails += f
    print('Inner part: s in [0, 0.4], |b| <= 0.65, u, v >= 0, window [0.64, 0.93]')
    print('  boxes discarded, by reason:', dict(sorted(tot.items())), ' total', sum(tot.values()))
    print('  unresolved boxes:', len(fails))
    for f in fails[:10]: print('   ', f)
    print('  (%.0f s)' % (time.time() - t))
    print('ALL OK' if not fails and coef.a > 0 and delta.b < 1 else 'FAILED')
