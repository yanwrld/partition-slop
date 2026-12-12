"""Certified branch and bound: no equal-area stationary H outside the neighbourhood N of the
symmetric solution.  Domain (Lemma H3/H4): s in [0, 0.99], p = px + i py with px, py >= 0, |p| <= 0.95.
A box is discarded when, for some region X in {A, B, C}, the enclosure of area(X) - pi/4 excludes 0,
or the enclosure of some boundary-arc angle lies entirely above THMAX or below THMIN.
Area enclosure = natural AD enclosure intersected with the mean-value form."""
import sys, time, math, multiprocessing as mp
from flint import arb, acb
from hgeom import areas
from hgeom_ad import areas_ad
from arcs import image_arcs

S_MAX = arb('0.99'); P_MAX = arb('0.95')
RHO = arb('1.4474'); THMAX = 2 * RHO.atan(); THMIN = 2 * arb.pi() - 3 * THMAX
SSTAR = arb('0.12201015667671759164')

def ball(lo, hi):
    lo, hi = arb(lo), arb(hi)
    return arb((lo + hi) / 2).union(lo).union(hi)

def excluded(box, delta):
    (s0, s1), (x0, x1), (y0, y1) = box[0], box[1], box[2]
    # outside |p| <= 0.95 entirely?
    if x0 * x0 + y0 * y0 > 0.9025 + 1e-12:
        return True, 'p'
    # inside N?
    if s0 >= SSTAR.mid() - delta + 1e-15 and s1 <= SSTAR.mid() + delta - 1e-15 and x1 <= delta and y1 <= delta:
        return True, 'N'
    S, X, Y = ball(s0, s1), ball(x0, x1), ball(y0, y1)
    for a in image_arcs(S, X, Y):
        if a > THMAX or a < THMIN:
            return True, 'arc'
    r = areas_ad(S, X, Y)
    if r is None:
        return False, None
    F, arcs = r
    sm, xm, ym = arb(S.mid()), arb(X.mid()), arb(Y.mid())
    dS, dX, dY = S - sm, X - xm, Y - ym
    rm = areas_ad(sm, xm, ym)
    if rm is None:
        return False, None
    _, arcs_m = rm
    for a, am in zip(arcs, arcs_m):
        av = a.v.real
        mv = am.v.real + a.g[0].real * dS + a.g[1].real * dX + a.g[2].real * dY
        if av > THMAX or av < THMIN or mv > THMAX or mv < THMIN:
            return True, 'arc'
    Fm = areas(sm, acb(xm, ym))
    if Fm is None:
        return False, None
    q = arb.pi() / 4
    for i in range(3):
        g = F[i].g
        mv = Fm[i] + g[0].real * dS + g[1].real * dX + g[2].real * dY - q
        nat = F[i].v.real - q
        if not mv.contains(0) or not nat.contains(0):
            return True, 'area'
    return False, None

def run_box(args):
    box, delta, minw = args
    stack = [box]; n = 0; fails = []; why = {'p': 0, 'N': 0, 'arc': 0, 'area': 0}
    while stack:
        b = stack.pop(); n += 1
        ok, w = excluded(b, delta)
        if ok:
            why[w] += 1; continue
        widths = [b[0][1] - b[0][0], b[1][1] - b[1][0], b[2][1] - b[2][0]]
        j = max(range(3), key=lambda i: widths[i])
        if widths[j] < minw:
            fails.append(b); continue
        lo, hi = b[j]; m = (lo + hi) / 2
        b1 = list(b); b2 = list(b); b1[j] = (lo, m); b2[j] = (m, hi)
        stack.append(tuple(b1)); stack.append(tuple(b2))
    return n, fails, why

def main(delta=0.01, k=8, minw=1e-6):
    t = time.time()
    # float endpoints rounded up so the boxes cover s <= 0.99 and px, py <= 0.95 exactly
    s_max, p_max = math.nextafter(0.99, math.inf), math.nextafter(0.95, math.inf)
    boxes = []
    for i in range(k):
        for j in range(k):
            for l in range(k):
                boxes.append(((s_max * i / k, s_max * (i + 1) / k), (p_max * j / k, p_max * (j + 1) / k), (p_max * l / k, p_max * (l + 1) / k)))
    res = []
    with mp.Pool(4) as pool:
        for i, r in enumerate(pool.imap_unordered(run_box, [(b, delta, minw) for b in boxes], chunksize=1)):
            res.append(r)
            if i % 8 == 0 or r[0] > 20000 or r[1]:
                print(f"[{time.time()-t:7.1f}s] done {i+1}/{len(boxes)} last n={r[0]} fails={len(r[1])}", flush=True)
    n = sum(r[0] for r in res); fails = [f for r in res for f in r[1]]
    why = {}
    for r in res:
        for kk, v in r[2].items(): why[kk] = why.get(kk, 0) + v
    print(f"delta={delta} boxes={n} why={why} fails={len(fails)} time={time.time()-t:.1f}s")
    for f in fails[:20]: print('FAIL', f)
    print('RESULT', len(fails) == 0)
    return fails

if __name__ == '__main__':
    main(float(sys.argv[1]) if len(sys.argv) > 1 else 0.01)
