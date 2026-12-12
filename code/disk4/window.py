"""Area window for connected minimizers of F = L + mu*Delta (uses stray/pen_table.json from pen_stray.py).

For a partition with connected regions and F <= L*, the dual bound gives
    sum_i (psi(a_i) - m0) <= B,   psi(a) = Phi~(a) + mu|a - pi/4| + nu (a - pi/4),   sum_i a_i = pi,
with m0, B and lower bounds of Phi~ on cells as computed by pen_stray.py.  A branch and bound over
(a_1, a_2, a_3), a_4 = pi - a_1 - a_2 - a_3, discards boxes where the left side exceeds B; the hull of the
surviving boxes is the window.  Run: python3 window.py -> prints the window and RESULT True.
"""
import json, bisect, math, time, sys
from flint import arb

D = json.load(open('stray/pen_table.json'))
MU, NU, M0, B = D['mu'], D['nu'], D['m0'], D['B']
CELLS = D['cells']; PHI = D['phi_lo']
PI = arb.pi(); Q = PI / 4; QF = float(Q.mid())
EDGES = [c[0] for c in CELLS]


def lo(x): return math.nextafter(float(x.lower()), -math.inf)


def pen_lo(u, v):
    if u <= QF + 1e-12 and v >= QF - 1e-12: return 0.0
    x = v if v < QF else u
    d = arb(x) - Q
    return lo(MU * abs(d) + NU * d)


PSI = [lo(arb(p) + arb(pen_lo(a, b)) - arb(M0)) for (a, b), p in zip(CELLS, PHI)]


def psi_lo(u, v):
    """lower bound of psi - m0 on [u, v] (min over the cells meeting [u, v])."""
    i = max(bisect.bisect_right(EDGES, u) - 1, 0)
    j = bisect.bisect_left(EDGES, v)
    return min(PSI[i:max(j, i + 1)])


def main(minw=0.004):
    t = time.time()
    top = float(PI.upper())
    stack = [((0.0, top),) * 3]; n = 0; surv = []
    while stack:
        b = stack.pop(); n += 1
        a4 = (max(lo(PI - arb(b[0][1]) - arb(b[1][1]) - arb(b[2][1])), 0.0),
              -lo(-(PI - arb(b[0][0]) - arb(b[1][0]) - arb(b[2][0]))))
        if a4[1] < 0:
            continue
        a4 = (a4[0], min(a4[1], top))
        s = sum(psi_lo(*x) for x in (b[0], b[1], b[2], a4))
        if s > B * (1 + 1e-12) + 1e-12:
            continue
        j = max(range(3), key=lambda i: b[i][1] - b[i][0])
        if b[j][1] - b[j][0] < minw:
            surv.append(b + (a4,)); continue
        l, h = b[j]; m = (l + h) / 2
        b1 = list(b); b2 = list(b); b1[j] = (l, m); b2[j] = (m, h)
        stack += [tuple(b1), tuple(b2)]
    amin = min(x[0] for s in surv for x in s); amax = max(x[1] for s in surv for x in s)
    dmax = max(sum(max(abs(x[0] - QF), abs(x[1] - QF)) for x in s) / 2 for s in surv)
    print(f'm0={M0} B={B} mu={MU} nu={NU}: boxes={n}, surviving={len(surv)}, time={time.time()-t:.1f}s')
    print(f'WINDOW every area in [{amin:.6f}, {amax:.6f}];  Delta <= {dmax:.6f}')
    # the later checks (layouts_pen.py, hpen.py) use the window [0.635, 0.939]
    ok = amin >= 0.635 and amax <= 0.939 and dmax <= 0.154
    print(f'checks window within [0.635, 0.939] and Delta <= 0.154: {ok}')
    print(f'RESULT {ok}')
    return amin, amax


if __name__ == '__main__':
    main()
