"""Rigorous compactness bounds of Step 3 (Theorem 4.1 of an earlier revision of disk4.tex, not in the condensed paper).

Claim: if e^{i alpha} M_b(H_s) has every boundary-arc angle in [THMIN, THMAX], with b = r e^{i phi},
r < 1, phi in [0, pi/2] (reflections), then s <= 0.99 and r <= 0.95.

The image arc angle of an arc J = {e^{it}: t in [t0, t1]} of H_s under M_b is the Poisson integral
    theta_J = int_J (1 - r^2) / |e^{it} - b|^2 dt,
and |e^{it} - b|^2 = (1 - r)^2 + 4 r sin^2(Delta / 2), Delta = angular distance from t to phi.
The arcs of H_s are A = [pi - g, pi + g], B = [-g, g], C = [g, pi - g], D = [pi + g, 2 pi - g],
g = gamma(s) (arcs.py).

Part (a), s in [0.99, 1): for t = pi + u, |u| <= g, and bx, by >= 0,
|e^{it} - b|^2 = 1 + r^2 + 2 (bx cos u + by sin u) >= 1 + r^2 - 2 r sin g, and
(1 - r^2) / (1 + r^2 - 2 r sin g) <= 1 / cos^2 g  [since (sin g - r)^2 + r^2 cos^2 g >= 0],
so theta_A <= 2 g / cos^2 g, for every b.  We check this is < THMIN for g = gamma([0.99, 1]).

Part (b), s in [0, 0.99], r in [0.95, 1), phi in [0, pi/2]: branch and bound; a box is excluded
when the Poisson upper bound w_J (1 - r_lo^2) / ((1 - r_hi)^2 + 4 r_lo sin^2(Delta_lo / 2)) of some
arc is < THMIN.  Boxes with r_hi < 1 that this misses fall back to the exact arc enclosures of
arcs.py (both bounds).  Run: python3 step3.py  -> RESULT True
"""
import sys, time, math
from flint import arb, ctx
from arcs import gamma, image_arcs

ctx.prec = 80
PI = arb.pi()
RHO = arb('1.4474'); THMAX = 2 * RHO.atan(); THMIN = 2 * PI - 3 * THMAX


def ball(lo, hi):
    lo, hi = arb(lo), arb(hi)
    return arb((lo + hi) / 2).union(lo).union(hi)


def part_a():
    S = ball(0.99, 1)
    g = gamma(S)
    bound = 2 * g / g.cos() ** 2
    ok = bound < THMIN
    print('part (a): g = gamma([0.99,1]) in', g.str(8), ' theta_A <=', bound.str(8), '< THMIN =', THMIN.str(8), ':', ok)
    return ok


def nonneg_lo(x):
    """Lower endpoint of x as an exact arb, clamped at 0."""
    lo = x.lower()
    return arb(0) if lo < 0 else lo


def poisson_excluded(s0, s1, r0, r1, p0, p1, ends_only=False, thr=None):
    thr = THMIN if thr is None else thr
    g = gamma(ball(s0, s1))
    R0, R1, P0, P1 = arb(r0), arb(r1), arb(p0), arb(p1)
    num = 1 - R0 * R0
    base = (1 - R1) ** 2
    # (width upper bound, lower bound on angular distance in [0, pi])
    arcs = [(2 * g, PI - g - P1),          # A
            (2 * g, P0 - g),               # B
            (PI - 2 * g, g - P1),          # C
            (PI - 2 * g, P0 + g)]          # D
    if ends_only: arcs = arcs[:2]
    for w, d in arcs:
        dl = nonneg_lo(d)
        if dl > PI: dl = PI
        den = base + 4 * R0 * (dl / 2).sin() ** 2
        if not den > 0:
            continue
        ub = w.upper() * num / den
        if ub < thr:
            return True
    return False


def exact_excluded(s0, s1, r0, r1, p0, p1, ends_only=False, thr=None):
    thr = THMIN if thr is None else thr
    S, R, P = ball(s0, s1), ball(r0, r1), ball(p0, p1)
    X, Y = R * P.cos(), R * P.sin()
    arcs = image_arcs(S, X, Y)
    if ends_only:
        return arcs[0] < thr or arcs[1] < thr
    for a in arcs:
        if a < THMIN or a > THMAX:
            return True
    return False


def part_b(k=16, minw=1e-7, ends_only=False, thr=None, r_lo=0.95, s_hi=0.99):
    t = time.time()
    s_max = math.nextafter(s_hi, math.inf)
    p_max = math.nextafter(math.pi / 2, math.inf)
    stack = [((s_max * i / k, s_max * (i + 1) / k), (r_lo, 1.0), (p_max * j / k, p_max * (j + 1) / k))
             for i in range(k) for j in range(k)]
    n = 0; why = {'poisson': 0, 'exact': 0}; fails = []
    while stack:
        b = stack.pop(); n += 1
        (s0, s1), (r0, r1), (p0, p1) = b
        if poisson_excluded(s0, s1, r0, r1, p0, p1, ends_only, thr):
            why['poisson'] += 1; continue
        if r1 < 1 and exact_excluded(s0, s1, r0, r1, p0, p1, ends_only, thr):
            why['exact'] += 1; continue
        widths = [s1 - s0, (r1 - r0) * 4, p1 - p0]
        j = max(range(3), key=lambda i: widths[i])
        if b[j][1] - b[j][0] < minw:
            fails.append(b); continue
        lo, hi = b[j]; m = (lo + hi) / 2
        b1 = list(b); b2 = list(b); b1[j] = (lo, m); b2[j] = (m, hi)
        stack.append(tuple(b1)); stack.append(tuple(b2))
    print(f'part (b){" (end arcs only)" if ends_only else ""}, r >= {r_lo}, s <= {s_hi}, threshold {(THMIN if thr is None else thr).str(6)}: boxes={n} why={why} fails={len(fails)} time={time.time()-t:.1f}s')
    for f in fails[:10]: print('FAIL', f)
    return not fails


if __name__ == '__main__':
    print('THMIN =', THMIN.str(10), ' THMAX =', THMAX.str(10))
    a = part_a()
    b = part_b()
    print('RESULT', a and b)
    # hpen.py calls part_b(ends_only=True, thr=1.262, r_lo=0.7, s_hi=0.5) and logs it in hpen.log
