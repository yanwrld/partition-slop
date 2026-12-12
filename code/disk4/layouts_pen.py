"""Step 1 at unequal areas: for a partition with connected regions and areas a_1..a_4 in the window
[A_MIN, A_MAX] (sum pi), every layout other than the H has  L + mu*Delta > L*,  Delta = (1/2) sum |a_i - pi/4|.

Lower bounds on L (I = relative isoperimetric profile of the disk, P(island of area a) >= 2 sqrt(pi a)):
  two islands i, j         : 2L >= 2 sqrt(pi a_i) + 2 sqrt(pi a_j) + I(a_k) + I(a_l)
  one island i             : 2L >= 2 sqrt(pi a_i) + sum_{j != i} I(a_j)
  star, centre c           :  L >= sum_{j != c} I(a_j)
  path s1-s2-s3-s4         :  L >= I(a_s1) + I(a_s1 + a_s2) + I(a_s4)
  Y plus chord (A|B chord) :  L >= I(a_A) + (I(a_A + a_B) + I(a_C) + I(a_D)) / 2
over all labelings.  Branch and bound over (a_1, a_2, a_3), a_4 = pi - a_1 - a_2 - a_3, in ball arithmetic.
Run: python3 layouts_pen.py MU A_MIN A_MAX -> RESULT True
"""
import sys, time, itertools
from flint import arb, ctx
ctx.prec = 80
MU = arb(sys.argv[1]) if len(sys.argv) > 1 else arb('2.2')
A_MIN = sys.argv[2] if len(sys.argv) > 2 else '0.635'   # window.log
A_MAX = sys.argv[3] if len(sys.argv) > 3 else '0.939'
PI = arb.pi(); Q = PI / 4
LSTAR_HI = arb('3.9457029672671857139')


def cap_area(r):
    a = r.atan(); return a + (PI / 2 - a) * r * r - r


def cap_len(r):
    return 2 * r * (1 / r).atan()


_cache = {}
def I_pt_lo(A):
    """rigorous lower bound of I at an exact point A (arb with zero radius) in (0, pi)."""
    key = A.mid().str(30)
    if key in _cache: return _cache[key]
    if A > PI / 2: A = PI - A
    if not A > 0:
        return arb(0)
    lo, hi = arb('1e-9'), arb('1e6')
    for _ in range(120):
        m = arb((lo * hi).sqrt().mid()); c = cap_area(m)
        if c < A: lo = m
        elif c > A: hi = m
        else: break
    v = arb(cap_len(lo).lower()) if cap_area(lo) < A else arb(0)
    _cache[key] = v
    return v


def I_lo(x):
    """lower bound of I over the ball x (I concave on [0, pi]: minimum at an endpoint)."""
    lo, hi = arb(x.lower()), arb(x.upper())
    if lo < 0: lo = arb(0)
    if hi > PI: hi = arb(PI.lower())
    return min(I_pt_lo(lo), I_pt_lo(hi))


def iso_lo(x):
    return 2 * (PI * arb(max(x.lower(), 0))).sqrt()


def absdist(x):
    if x.lower() <= 0 <= x.upper(): return arb(0)
    return arb(min(abs(arb(x.lower())).lower(), abs(arb(x.upper())).lower()))


def bound(a):
    """lower bound of min over non-H layouts of L, for area balls a[0..3]."""
    Il = [I_lo(x) for x in a]
    best = None
    def upd(v):
        nonlocal best
        best = v if best is None or v < best else best
    for i, j in itertools.combinations(range(4), 2):
        k, l = [m for m in range(4) if m not in (i, j)]
        upd((iso_lo(a[i]) + iso_lo(a[j]) + Il[k] + Il[l]) / 2)
    for i in range(4):
        upd((iso_lo(a[i]) + sum(Il[j] for j in range(4) if j != i)) / 2)
        upd(sum(Il[j] for j in range(4) if j != i))
    for s in itertools.permutations(range(4)):
        upd(Il[s[0]] + I_lo(a[s[0]] + a[s[1]]) + Il[s[3]])                       # path
        upd(Il[s[0]] + (I_lo(a[s[0]] + a[s[1]]) + Il[s[2]] + Il[s[3]]) / 2)      # Y plus chord
    return best


def check_box(b):
    a = [arb((lo + hi) / 2, (hi - lo) / 2) for lo, hi in b]
    a = [x.union(arb(lo)).union(arb(hi)) for x, (lo, hi) in zip(a, b)]
    a4 = PI - a[0] - a[1] - a[2]
    if a4 < arb(A_MIN) or a4 > arb(A_MAX):
        return True
    a = a + [a4]
    F = bound(a) + MU / 2 * sum(absdist(x - Q) for x in a)
    return F > LSTAR_HI


def main(minw=1e-4):
    t = time.time()
    lo, hi = float(arb(A_MIN).lower()), float(arb(A_MAX).upper())
    stack = [((lo, hi),) * 3]; n = 0; fails = []
    while stack:
        b = stack.pop(); n += 1
        if check_box(b): continue
        j = max(range(3), key=lambda i: b[i][1] - b[i][0])
        if b[j][1] - b[j][0] < minw: fails.append(b); continue
        l, h = b[j]; m = (l + h) / 2
        b1 = list(b); b2 = list(b); b1[j] = (l, m); b2[j] = (m, h)
        stack += [tuple(b1), tuple(b2)]
    print(f'mu={MU} window=[{A_MIN},{A_MAX}]: boxes={n} fails={len(fails)} time={time.time()-t:.1f}s')
    for f in fails[:10]: print('FAIL', f)
    print('RESULT', not fails)


if __name__ == '__main__':
    main()
