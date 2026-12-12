"""H partitions at unequal areas: certified check that
    F = L + mu * Delta,   Delta = (1/2) sum_i |a_i - pi/4|,
satisfies F > L* on every stationary H  e^{i alpha} M_b(H_s)  whose four areas lie in the window
[A_MIN, A_MAX], except at H_{s*} itself, where F = L*.

Domain (reflections): s in [0, 1), b = px + i py with px, py >= 0, |b| < 1.
  * Outer part, s >= 0.5 or |b| >= 0.7: an end arc is small (for s >= 0.5, A <= 2g/cos^2 g; for |b| >= 0.7,
    s <= 0.5, one end arc < 1.262 by step3.part_b with end arcs only), and an end region whose arc has
    angle theta <= 2pi/3 has area at most hcap(theta) (hypercycle lens, see disk4.tex), below A_MIN.
  * Inner part, s in [0, 0.5], |b| <= 0.7: branch and bound.  A box is discarded when an area
    enclosure leaves the window, or the lower bound of F exceeds L*, or it lies in the box N around
    H_{s*}, where the local lemma (local_check) applies.
  * Local lemma on N = [s*-R, s*+R] x [0, R]^2: with p~ approximate pressures (p_D = 0) and
    G = L - sum p~_i a_i,  F - L* >= (mu - gap) Delta - |G(x) - G(x*)|  and
    |G(x) - G(x*)| <= (sum_j sup_N |dG/dx_j|) |x - x*|_inf <= (sum_j sup |dG/dx_j|) ||R0||/(1-delta) Delta,
    where R0 approximates the inverse of the area Jacobian and ||I - R0 M|| <= delta < 1 for every M in
    the interval hull of the Jacobian over N.  If the constant is < mu - gap, then F > L* on N except at x*.

Run: python3 hpen.py MU A_MIN A_MAX  -> RESULT True
"""
import sys, time, math, multiprocessing as mp
import numpy as np
from flint import arb, acb, ctx
from hgeom import areas, length
from hgeom_ad import areas_ad, length_ad
from arcs import gamma, image_arcs

MU = arb(sys.argv[1]) if len(sys.argv) > 1 else arb('2.2')
A_MIN = arb(sys.argv[2]) if len(sys.argv) > 2 else arb('0.635')   # window.log
A_MAX = arb(sys.argv[3]) if len(sys.argv) > 3 else arb('0.939')
PI = arb.pi(); Q = PI / 4
LSTAR_LO = arb('3.9457029672671857138'); LSTAR_HI = arb('3.9457029672671857139')
SSTAR = arb('0.12201015667671759164')
RHO = arb('1.4474'); THMAX = 2 * RHO.atan(); THMIN = 2 * PI - 3 * THMAX
RLOC = 0.01
PT = [arb('0.21452126'), arb('0.21452126'), arb(0), arb(0)]    # approximate pressures, p_D = 0
GAP = arb('0.21452126')


def ball(lo, hi):
    lo, hi = arb(lo), arb(hi)
    return arb((lo + hi) / 2).union(lo).union(hi)


# ---------------- outer part ----------------
def hcap(theta):
    """area of the lens between the unit-circle arc of angle theta and the circular arc through its
    endpoints meeting the circle at interior angle 120 degrees (theta an arb ball in [0, 2pi/3])."""
    psi = 4 * PI / 3 - theta
    rho = (theta / 2).sin() / (psi / 2).sin()
    return (theta - theta.sin()) / 2 + rho * rho * (psi - psi.sin()) / 2


S_OUT = 0.5      # inner branch and bound covers s <= S_OUT
R_OUT = 0.7      # ... and |b| <= R_OUT
TH_W = arb('1.262')   # end arcs below TH_W give an end region below the window (checked)


def hcap_max(th_hi, n=64):
    """upper bound of hcap on [0, th_hi] by subdivision."""
    top = arb(0)
    for k in range(n):
        t = ball(th_hi * k / n, th_hi * (k + 1) / n)
        top = max(top, arb(hcap(t).upper()))
    return top


def outer_check():
    # (a) s >= S_OUT: for Re b, Im b >= 0 the end arc A has angle <= 2g/cos^2 g (step3.py), any b.
    n = 100; th = arb(0)
    for k in range(n):
        S = ball(S_OUT + (1 - S_OUT) * k / n, S_OUT + (1 - S_OUT) * (k + 1) / n)
        g = gamma(S)
        th = max(th, arb((2 * g / g.cos() ** 2).upper()))
    top_a = hcap_max(float(th.upper()))
    ok_a = th < 2 * PI / 3 and top_a < A_MIN
    print(f'outer (a): s >= {S_OUT}: end arc A <= {th.str(6)}, so its region has area <= hcap <= {top_a.str(6)} < A_MIN = {A_MIN}: {ok_a}')
    # (b) |b| >= R_OUT, s <= S_OUT: an end arc < TH_W (step3.py with end arcs only)
    import step3
    ok_b = step3.part_b(ends_only=True, thr=TH_W, r_lo=R_OUT, s_hi=S_OUT, minw=1e-4)
    top_b = hcap_max(float(TH_W.upper()), 256)
    ok_b = ok_b and top_b < A_MIN and TH_W < 2 * PI / 3
    print(f'outer (b): |b| >= {R_OUT}: an end arc < {TH_W} everywhere, hcap <= {top_b.str(6)} on [0, {TH_W}], < A_MIN: {ok_b}')
    return ok_a and ok_b


# ---------------- local lemma ----------------
def local_check(nsub=8):
    lo = [float((SSTAR - RLOC).lower()), 0.0, 0.0]
    hi = [float((SSTAR + RLOC).upper()), RLOC, RLOC]
    Jh = None; Gh = None
    for a in range(nsub):
        for b in range(nsub):
            for c in range(nsub):
                idx = (a, b, c)
                sub = [ball(lo[t] + (hi[t] - lo[t]) * idx[t] / nsub, lo[t] + (hi[t] - lo[t]) * (idx[t] + 1) / nsub) for t in range(3)]
                F, _ = areas_ad(*sub); L = length_ad(*sub)
                J = [[F[i].g[j].real for j in range(3)] for i in range(3)]
                G = [L.g[j].real - sum(PT[i] * F[i].g[j].real for i in range(3)) for j in range(3)]
                Jh = J if Jh is None else [[Jh[i][j].union(J[i][j]) for j in range(3)] for i in range(3)]
                Gh = G if Gh is None else [Gh[j].union(G[j]) for j in range(3)]
    Jm = np.array([[float(Jh[i][j].mid()) for j in range(3)] for i in range(3)])
    Rf = np.linalg.inv(Jm); R0 = [[arb(float(Rf[i][j])) for j in range(3)] for i in range(3)]
    delta = arb(0); normR = arb(0)
    for i in range(3):
        row = arb(0); rr = arb(0)
        for j in range(3):
            Mij = (1 if i == j else 0) - sum(R0[i][k] * Jh[k][j] for k in range(3))
            row += abs(Mij); rr += abs(R0[i][j])
        delta = max(delta, arb(row.upper())); normR = max(normR, arb(rr.upper()))
    sumG = sum(arb(abs(g).upper()) for g in Gh)
    const = sumG * normR / (1 - delta)
    ok = delta < 1 and const < MU - GAP
    print(f'local: N radius {RLOC}, {nsub}^3 sub-boxes; sum sup|dG| <= {sumG.str(5)}, ||R0|| <= {normR.str(5)}, '
          f'delta <= {delta.str(5)};  constant {const.str(5)} < mu - gap = {(MU - GAP).str(5)}: {ok}')
    return ok


# ---------------- inner branch and bound ----------------
def safe_length(S, P):
    """enclosure of a lower bound for the wall length: the central wall is dropped (length >= 0)
    when its enclosure fails, which happens only when the two junctions can coincide (s near 0)."""
    from hgeom import config, curv, arc_len
    J1, J2, (t0, t1, t2, t3, t4), (q1, q2, q3, q4) = config(S, P)
    L = arb(0)
    for (A, tt, B) in ((J1, t1, q1), (J1, t2, q2), (J2, t3, q3), (J2, t4, q4)):
        e = arc_len(A, B, curv(A, tt))
        if e is None: return None
        L += e
    try:
        e0 = arc_len(J1, J2, curv(J1, t0))
    except Exception:
        e0 = None
    if e0 is not None and e0.is_finite():
        return L + e0
    return arb(L.lower())     # a lower bound only (not an enclosure); used only as a lower bound


def absdist(x):
    """lower bound of |x| for a ball x."""
    if x.lower() <= 0 <= x.upper(): return arb(0)
    return arb(min(abs(arb(x.lower())).lower(), abs(arb(x.upper())).lower()))


def in_N(b):
    (s0, s1), (x0, x1), (y0, y1) = b
    return s0 >= float((SSTAR - RLOC).upper()) and s1 <= float((SSTAR + RLOC).lower()) and x1 <= RLOC and y1 <= RLOC


def excluded(b):
    (s0, s1), (x0, x1), (y0, y1) = b
    if arb(x0) ** 2 + arb(y0) ** 2 > arb(R_OUT) ** 2:
        return 'p'
    if in_N(b):
        return 'N'
    S, X, Y = ball(s0, s1), ball(x0, x1), ball(y0, y1)
    nat = areas(S, acb(X, Y))
    Ln = safe_length(S, acb(X, Y))
    r = areas_ad(S, X, Y)
    if Ln is None or (nat is None and r is None):
        return None
    sm, xm, ym = arb(S.mid()), arb(X.mid()), arb(Y.mid())
    dS, dX, dY = S - sm, X - xm, Y - ym
    if nat is not None:
        A = list(nat)
    else:
        A = [r[0][i].v.real for i in range(3)]
        A.append(PI - A[0] - A[1] - A[2])
    if r is not None:
        Fm = areas(sm, acb(xm, ym))
        for i in range(3):
            g = r[0][i].g
            mv = Fm[i] + g[0].real * dS + g[1].real * dX + g[2].real * dY
            assert A[i].overlaps(mv), 'two enclosures of the same area must overlap'
            A[i] = A[i].intersection(mv)
        A[3] = PI - A[0] - A[1] - A[2]
    for a in A:
        if a < A_MIN or a > A_MAX:
            return 'win'
    Lb = Ln
    rl = length_ad(S, X, Y)
    if rl is not None:
        Lm = length(sm, acb(xm, ym))
        mv = Lm + rl.g[0].real * dS + rl.g[1].real * dX + rl.g[2].real * dY
        if mv.overlaps(Lb): Lb = Lb.intersection(mv)
    Flo = Lb + MU / 2 * sum(absdist(a - Q) for a in A)
    if Flo > LSTAR_HI:
        return 'F'
    return None


def run_box(args):
    box, minw = args
    stack = [box]; n = 0; fails = []; why = {}
    while stack:
        b = stack.pop(); n += 1
        w = excluded(b)
        if w:
            why[w] = why.get(w, 0) + 1; continue
        widths = [b[0][1] - b[0][0], b[1][1] - b[1][0], b[2][1] - b[2][0]]
        j = max(range(3), key=lambda i: widths[i])
        if widths[j] < minw:
            fails.append(b); continue
        lo, hi = b[j]; m = (lo + hi) / 2
        b1 = list(b); b2 = list(b); b1[j] = (lo, m); b2[j] = (m, hi)
        stack.append(tuple(b1)); stack.append(tuple(b2))
    return n, fails, why


def inner_check(k=8, minw=1e-6):
    t = time.time()
    s_max, p_max = math.nextafter(S_OUT, math.inf), math.nextafter(R_OUT, math.inf)
    boxes = [((s_max * i / k, s_max * (i + 1) / k), (p_max * j / k, p_max * (j + 1) / k), (p_max * l / k, p_max * (l + 1) / k))
             for i in range(k) for j in range(k) for l in range(k)]
    res = []
    with mp.Pool(4) as pool:
        for i, r in enumerate(pool.imap_unordered(run_box, [(b, minw) for b in boxes], chunksize=1)):
            res.append(r)
            if i % 64 == 0 or r[1]:
                print(f'[{time.time()-t:7.1f}s] {i+1}/{len(boxes)} n={r[0]} fails={len(r[1])}', flush=True)
    n = sum(r[0] for r in res); fails = [f for r in res for f in r[1]]
    why = {}
    for r in res:
        for kk, v in r[2].items(): why[kk] = why.get(kk, 0) + v
    print(f'inner: boxes={n} why={why} fails={len(fails)} time={time.time()-t:.1f}s')
    for f in fails[:20]: print('FAIL', f)
    return not fails


if __name__ == '__main__':
    print(f'mu={MU} window=[{A_MIN}, {A_MAX}]')
    ok1 = outer_check()
    ok2 = local_check()
    ok3 = inner_check()
    print('RESULT', ok1 and ok2 and ok3)
