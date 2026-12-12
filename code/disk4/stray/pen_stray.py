"""Rigorous stray-area bound for minimizers of the penalized functional
    F(E) = L(E) + mu * Delta(E),   Delta(E) = (1/2) sum_i |a_i - pi/4|,
over all partitions of the unit disk into four regions (any areas a_i, sum pi).

Notation.  Phi~(t) = min_theta max(K(theta,t), I(t)) + lam*theta  (a lower bound for the relative perimeter
plus lam*trace of any set of area t), eta~(tau) = inf_{0<t<=tau} Phi~(t)/t,
pen(a) = mu|a - q| + nu (a - q), q = pi/4, psi(a) = Phi~(a) + pen(a), m0 <= min_a psi(a).

A minimizer E has F(E) <= F(H*) = L*.  Writing x_i for the area of the main (largest) component of region i
and T_i = a_i - x_i, the dual bound and sum_i (a_i - q) = 0 give
    2L* >= 2F(E) >= sum_i [ Phi~(x_i) + pen(x_i + T_i) + T_i eta~(min(T_i, x_i)) ] - 2 pi lam.
Put rho(T) = inf_x [Phi~(x) + pen(x+T) + T eta~(min(T,x))] - m0 and B = 2L* + 2 pi lam - 4 m0.  If
    (a) rho(T) > (B/t0) T  for 0 < T <= t0,     (b) rho(T) > B  for T >= t0,
then sum T_i < t0.  (a) is reduced (see the paper) to
    (a1) eta~(t0) - Lam > B/t0,  (a2) psi(x) - m0 >= (mu - nu - Lam) t0 for x <= q - delta,  (a3) Lam <= mu - nu,
with Lam an upper bound for (Phi~(q) - Phi~(x))/(q - x) on [q - delta, q].  (b) is a cell search in (x, T).
Finally the merge lemma needs mu < I(t0)/(4 t0).

Run: python3 pen_stray.py [mu nu t0]  -> RESULT True
"""
import sys, time, math, multiprocessing as mp
from flint import arb
from rkx import PI, TWO_PI, lo, hi, Kx_lower, Kx_upper_box, Kx_upper_pt, kappa_upper, M_lower

import bisect
from functools import lru_cache

LAM = 0.4
MU = float(sys.argv[1]) if len(sys.argv) > 1 else 2.2
NU = float(sys.argv[2]) if len(sys.argv) > 2 else -1.4
T0 = float(sys.argv[3]) if len(sys.argv) > 3 else 0.06
DELTA = 0.08
X1 = 2.6           # above X1, Phi~ via the complement form
T1 = 0.02          # below T1, eta~ >= I(T1)/T1
Q = PI / 4; QF = float(Q.mid())
LSTAR_HI = arb('3.9457029672671857139')


# ---------- relative isoperimetric profile I (rigorous enclosures) ----------
def cap_area(r):
    a = r.atan(); return a + (PI / 2 - a) * r * r - r


def cap_len(r):
    return 2 * r * (1 / r).atan()


@lru_cache(maxsize=None)
def I_lo(A):
    """rigorous lower bound (float) of I(A), A float in [0, pi]."""
    if A <= 0 or A >= float(PI.upper()): return 0.0
    if A > float(PI.mid()) / 2: A = math.nextafter(float((PI - arb(A)).lower()), -math.inf)
    if A <= 0: return 0.0
    Aa = arb(A)
    lo_, hi_ = arb('1e-9'), arb('1e6')
    for _ in range(200):
        m = arb((lo_ * hi_).sqrt().mid())
        c = cap_area(m)
        if c < Aa: lo_ = m
        elif c > Aa: hi_ = m
        else: break
    if not cap_area(lo_) < Aa:
        return 0.0
    # I is increasing in rho on (0, inf): I(A) >= cap_len(lo_)
    return lo(cap_len(lo_))


def I_cell_lo(a, b):
    """lower bound of I on [a, b] (I concave: min at an endpoint)."""
    return min(I_lo(a), I_lo(b))


# ---------- pen ----------
def pen_lo(u, v):
    """lower bound of pen on [u, v] (convex, minimum at q)."""
    if u <= QF + 1e-12 and v >= QF - 1e-12:
        return 0.0                      # pen >= 0 = pen(q)
    x = v if v < QF else u              # nearest endpoint to q
    d = arb(x) - Q
    return lo(MU * abs(d) + NU * d)


# ---------- table of Phi~ lower bounds ----------
def make_cells():
    edges = set()
    def add(a, b, h):
        n = int(math.ceil((b - a) / h - 1e-9))
        for k in range(n + 1): edges.add(round(a + k * (b - a) / n, 12))
    add(0.0, X1, 0.0025)
    add(QF - 0.02, QF + 0.02, 0.0005)
    add(QF - 0.003, QF + 0.003, 0.0001)
    add(X1, math.nextafter(float(PI.upper()), math.inf), 0.01)
    e = sorted(edges)
    return list(zip(e[:-1], e[1:]))


def M_lower_signed(t_l, t_h, lam, tol=1e-4, maxit=20000):
    """lower bound of inf_{t in [t_l,t_h], theta in [0,2pi]} Kx(theta,t) + lam*theta, any sign of lam."""
    import heapq
    tp = hi(TWO_PI)
    def box_lo(x, y):
        return Kx_lower(x, y, t_l, t_h) + (lam * x if lam >= 0 else lam * y)
    ths = [0.05 * k for k in range(1, 125)] + [6.25, 6.28, 6.283]
    ub = min(Kx_upper_pt(th, t_l) + lam * th for th in ths)
    heap = [(box_lo(0.0, tp), 0.0, tp)]
    it = 0
    while heap:
        lb, a, b = heapq.heappop(heap)
        if lb >= ub - tol or it > maxit:
            return lb
        it += 1
        m = (a + b) / 2
        for (x, y) in ((a, m), (m, b)):
            v = box_lo(x, y)
            if v < ub:
                heapq.heappush(heap, (v, x, y))
        if 0 < m < tp:
            ub = min(ub, Kx_upper_pt(m, t_l) + lam * m)
    return ub - tol


def phi_cell(c):
    a, b = c
    v = I_cell_lo(a, b)
    if a >= X1:
        # complement: Kx(theta, t) = Kx(2pi - theta, pi - t), so Phi(t) = 2 pi lam + min_th Kx(th, pi - t) - lam th
        ul = max(lo(PI - arb(b)), 0.0); uh = hi(PI - arb(a))
        if ul > 0:
            v = max(v, lo(TWO_PI * LAM + arb(M_lower_signed(ul, uh, -LAM))))
        else:
            v = max(v, lo(TWO_PI * LAM + arb(M_lower_signed(0.0, uh, -LAM))) if uh > 0 else 0.0)
    if b <= X1 and a > 0:
        tol = 1e-6 if abs(a - QF) < 0.004 else 1e-4
        v = max(v, M_lower_signed(a, b, LAM, tol=tol))
    return v


class Eta:
    """lower bound of eta~(tau) = inf_{0<t<=tau} Phi~(t)/t from the table (I(t)/t decreasing below T1)."""
    def __init__(self, cells, table):
        self.a = [c[0] for c in cells]
        self.pref = []
        m = math.inf
        for (a, b), p in zip(cells, table):
            if b > T1: m = min(m, lo(arb(p) / arb(b)))
            self.pref.append(m)
    def __call__(self, tau):
        t1 = min(tau, T1)
        v = lo(arb(I_lo(t1)) / arb(t1))
        k = bisect.bisect_left(self.a, tau)      # cells with a < tau are 0..k-1
        if k > 0: v = min(v, self.pref[k - 1])
        return v


def lip_bound():
    """Lam >= sup over x in J=[q-delta,q] of (Phi~(q)-Phi~(x))/(q-x)."""
    J = (lo(Q - DELTA), hi(Q))
    th0 = 1.5
    U = max(Kx_upper_box(th0, th0, J[0] + k * (J[1] - J[0]) / 40, J[0] + (k + 1) * (J[1] - J[0]) / 40) for k in range(40))
    I_hi_q = hi(cap_len(arb('1.4474')))   # I(q) <= cap_len(1.4474) (constants.log); I <= I(q) on J
    U = max(U, I_hi_q) + LAM * th0 + 1e-12      # float rounding: keep U an upper bound
    N = 4000; tp = hi(TWO_PI); Lam = 0.0; kept = 0
    IJ = I_cell_lo(*J)
    for k in range(N):
        a, b = k * tp / N, (k + 1) * tp / N
        if max(Kx_lower(a, b, *J), IJ) + LAM * a - 1e-12 <= U:
            kept += 1
            kap = kappa_upper(a, b, *J)
            assert kap is not None, (a, b)
            Lam = max(Lam, kap)
    # slope of I on J: I concave, so I' <= secant slope on [J0 - h, J0]
    h = 0.01
    Ia = I_lo(J[0] - h)
    # upper bound of I(J0) via the cap with rho slightly above: use bisection bracket
    Aa = arb(J[0]); lo_, hi_ = arb('1e-9'), arb('1e6')
    for _ in range(200):
        m = arb((lo_ * hi_).sqrt().mid()); c = cap_area(m)
        if c < Aa: lo_ = m
        elif c > Aa: hi_ = m
        else: break
    assert cap_area(hi_) > Aa
    I_J0_hi = hi(cap_len(hi_))
    slopeI = (I_J0_hi - Ia) / h
    return max(Lam, slopeI), kept, N, slopeI


def main():
    t_start = time.time()
    print(f'lam={LAM} mu={MU} nu={NU} t0={T0} delta={DELTA}')
    cells = make_cells()
    with mp.Pool(4) as pool:
        table = pool.map(phi_cell, cells, chunksize=1)
    # M_lower_signed and Kx_lower add and compare in round-to-nearest floats; subtracting 1e-12
    # (far above the accumulated rounding, ~1e-15) makes every entry a directed lower bound.
    table = [p - 1e-12 for p in table]
    print(f'table: {len(cells)} cells, {time.time()-t_start:.0f}s')
    # m0
    m0 = min(lo(arb(p) + arb(pen_lo(a, b))) for (a, b), p in zip(cells, table))
    B = hi(2 * LSTAR_HI + TWO_PI * LAM - 4 * arb(m0))
    print(f'm0 >= {m0:.8f}   B <= {B:.6f}')
    # (a)
    Lam, kept, N, sI = lip_bound()
    eta_lo = Eta(cells, table)
    eta_t0 = eta_lo(T0)
    a1 = arb(eta_t0) - arb(Lam) > arb(B) / arb(T0)
    psi_far = min(lo(arb(p) + arb(pen_lo(a, b))) for (a, b), p in zip(cells, table) if a < QF - DELTA)
    a2 = arb(psi_far) - arb(m0) >= (arb(MU) - arb(NU) - arb(Lam)) * arb(T0)
    a3 = arb(Lam) <= arb(MU) - arb(NU)
    print(f'Lam <= {Lam:.5f} (theta boxes kept {kept}/{N}, I slope {sI:.4f});  eta(t0) >= {eta_t0:.5f}')
    print(f'(a1) eta(t0) - Lam = {eta_t0 - Lam:.5f} > B/t0 = {B/T0:.5f}: {a1}')
    print(f'(a2) min_(x<=q-delta) psi - m0 = {psi_far - m0:.5f} >= (mu-nu-Lam) t0 = {(MU-NU-Lam)*T0:.5f}: {a2}')
    print(f'(a3) Lam <= mu - nu: {a3}')
    # (b): T cells in [t0, pi]
    pmax = hi(PI)
    tedges = []
    t = T0
    while t < pmax:
        tedges.append(t); t += 0.0025 if t < 0.3 else 0.01
    tedges.append(pmax)
    worst = 1e9; ok_b = True; nb = 0
    # eta lower bounds per T cell, computed incrementally (eta nonincreasing)
    for Tl, Th in zip(tedges[:-1], tedges[1:]):
        for (a, b), p in zip(cells, table):
            if a > pmax - Tl: break
            nb += 1
            e = eta_lo(min(Th, b))
            v = lo(arb(p) + arb(pen_lo(lo(arb(a) + arb(Tl)), hi(arb(b) + arb(Th)))) + arb(Tl) * arb(e) - arb(m0) - arb(B)) + B
            if v <= B:
                if ok_b: print('(b) first fail', Tl, Th, a, b, v - B)
                ok_b = False
            worst = min(worst, v - B)
    print(f'(b) {nb} cells, smallest margin {worst:.5f}: {ok_b}')
    merge = lo(arb(I_lo(T0)) / (4 * arb(T0)))
    ok_m = merge > MU
    print(f'merge: I(t0)/(4 t0) >= {merge:.5f} > mu = {MU}: {ok_m}')
    # area window for connected F-minimizers: psi(a) - m0 <= B
    # (the area window for connected F-minimizers is computed from pen_table.json by ../window.py)
    import json
    json.dump({'lam': LAM, 'mu': MU, 'nu': NU, 'm0': m0, 'B': B, 'cells': cells, 'phi_lo': table},
              open('pen_table.json', 'w'))
    ok = a1 and a2 and a3 and ok_b and ok_m
    print('RESULT', ok, f' stray area of every F-minimizer < {T0}', f' time {time.time()-t_start:.0f}s')


if __name__ == '__main__':
    main()
