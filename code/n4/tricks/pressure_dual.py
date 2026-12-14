"""Numerical checks for code/n4/tricks/PRESSURE_DUAL.md (square into 4).  Plain floating point, plus a
small mpmath interval-arithmetic pass for the vertex check of Part 5.  These are NUMERICAL checks of the
claims in the note; the hand proofs are in the note.
Run: python3 pressure_dual.py        (standard library; mpmath optional for Part 5b)"""
import math, itertools, random

PI = math.pi
sg = math.sin(PI/12)                       # sigma = sin 15 deg
cg = math.cos(PI/12)
K = 1 + (1 - math.sin(5*PI/12))/math.cos(5*PI/12) + (PI/12 - math.sin(PI/12))/math.cos(5*PI/12)**2
u = 1/(2*math.sqrt(K)); a = 0.5 - u; R = u/sg
b0 = PI*R/6                                 # beta(u,u) = B_R(u,u)
Lstar = 2*b0 + 2*math.sqrt(2)*a
Fm = lambda t: 0.5*(math.asin(t) + t*math.sqrt(1 - t*t))          # F_min

print("== Part 1: exact constants for the AM-GM step ==")
A = (PI/12)/sg + cg - sg - math.sqrt(2)     # coefficient of t
C = sg/4                                    # coefficient of 1/t
c0 = b0 - math.sqrt(2)*u
print(f"L*={Lstar:.12f}  u={u:.12f}  R={R:.12f}")
print(f"A - sigma*K   = {A - sg*K:.2e}   (A = sigma K)")
print(f"sqrt(C/A) - u = {math.sqrt(C/A) - u:.2e}")
print(f"2 sqrt(AC) - c0 = {2*math.sqrt(A*C) - c0:.2e};  c0 - sigma/(2u) = {c0 - sg/(2*u):.2e}")
print(f"cos15-sin15 - sqrt2/2 = {cg - sg - math.sqrt(2)/2:.2e}")
T = lambda p, q: b0 + (p + q - 2*u)/math.sqrt(2)                   # tangent plane at (u,u)
s1 = 2*u + math.sqrt(2)*(math.sqrt(PI)/2 - b0)                     # T(s1) = G(1/4)
s2 = c0/(1 - 1/math.sqrt(2))                                       # T(s2) = s2
print(f"s1 = {s1:.6f}, s2 = {s2:.6f}   (G handles s<=s1, p+q handles s>=s2)")

def Bk(k, p, q, al=0.25):                   # B_r(p,q) with r = 1/k, in terms of F_min
    return (Fm(k*p) + Fm(k*q))/k + k*abs(al - p*q)

print("\n== Part 2: Lemma 6.2 reduced to beta(p,q) >= T(p,q) on [0,1]^2 ==")
def E(p, q, al=0.25, cap=None):             # explicit lower bound: max{G, p+q, B_k} with k = 2 sigma/(p+q)
    s = p + q
    b = max(min(math.sqrt(PI*al), 1.0), s)
    if s > 0:
        k = 2*sg/s
        if cap: k = min(k, cap)
        if k*max(p, q) <= 1 and 4*k*k*abs(al - p*q) <= PI:        # admissibility of r = 1/k
            b = max(b, Bk(k, p, q, al))
    return b
N = 400; m = 1e9; arg = None
for i in range(N+1):
    for j in range(N+1):
        p, q = i/N, j/N
        v = E(p, q) - T(p, q)
        if v < m: m, arg = v, (p, q)
print(f"min over {N+1}^2 grid of E - T = {m:.3e} at {arg}   (u = {u:.4f}; 0 only at (u,u))")
m = 1e9
for i in range(N+1):
    for j in range(N+1):
        p, q = i/N, j/N
        if s1 <= p+q <= s2:
            m = min(m, Bk(2*sg/(p+q), p, q) - T(p, q))
print(f"min of B_k - T on the strip s1<=p+q<=s2 (B_k alone, no fallback) = {m:.3e}")
# monotone in d = p - q at fixed s, k (claim: derivative has the sign of 1 - k s/Sigma > 0 when ks<=1)
bad = 0
for s in [0.86, 0.9, 0.95]:
    k = 2*sg/s
    prev = None
    for d in [s*i/200 for i in range(201)]:
        v = Bk(k, (s+d)/2, (s-d)/2)
        if prev is not None and v < prev - 1e-14: bad += 1
        prev = v
print(f"non-monotone steps of B_k in d at fixed s (expect 0): {bad}")

print("\n== Part 3: AM-GM on the diagonal: g(t)=A t + C/t - c0 >= 0 ==")
print("  min over t in (0.05,3):", min(A*t + C/t - c0 for t in [0.05 + i*0.001 for i in range(3000)]))

print("\n== Part 4: unequal areas (Theorem 8.1, case 6), per corner: beta^{1/4+d} + lam|d| >= T ==")
random.seed(1)
for lam, cap in [(0.79, None), (0.79, 0.79)]:
    worst = 1e9
    for _ in range(200000):
        p, q = random.uniform(0, 1), random.uniform(0, 1)
        if random.random() < 0.5:
            p, q = [min(1, max(0, u + random.gauss(0, 0.12))) for _ in range(2)]
        d = random.uniform(-0.13835, 0.13835)
        worst = min(worst, E(p, q, 0.25 + d, cap) + lam*abs(d) - T(p, q))
    print(f"  lam={lam}, pressure cap={cap}: min over 200000 random (p,q,delta) of E+lam|d|-T = {worst:.3e}")
print(f"  k = 2 sigma/s is <= 0.79 exactly when s >= {2*sg/0.79:.4f}; there B^a >= B^(1/4) - k|d| gives the penalty by hand")

print("\n== Part 5: theorem 9.1 cases (1)-(5) (alpha_cases.py) by concavity: finitely many vertex checks ==")
Aw = 0.1384; LAM = 0.79
cor = lambda x: math.sqrt(PI*x); side = lambda x: math.sqrt(2*PI*x)
Fz = lambda x: min(cor(x), cor(1 - x), 1.0)
bk = lambda k, x: [side(x), cor(x), 1.0, cor(1 - x), side(1 - x)][k]
pats = [p for p in itertools.product(range(5), repeat=4) if sum(p) == 4 and p != (1, 1, 1, 1)]
perms = list(itertools.permutations(range(4)))
def surrogates(x, f=None):
    """Concave (in x) lower bounds of the case bounds: island -> b2 only, H and X -> (sum P)/2."""
    out = {}
    def upd(n, v):
        if n not in out or v < out[n]: out[n] = v
    for perm in perms:
        a_, b_, c_, d_ = [x[i] for i in perm]
        def L3(y):
            f_ = [Fz(t) for t in y]
            return min((f_[0]+f_[1]+f_[2])/2, f_[0]+f_[1], f_[0]+f_[2], f_[1]+f_[2])
        upd('island(b2)', min(L3([a_+b_, c_, d_]), L3([b_, a_+c_, d_]), L3([b_, c_, a_+d_])) + 2*cor(a_)/3)
        upd('two islands', 2*cor(a_+b_)); upd('three islands', 2*cor(a_+b_+c_))
        upd('star', Fz(a_)+Fz(b_)+Fz(c_)); upd('path', Fz(a_)+Fz(d_)+Fz(a_+b_))
        upd('Y+cross', Fz(d_) + (Fz(a_)+Fz(b_)+Fz(c_+d_))/2)
    for (k1, k3, k2, k4) in pats:
        for perm in perms:
            x1, x3, x2, x4 = [x[i] for i in perm]
            upd('H/X (sumP/2)', (bk(k1, x1)+bk(k2, x2)+bk(k3, x3)+bk(k4, x4))/2)
    return out
# vertices of {sum d = 0, |d_i|<=A, sum|d_i|<=2A} on every orthant piece: 0 and the 12 points A(e_i - e_j)
verts = [(0.0, 0.0, 0.0, 0.0)] + [tuple(Aw*((1 if k == i else 0) - (1 if k == j else 0)) for k in range(4))
                                  for i in range(4) for j in range(4) if i != j]
res = {}
for v in verts:
    x = [0.25 + t for t in v]; l1 = sum(abs(t) for t in v)
    for n, val in surrogates(x).items():
        mm = val - Lstar + LAM*l1
        if n not in res or mm < res[n][0]: res[n] = (mm, v)
for n, (mm, v) in sorted(res.items(), key=lambda kv: kv[1][0]):
    print(f"  {n:16s} min margin over the 13 vertices = {mm:+.5f} at delta = {tuple(round(t, 4) for t in v)}")
# sanity: random interior points never go below the vertex minimum (concavity)
random.seed(5); lo_rand = {}
for _ in range(1500):
    d = [random.uniform(-Aw, Aw) for _ in range(3)]; d.append(-sum(d))
    if abs(d[3]) > Aw or sum(abs(t) for t in d) > 2*Aw: continue
    for n, val in surrogates([0.25 + t for t in d]).items():
        mm = val - Lstar + LAM*sum(abs(t) for t in d)
        lo_rand[n] = min(lo_rand.get(n, 1e9), mm)
print("  random interior points: min margins", {n: round(v, 4) for n, v in lo_rand.items()})
print("  (each >= the vertex minimum, as concavity predicts)")
try:
    from mpmath import iv
    iv.dps = 30
    cI = lambda x: iv.sqrt(iv.pi*x)
    # re-evaluate the single tightest surrogate (island b2) at all vertices in interval arithmetic
    def b2iv(x):
        best = None
        for perm in perms:
            a_, b_, c_, d_ = [x[i] for i in perm]
            FI = lambda t: iv.mpf([min(float(cI(t).a), float(cI(1-t).a), 1.0), min(float(cI(t).b), float(cI(1-t).b), 1.0)])
            def L3(y):
                f_ = [FI(t) for t in y]
                cands = [(f_[0]+f_[1]+f_[2])/2, f_[0]+f_[1], f_[0]+f_[2], f_[1]+f_[2]]
                return min(float(c.a) for c in cands)
            lb = min(L3([a_+b_, c_, d_]), L3([b_, a_+c_, d_]), L3([b_, c_, a_+d_])) + float((2*cI(a_)/3).a)
            best = lb if best is None else min(best, lb)
        return best
    worst = 1e9
    LS = 2*iv.pi*iv.mpf(R)/6 + 2*iv.sqrt(2)*iv.mpf(a)
    for v in verts:
        x = [iv.mpf(0.25) + iv.mpf(t) for t in v]
        worst = min(worst, b2iv(x) - float(LS.b) + LAM*sum(abs(t) for t in v) - 1e-12)
    print(f"  5b: mpmath interval lower bound of island(b2) margin over the 13 vertices >= {worst:+.5f}")
except ImportError:
    print("  5b: mpmath not installed, skipped")
