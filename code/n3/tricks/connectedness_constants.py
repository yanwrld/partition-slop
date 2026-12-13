"""Constant chain for Sections 8-9 of papers/square3.tex (Sections 9-10 of the long version, git commit 6ca82d6~1) with the main case at K=1.
Numerical (floating point) except where noted; all inequalities are 1-2 variable and could be certified.
"""
import numpy as np
from math import pi, sqrt
Ls = 2/3 + pi/6 + sqrt(3)/4
def e(a):  # one-arc bound for a region of area a (Lemma E, unequal areas)
    return np.minimum(np.minimum(np.sqrt(pi*a), 1.0), np.sqrt(pi*(1-a)))
def easy(d1, d2):
    d3 = -d1-d2
    al = [1/3+d1, 1/3+d2, 1/3+d3]
    isl = min(2*sqrt(pi*a) for a in al)
    ee = [float(e(a)) for a in al]
    cross = min(ee[i]+ee[j] for i in range(3) for j in range(i+1, 3))
    y2 = min(sqrt(2*pi*al[i]) + sum(ee[j] for j in range(3) if j != i) for i in range(3))/2
    return min(isl, cross, y2), (isl, cross, y2)
def grid(D, n=401):
    t = np.linspace(-D, D, n)
    for d1 in t:
        for d2 in t:
            if abs(d1+d2) <= D+1e-15:
                yield d1, d2
def Kmin(D, n=401):
    worst, arg = 0.0, None
    for d1, d2 in grid(D, n):
        S = abs(d1)+abs(d2)+abs(d1+d2)
        if S < 1e-12: continue
        f = easy(d1, d2)[0]
        k = (Ls-f)/S
        if k > worst: worst, arg = k, (d1, d2)
    return worst, arg
def Dmax(K, n=161):
    lo, hi = 0.0, 0.3333
    for _ in range(30):
        mid = (lo+hi)/2
        ok = True
        for d1, d2 in grid(mid, n):
            S = abs(d1)+abs(d2)+abs(d1+d2)
            if easy(d1, d2)[0] < Ls-K*S-1e-12: ok = False; break
        if ok: lo = mid
        else: hi = mid
    return lo
if __name__ == "__main__":
    print("L* =", Ls, " 2L*-3 =", 2*Ls-3)
    c = 6*(2*sqrt(pi/6)-1); A_S = (2*Ls-3)/c
    print("Step1: c =", c, " A_S =", A_S)
    print("Paper slopes at alpha=0.2413: sqrt(2pi)/(2sqrt a)=", sqrt(2*pi)/(2*sqrt(.2413)), " sqrt(pi)/(2 sqrt a)=", sqrt(pi)/(2*sqrt(.2413)))
    for D in (0.05, 0.0919, 0.12, 0.15, 0.2):
        k, arg = Kmin(D)
        print(f"D={D}: smallest K the easy cases allow = {k:.4f} (worst delta {arg})")
    for K in (0.5, 0.75, 1.0, 1.4):
        print(f"K={K}: largest D for easy cases = {Dmax(K):.4f};  Step3 max b = pi/(16K^2) = {pi/(16*K*K):.4f}")
    # which easy case is tight at K=1, D=0.0919
    D = 0.0919; worst = (9, None)
    for d1, d2 in grid(D, 401):
        S = abs(d1)+abs(d2)+abs(d1+d2)
        f, parts = easy(d1, d2)
        m = f-(Ls-1.0*S)
        if m < worst[0]: worst = (m, (d1, d2, parts))
    print("K=1, D=0.0919: least margin of easy cases =", worst)
    # Step 3 chain at K=1 and K=1.4
    for K in (1.0, 1.4):
        print(f"K={K}: need sqrt(pi b)/2 > 2Kb for b<=A_S: at b=A_S {sqrt(pi*A_S)/2:.4f} vs {2*K*A_S:.4f}; max K for step3 = {sqrt(pi)/(4*sqrt(A_S)):.4f}")
    # Step 1 check Gamma(s) >= c s  (I(b)=min(sqrt(pi b),1))
    I = lambda b: np.minimum(np.sqrt(pi*b), 1.0)
    s = np.linspace(1e-6, 1/3-1e-6, 200000)
    m = 1/3-s
    G = I(m)+np.maximum(I(s), s*I(m)/m)-1
    print("Step1 min Gamma(s)/s =", (G/s).min(), " c =", c)
