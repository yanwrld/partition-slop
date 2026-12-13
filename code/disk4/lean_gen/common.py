from mpmath import mp, mpf, sin, cos, acos, pi, sqrt, floor, ceil, findroot, atan, tan
mp.dps = 80
def hf(x): return (x - sin(x)*cos(x))/(4*sin(x)**2)
def gf(x): return x/sin(x)
def tau(beta,a): return 4*sin(a)**2*(hf(a)+hf(beta-a))
def V(beta,lam,a): return 2*sin(a)*gf(beta-a)+2*lam*a
def solve(beta,t,lo,hi):
    # tau increasing on (lo,hi)
    for _ in range(300):
        m=(lo+hi)/2
        if tau(beta,m)<t: lo=m
        else: hi=m
    return (lo+hi)/2
def fl(x,k): return int(floor(x*mpf(10)**k))
def ce(x,k): return int(ceil(x*mpf(10)**k))
def rat(n,k): return "(%d / %d : ℚ)"%(n,10**k)
