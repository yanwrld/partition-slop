"""Rigorous constants: I(pi/4) lower bound, theta_max, enclosure of s* (p = 0) and of L*."""
from flint import arb, acb, ctx
from hgeom import areas, length
ctx.prec = 200

def cap_area(rho):   # area cut from the unit disk by the geodesic of Euclidean radius rho
    a = rho.atan(); return a + (arb.pi() / 2 - a) * rho * rho - rho
def cap_len(rho):
    return 2 * rho * (1 / rho).atan()

q = arb.pi() / 4
r0 = arb('1.4473')
print('cap_area(1.4473) < pi/4:', cap_area(r0) < q, ' I(pi/4) > cap_len(1.4473) =', cap_len(r0), '>1.75:', cap_len(r0) > arb('1.75'))
r1 = arb('1.4474')
print('cap_area(1.4474) > pi/4:', cap_area(r1) > q, ' so I(pi/4) <', cap_len(r1))

f = lambda s: areas(s, acb(0))[0] - q
lo, hi = arb('0.12'), arb('0.125')
assert f(lo) > 0 and f(hi) < 0
for _ in range(140):
    m = arb(((lo + hi) / 2).mid())
    v = f(m)
    if v > 0: lo = m
    elif v < 0: hi = m
    else: break
S = arb((lo + hi) / 2).union(lo).union(hi)
print('s* in', S.str(45))
print('sign check f(lo)>0, f(hi)<0:', f(lo) > 0, f(hi) < 0)
Lstar = length(S, acb(0))
print('L* in', Lstar.str(40))
A = areas(S, acb(0)); print('areas over s* ball:', [a.str(20) for a in A])
print('L* < 4:', Lstar < 4)
