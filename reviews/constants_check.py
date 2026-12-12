"""Independent recomputation of the numeric constants of both square papers (mpmath, 50 digits).
Written by the referee; shares no code with the authors' scripts."""
from mpmath import mp, mpf, pi, sqrt, sin, cos, tan, asin, findroot
mp.dps = 50
def h(t): return (t - sin(t)*cos(t))/(4*sin(t)**2)        # A = c^2 h(theta)
def phi(c, A):
    if A == 0: return c
    t = findroot(lambda t: c**2*h(t) - A, mpf('1.0') if A > c**2*h(mpf(1)) else mpf('0.3'))
    return c*t/sin(t)
out = []
def show(name, val, claim=None):
    out.append(f"{name:45s} {mp.nstr(val, 20):>26s}   paper: {claim}")
print("=== three regions ===")
L = mpf(2)/3 + pi/6 + sqrt(3)/4; show("L*", L, "1.6232781441571848631")
ys = mpf(2)/3 - pi/6 + sqrt(3)/4; show("y*", ys, "0.5760805929605871")
show("arc end height y*-sqrt3/2+1", ys - sqrt(3)/2 + 1, "0.7100551891")
show("|R1| (must be 1/3)", ys/2 - sqrt(3)/4 + pi/12 + sqrt(3)/8, "1/3")
# direct numerical area of R1: integral
from mpmath import quad
show("|R1| by quadrature", quad(lambda x: ys - sqrt(3)/2 + sqrt(1-x**2), [0, mpf(1)/2]), "1/3")
show("L of Y = y* + pi/3", ys + pi/3, "= L*")
show("sqrt(2pi/3)", sqrt(2*pi/3), "1.44720")
show("sqrt(pi/3)", sqrt(pi/3), "1.02333")
show("2sqrt(pi/3)", 2*sqrt(pi/3), "2.04665")
show("(sqrt(2pi/3)+2)/2", (sqrt(2*pi/3)+2)/2, "1.7236")
show("2sqrt(2pi/3)+1", 2*sqrt(2*pi/3)+1, "3.8944")
show("sqrt(2.2 pi)-1", sqrt(mpf('2.2')*pi)-1, "1.6290")
# Phi at the Y: phi(1/2, A_l)+phi(1/2, A_r)+phi(y*, 0)
xl = mpf(1)/2; Al = abs(mpf(1)/3 - xl*ys)/2
show("Phi(1/2,y*,0)", 2*phi(xl, Al) + ys, "= L*")
c3 = 6*(2*sqrt(pi/6)-1); show("c = 6(2sqrt(pi/6)-1)", c3, "2.683215")
show("2L*-3", 2*L-3, "0.2465562")
show("A_S bound (2L*-3)/c", (2*L-3)/c3, "0.0918883 < 0.0919")
show("slope sqrt(6pi)", sqrt(6*pi), "4.34 > c")
show("pi/(16*1.4^2)", pi/(16*mpf('1.96')), "0.10018")
show("1/3 - 0.0919", mpf(1)/3 - mpf('0.0919'), "0.2413 (lower)")
show("1/3 + 0.0919", mpf(1)/3 + mpf('0.0919'), "0.4253 (upper)")
lo = mpf(1)/3 - mpf('0.0919')
show("e(0.2413...) = sqrt(pi*lo)", min(sqrt(pi*lo), 1, sqrt(pi*(1-lo))), "0.8707")
show("2 sqrt(pi*lo)", 2*sqrt(pi*lo), "1.7414")
show("slope sqrt(2pi)/(2sqrt(lo))", sqrt(2*pi)/(2*sqrt(lo)), "2.552")
show("slope sqrt(pi)/(2sqrt(lo))", sqrt(pi)/(2*sqrt(lo)), "1.804")
show("2L*", 2*L, "3.2466")
show("1/pi", 1/pi, "> 0.0919")
print("\n".join(out)); out.clear()
print("=== four regions ===")
t0 = pi/12
K = 1 + (t0 - sin(t0)*cos(t0))/sin(t0)**2
u = 1/(2*sqrt(K)); R = u/sin(t0); a = mpf(1)/2 - u
P0 = pi*R/3 + 2*sqrt(2)*a
show("K", K, None); show("K closed 1+(2+sqrt3)(pi/3-1)", 1+(2+sqrt(3))*(pi/3-1), "= K")
show("K = 1+tan(pi/24)+(t0-sin t0)/sin^2", 1+tan(pi/24)+(t0-sin(t0))/sin(t0)**2, "= K")
show("1/sin(pi/12) - (sqrt6+sqrt2)", 1/sin(t0)-(sqrt(6)+sqrt(2)), "0")
show("a", a, "0.03895871334885"); show("u", u, "0.46104128665114776")
show("R", R, "1.78132674304754"); show("P0", P0, "1.97559288478150051592")
show("sqrt2+sqrt(1+pi/3-sqrt3)", sqrt(2)+sqrt(1+pi/3-sqrt(3)), "= P0")
tt = pi/3; N = pi*(sqrt(6)+sqrt(2))/3 - 2*sqrt(2)
show("N^2 - 4K(1+t-sqrt3)", N**2 - 4*K*(1+tt-sqrt(3)), "0")
show("N^2 - 4[(2+s3)t^2-2(1+s3)t+2]", N**2-4*((2+sqrt(3))*tt**2-2*(1+sqrt(3))*tt+2), "0")
show("sqrt2 + N u - P0", sqrt(2)+N*u-P0, "0")
# area of TL: kite + two segments
kite = u*(u + R*(1-cos(t0))); seg = R**2*(t0 - sin(t0))/2
show("|TL| = kite + 2 seg", kite + 2*seg, "1/4")
# B_R(u,u)
S = 2*(mpf(1)/4 - u*u)
m = lambda r, x: r*asin(x/r) + x*sqrt(1-x**2/r**2)
show("B_R(u,u) - pi R/6", abs(S)/(2*R) + m(R,u) - pi*R/6, "0")
show("dB/dr at R", -abs(S)/(2*R**2) + (asin(u/R) - (u/R)*sqrt(1-(u/R)**2)), "0")
show("dB/dp at (u,u)", -u/R + sqrt(1-(u/R)**2), "sqrt2/2")
show("sqrt(pi/2)", sqrt(pi/2), "1.2533"); show("sqrt(pi)/2", sqrt(pi)/2, "0.8862")
show("sqrt(pi/2)+sqrt(pi)/2", sqrt(pi/2)+sqrt(pi)/2, "2.1395")
show("(2 sqrt(pi)/2 + 1 + sqrt(pi/2))/2", (sqrt(pi)+1+sqrt(pi/2))/2, "2.0129")
show("5 sqrt(pi)/4", 5*sqrt(pi)/4, "2.2156")
show("2 sqrt(pi/2)", 2*sqrt(pi/2), "2.5066"); show("2 sqrt(3pi/4)", 2*sqrt(3*pi/4), "3.0700")
show("3 sqrt(pi)/2", 3*sqrt(pi)/2, "2.6587"); show("sqrt(pi)+1", sqrt(pi)+1, "2.7725")
show("sqrt(pi)/2+(sqrt(pi)+1)/2", sqrt(pi)/2+(sqrt(pi)+1)/2, "2.2725")
hh = lambda s: sqrt(pi)*max(sqrt(mpf(1)/4-s)+sqrt(s), 1/(4*sqrt(mpf(1)/4-s))) - sqrt(pi)/2
c4 = 8*hh(mpf(1)/8); show("c = 8h(1/8)", c4, "2.936697")
show("slope sqrt(pi)8^(3/2)/8", sqrt(pi)*8**mpf(1.5)/8, "> c")
show("(2P0-2sqrt(pi))/c", (2*P0-2*sqrt(pi))/c4, "0.138345 < 0.13835")
show("pi/(36*0.79^2)", pi/(36*mpf('0.79')**2), "0.13983")
show("1/pi", 1/pi, "> 0.13835")
print("\n".join(out))
# check h(s) >= c s on a fine grid as a sanity check (the proof is by concavity/convexity)
worst = min(hh(mpf(k)/40000) - c4*mpf(k)/40000 for k in range(1, 9999))
print("min_{grid} h(s)-cs on (0,1/4):", mp.nstr(worst, 10))
