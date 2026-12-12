# Numerical computation of the conjectured "H" (two-junction) candidate for 4 equal areas in the unit disk.
import numpy as np, math
def arc_from(J, t, k):
    """circle through J with unit tangent t and signed curvature k (k>0 turns left). returns center, radius"""
    n = np.array([-t[1], t[0]])
    if abs(k) < 1e-14: return None, math.inf
    C = J + n / k
    return C, 1/abs(k)
def ortho_resid(J, t, k):
    C, r = arc_from(J, t, k)
    return C@C - 1 - r*r
def solve_k(J, t):
    # find k with orthogonality; scan
    ks = np.linspace(-20, 20, 40001); ks = ks[np.abs(ks) > 1e-9]
    f = [ortho_resid(J, t, k) for k in ks]
    roots = []
    for i in range(len(ks)-1):
        if np.sign(f[i]) != np.sign(f[i+1]) and abs(ks[i+1]-ks[i]) < 1:
            a, b = ks[i], ks[i+1]
            for _ in range(80):
                m = (a+b)/2
                if np.sign(ortho_resid(J, t, m)) == np.sign(ortho_resid(J, t, a)): a = m
                else: b = m
            roots.append((a+b)/2)
    return roots
def trace_arc(J, t, k, n=4000):
    """walk along arc from J with tangent t, curvature k until hitting the unit circle; return points"""
    pts = [J.copy()]; p = J.copy(); th = math.atan2(t[1], t[0]); ds = 1e-4
    for i in range(200000):
        th += k*ds; p = p + ds*np.array([math.cos(th), math.sin(th)])
        if p@p >= 1: break
        pts.append(p.copy())
    return np.array(pts)
def shoelace(P):
    x, y = P[:,0], P[:,1]
    return 0.5*np.sum(x*np.roll(y,-1) - np.roll(x,-1)*y)
def H_config(c):
    J = np.array([c, 0.0]); t = np.array([0.5, math.sqrt(3)/2])
    # orthogonality: (J + n/k)^2 = 1 + 1/k^2  ->  J^2 + 2 J.n/k = 1  -> k = 2 J.n/(1-J^2)
    n = np.array([-t[1], t[0]]); k = 2*(J@n)/(1 - J@J)
    pts = trace_arc(J, t, k)
    P = pts[-1]; phi = math.atan2(P[1], P[0])
    # upper half of right region: J -> (1,0) -> circle up to P -> arc back to J
    circ = np.array([[math.cos(s), math.sin(s)] for s in np.linspace(0, phi, 2000)])
    poly = np.vstack([J, circ, pts[::-1]])
    areaR = 2*shoelace(poly)
    L_arc = 1e-4*(len(pts))  # approx
    return areaR, k, phi, L_arc
def solve():
    a, b = 0.0, 0.9
    fa = H_config(a)[0] - math.pi/4
    for _ in range(50):
        m = (a+b)/2; fm = H_config(m)[0] - math.pi/4
        if np.sign(fm) == np.sign(fa): a, fa = m, fm
        else: b = m
    c = (a+b)/2; areaR, k, phi, La = H_config(c)
    # exact arc length: angle subtended
    L = 2*c + 4*La
    print("c=", c, "k=", k, "phi(deg)=", math.degrees(phi), "arc len", La, "total L", L)
solve()
