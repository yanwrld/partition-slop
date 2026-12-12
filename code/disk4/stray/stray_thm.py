"""Rigorous stray-area bound for the 4-equal-area disk problem.
Claim: in any least-perimeter partition, the total area outside the largest
component of each region is < t0."""
import sys, time
from flint import arb
from rkx import *
lam = 0.4
t0 = float(sys.argv[1]) if len(sys.argv) > 1 else 0.06
q = PI/4; qf = float(q.mid())
Lstar_hi = arb('3.9457029672671857139')
T0 = time.time()
m = M_lower(lo(q), hi(q), lam, tol=1e-7)
B = 2*Lstar_hi + TWO_PI*lam
H = hi(B - 4*arb(m))
print(f'm = M(pi/4) >= {m:.8f};  H = 2L* + 2 pi lam - 4m <= {H:.6f}')

# Lipschitz bound of M on J=[q-t0, q]
th0 = 1.5
J = (qf - t0 - 1e-9, hi(q))
U = max(Kx_upper_box(th0, th0, J[0] + k*(J[1]-J[0])/40, J[0] + (k+1)*(J[1]-J[0])/40) for k in range(40)) + lam*th0
N = 4000; tp = hi(TWO_PI); Lip = 0.0; kept = 0
for k in range(N):
    a, b = k*tp/N, (k+1)*tp/N
    if Kx_lower(a, b, *J) + lam*a <= U:
        kept += 1
        kap = kappa_upper(a, b, *J)
        assert kap is not None, (a, b)
        Lip = max(Lip, kap)
print(f'theta-boxes that can hold a minimizer for t in J: {kept}/{N};  Lip(M on J) <= {Lip:.5f}')

# rho(t0) = inf_{0<t<=t0} M(t)/t
t1 = 0.02
rho_small = float((PI/arb(t1)).sqrt().lower())
assert t1 <= 0.1
rho = rho_small; n = 40
for k in range(n):
    a, b = t1 + k*(t0-t1)/n, t1 + (k+1)*(t0-t1)/n
    rho = min(rho, M_lower(a, b, lam)/b)
print(f'rho(t0) >= {rho:.5f}  (t<= {t1}: sqrt(pi/t) >= {rho_small:.3f})')
ok_a = rho - Lip >= H/t0
print(f'(a) rho - Lip = {rho-Lip:.5f} >= H/t0 = {H/t0:.5f}: {ok_a}')

# (b) T in [t0, 0.25]
nb = 95; Tmax = 0.25; ok_b = True; worst = 1e9; rho_run = rho
for k in range(nb):
    Tl, Th = t0 + k*(Tmax-t0)/nb, t0 + (k+1)*(Tmax-t0)/nb
    rho_run = min(rho_run, M_lower(Tl, Th, lam)/Th)
    phi = M_lower(qf - Th - 1e-12, qf - Tl + 1e-12, lam) + Tl*rho_run
    worst = min(worst, phi - m - H)
    if phi < m + H: ok_b = False; print('fail', Tl, Th, phi - m - H)
print(f'(b) min over T in [t0,0.25] of phi - m - H >= {worst:.5f}: {ok_b}')
print('RESULT', ok_a and ok_b, f'  stray area < {t0}', f' time {time.time()-T0:.0f}s')
