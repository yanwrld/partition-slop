"""Penalized-problem attempt: minimize L + mu * D(a), D(a) = (1/2) sum |a_i - pi/4| (mass to move).
Merge moves total stray area T and changes D by at most T, so the merge step needs mu < saving/T (>= 1.1398).
Global requirement: L + mu*D >= L* for every partition, including degenerate ones."""
import os; exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'budget.py')).read().split("print('I(pi/4)")[0])
Lstar_lo = arb('3.9457029672671857138'); Lstar_hi = arb('3.9457029672671857139')
# degenerate competitors (exact lengths): one region = disk (L=0, D=3pi/4); two half-disks (L=2, D=pi/2);
# three thirds by three radii (L=3, D=pi/4 + 3(pi/3-pi/4)/... computed directly)
cases = {'one region':(arb(0), 3*pi/4), 'two half-disks':(arb(2), pi/2),
         'three thirds (Y)':(arb(3), (pi/4 + 3*(pi/3 - pi/4))/2)}
for k,(L,D) in cases.items():
    print(k, ': needs mu >', ((Lstar_hi - L)/D).upper())
print('merge allows mu <= 1.1398 (merge_threshold.log)')
# isoperimetric lower bound 1/2 sum I(a_i) + mu D, worst split (one region +D, one -D), mu = 1.1398
mu = arb('1.1398')
for D in ['0.1','0.2','0.3','0.4','0.5','0.6','0.7']:
    D = arb(D); a, _ = I_bounds(q + D); b, _ = I_bounds(q - D); _, c = I_bounds(q)
    val = (a + b + 2*c)/2 + mu*D
    print('D =', D, ' 1/2 sum I + mu D <=', val.upper(), ' < L*:', val < Lstar_lo)
