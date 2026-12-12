"""Merge argument (coordinator's suggestion) for the disk: what pressure bound would close connectedness.
Not a proof of connectedness. Uses budget.py's I_bounds."""
import os; exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'budget.py')).read().split("print('I(pi/4)")[0])
Lstar_hi = arb('3.9457029672671857139'); beta = 2*Lstar_hi - 4*Ilo
T0 = arb('0.25'); _, I_q = I_bounds(q)
hT0 = I_bounds(T0)[0] + I_bounds(q - T0)[0] - I_q
Tmax = beta * T0 / hT0          # h concave, h(0)=0 => h(T) >= T h(0.25)/0.25 on [0,0.25]
IT, _ = I_bounds(Tmax)
print('total stray area T <=', Tmax.upper())
print('saving >= I(T)/4, saving/T >=', (IT / Tmax / 4).lower())
# pressures of the symmetric H: curvatures of e1 (A|C wall) and e0 (C|D wall) at s*
s = arb('0.12201015667671759164')
k_end = 2 * s * arb(3).sqrt() / 2 / (1 - s*s)   # geodesic from -s at 120deg: |x.n| = s*sin(60)
print('H pressure jump across end walls ~', k_end, ' (centre wall straight)')
