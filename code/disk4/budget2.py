"""Theorem B (ii) small-principal-component case: if every component of a region has area <= m,
then (I concave, I(0)=0 => I(a)/a decreasing) the region's relative perimeter >= (pi/4) I(m)/m."""
import sys; sys.argv=['x']
import os; exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'budget.py')).read().split("print('I(pi/4)")[0])
Lstar_hi = arb('3.9457029672671857139'); beta = 2*Lstar_hi - 4*Ilo
m = q - arb('0.25')
Im_lo, _ = I_bounds(m)
excess = q * Im_lo / m - Ihi
print('m = pi/4 - 0.25 =', m)
print('(pi/4) I(m)/m - I(pi/4) >=', excess.lower(), ' beta <', beta.upper(), ' excess > beta:', excess > beta)
# Case split. (a) largest component m >= pi/8: T = pi/4 - m <= pi/8 and h is increasing on [0, pi/8]
#     (I concave), so h(T) <= beta and h(0.25) > beta give T < 0.25.
# (b) m < pi/8: perimeter excess >= (pi/4) I(m)/m - I(pi/4) >= 2 I(pi/8) - I(pi/4).
m2 = pi / 8
I8, _ = I_bounds(m2)
ex2 = 2 * I8 - Ihi
print('case (b): 2 I(pi/8) - I(pi/4) >=', ex2.lower(), ' > beta:', ex2 > beta)
print('pi/8 =', m2, ' > 0.25:', m2 > arb('0.25'))
