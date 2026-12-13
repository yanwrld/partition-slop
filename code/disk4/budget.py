"""Rigorous numbers for the 'budget' lemmas (crude isoperimetric bounds), Theorem B and topology lemma of an earlier revision of disk4.tex (now Proposition 5.4, Lemma 5.9)."""
from flint import arb, ctx
ctx.prec = 120
pi = arb.pi(); q = pi / 4
def cap_area(r): a = r.atan(); return a + (pi / 2 - a) * r * r - r
def cap_len(r): return 2 * r * (1 / r).atan()
def I_bounds(A):
    """enclose I(A) for 0<A<pi/2... via bisection on rho (area increasing in rho, length increasing)."""
    lo, hi = arb('1e-9'), arb('1e6')
    for _ in range(300):
        m = arb((lo * hi).sqrt().mid())
        c = cap_area(m)
        if c < A: lo = m
        elif c > A: hi = m
        else: break
    assert cap_area(lo) < A and cap_area(hi) > A
    return cap_len(lo), cap_len(hi)
Ilo, Ihi = I_bounds(q)
Lstar_hi = arb('3.9457029672671857139')   # upper end of the certified enclosure (constants.log)
print('I(pi/4) in [', Ilo, ',', Ihi, ']')
beta = 2 * Lstar_hi - 4 * Ilo
print('budget beta = 2L* - 4I(pi/4) <', beta.upper())
# Topology lemma (connected regions)
print('k<=2 : L >= pi + I        =', (pi + Ilo).lower(), '> L*:', pi + Ilo > Lstar_hi)
print('k=3  : L >= (pi + 3I)/2   =', ((pi + 3 * Ilo) / 2).lower(), '> L*:', (pi + 3 * Ilo) / 2 > Lstar_hi)
print('Y+chord: L >= 2I + 1      =', (2 * Ilo + 1).lower(), '> L*:', 2 * Ilo + 1 > Lstar_hi)
print('3 chords star: L >= 3I    =', (3 * Ilo).lower(), '> L*:', 3 * Ilo > Lstar_hi)
print('3 chords path: L >= 2I+2  =', (2 * Ilo + 2).lower(), '> L*:', 2 * Ilo + 2 > Lstar_hi)
# Theorem B (i): every region touches the circle
print('B(i): (pi + 3I) > 2L*:', pi + 3 * Ilo > 2 * Lstar_hi)
# Theorem B (ii): h(T) = I(T) + I(pi/4 - T) - I(pi/4) <= beta  ->  T < T0
def h_lo(T):
    a, _ = I_bounds(T); b, _ = I_bounds(q - T); return a + b - Ihi
for T in ['0.15', '0.16', '0.17', '0.18', '0.19', '0.2', '0.25', '0.3']:
    print('T =', T, ' h(T) >=', h_lo(arb(T)).lower())
