# ball-arithmetic check of the constants used in the connectedness step
from flint import arb, ctx
ctx.prec=80; pi=arb.pi()
L=arb(2)/3+pi/6+arb(3).sqrt()/4
c=6*(2*(pi/6).sqrt()-1); AS=(2*L-3)/c
print('c =',c); print('A_S bound =',AS, AS<arb('0.0919'))
print('slope of first branch at 1/6 > c:', (pi.sqrt()*arb(6).sqrt()) > c)
print('pi/(16K^2), K=1.4 =', pi/(16*arb('1.4')**2), arb('0.0919') < pi/(16*arb('1.4')**2))
lo=arb(1)/3-arb('0.092')
print('min area', lo, 'island/crosswall bound 2*sqrt(pi*lo) =', 2*(pi*lo).sqrt(), 2*(pi*lo).sqrt()>L)
print('slope sqrt(2 pi x) max', (2*pi).sqrt()/(2*lo.sqrt()), ' slope sqrt(pi x) max', pi.sqrt()/(2*lo.sqrt()), ' 2K = 2.8')
print('Y two-ends bound 2L >=', (2*pi/3).sqrt()+2, '> 2L* =', 2*L)
