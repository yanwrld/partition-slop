from ivq import *
from hcheck import areaEnd, wallLen
from mpmath import findroot, mpf
mp.dps=120
import mpmath
f=lambda s: areaEnd(s)-mp.pi/4
sstar=mpmath.findroot(f, mpf('0.122010156676717591644'))
print(sstar)
