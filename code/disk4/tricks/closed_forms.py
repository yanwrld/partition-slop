"""(iii) closed forms at b=0 and numerical check: k(s)=sqrt3 s/(1-s^2); g(s)=atan(rho)-atan((1-s^2)/(sqrt3(1+s^2))), rho=(1-s^2)/(sqrt3 s);
f(s)=g - s sin g + rho^2 (psi - sin psi), psi=2(pi/3 - arg(e^{ig}-s)).  Checked against hfloat (float)."""
import numpy as np
from hfloat import *
S=np.linspace(0.01,0.4,400)
rho=(1-S**2)/(np.sqrt(3)*S); g=np.arctan(rho)-np.arctan((1-S**2)/(np.sqrt(3)*(1+S**2)))
psi=2*(np.pi/3-np.angle(np.exp(1j*g)-S)); f=g-S*np.sin(g)+rho**2*(psi-np.sin(psi))
a,L=H(S,0*S,0*S)
print('max|g-gamma|',np.abs(g-gamma(S)).max(),' max|f-aR|',np.abs(f-a[0]).max())
print('k closed vs 2s sin g/(1-2s cos g+s^2):',np.abs(np.sqrt(3)*S/(1-S**2)-2*S*np.sin(g)/(1-2*S*np.cos(g)+S**2)).max())
print('f strictly decreasing on grid:',np.all(np.diff(f)<0),' max f\' ',(np.diff(f)/np.diff(S)).max())
