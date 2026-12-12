# Exploration (not part of the proof): joining both reflected side walls into one curve on a chord of
# length 2 gives L >= phi(1,|2/3-y|/2) + y. Its minimum over y is below L*, so this bound is too weak.
import numpy as np
from lagrange_identity import phi, Lstar
ys=np.linspace(0,1,20001); v=[phi(1,abs(2/3-y)/2)+y for y in ys]
i=int(np.argmin(v)); print('min', v[i], 'at y=',ys[i], 'L*=',Lstar)
