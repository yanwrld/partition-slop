import numpy as np, pickle
G=pickle.load(open('kx_grid.pkl','rb'))
TH=np.linspace(0,2*np.pi,601); AS=np.linspace(0,np.pi,401)
for lam in [0.3,0.4,0.5]:
    M=(G+lam*TH[None,:]).min(axis=1)
    d2=M[2:]-2*M[1:-1]+M[:-2]
    bad=np.where(d2>1e-6)[0]
    print(lam,'max d2',d2.max(),'at a',AS[1+d2.argmax()], 'n bad',len(bad), AS[1+bad][:10])
