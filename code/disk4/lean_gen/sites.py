from common import *
import json
lam = mpf(9)/20
betaP = acos(-lam)
betaI = pi/2
t0 = mpf(13)/200
q = pi/4
K=10
sites = {}
def left(name, beta, lam_, t, lo=mpf('1e-12')):
    a = solve(beta, t, lo, beta)
    r1 = fl(a,K); r2=r1+1
    a1=mpf(r1)/10**K; a2=mpf(r2)/10**K
    assert tau(beta,a1)<t<tau(beta,a2)
    v1=V(beta,lam_,a1); v2=V(beta,lam_,a2)
    return dict(branch='left',r1=r1,r2=r2,L=fl(v1,9)-0,U=ce(v2,9),a=float(a),v=float((v1+v2)/2))
def right(name, beta, lam_, t):
    a = solve(beta, t, beta, pi-mpf('1e-9'))
    r1 = fl(a,K); r2=r1+1
    a1=mpf(r1)/10**K; a2=mpf(r2)/10**K
    assert tau(beta,a1)<t<tau(beta,a2)
    v1=V(beta,lam_,a1); v2=V(beta,lam_,a2)
    return dict(branch='right',r1=r1,r2=r2,L=fl(v2,9),U=ce(v1,9),a=float(a),v=float((v1+v2)/2))
S = {}
S['Pq'] = left('Pq',betaP,lam,q)
S['Pqt'] = left('Pqt',betaP,lam,q-t0)
S['Pth'] = left('Pth',betaP,lam,t0/2)
S['Pt0'] = left('Pt0',betaP,lam,t0)
S['It0'] = left('It0',betaI,0,t0)
S['Iw1'] = left('Iw1',betaI,0,mpf(16)/25)
S['Iw2'] = left('Iw2',betaI,0,mpf(93)/100)
S['I2w1'] = left('I2w1',betaI,0,mpf(32)/25)
S['I2w2'] = right('I2w2',betaI,0,mpf(93)/50)
S['Iq'] = left('Iq',betaI,0,q)
for k,v in S.items(): print(k,v)
json.dump(S,open('sites.json','w'))
print('beta',betaP)
print('tau(beta)',tau(betaP,betaP-mpf('1e-30')), 'Phi(pi-t0) approx check')
