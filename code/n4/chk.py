from F import *
uu=float(u)
for t in [0.05,0.02,0.01]:
    print(t, F(uu+t,uu)+F(uu-t,uu)-2*F(uu,uu), G([uu+t,uu,uu-t,uu])-float(P0), G([uu+t,uu-t,uu-t,uu+t])-float(P0),G([uu+t,uu+t,uu-t,uu-t])-float(P0))
