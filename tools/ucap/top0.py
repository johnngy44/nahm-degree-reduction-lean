import sys,time,pickle
import os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','tplace'))
from fpsi import *
K=Ctx(['z1','z2','X','Y','t','B','C'])
z1,z2,X,Y,t,B,C=K.ctx.gens()
J=4
t0=time.time()
P=PsiL(K,K.const(1),K.const(0),t,B,C,X,Y,J)
print('time',time.time()-t0,[len(p) for p in P])
out=[]
for j in range(1,J+1):
    d=P[j].to_dict()
    top={}
    for m,c in d.items():
        m=tuple(int(e) for e in m)
        if m[5]+m[6]==j+1: top[m]=c
        assert m[5]+m[6]<=j+1
    out.append({k:(int(v.p),int(v.q)) for k,v in top.items()})
    mixed=[m for m in top if m[5]>0 and m[6]>0]
    print(j,len(d),'top',len(top),'mixed',len(mixed))
pickle.dump(out,open('top0.pkl','wb'))
