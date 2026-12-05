# The universal Psi_j (j <= 4) of UnivDefs.lean, in python-flint; writes univ.pkl, univ_names.pkl.
# Run from this folder: python3 -I univ_psi.py   (needs python-flint)
import os,sys,time,pickle
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fpsi import *
J=4
uv=['Dv','s11','s12','s22','B','C']+['p%d'%k for k in range(2*J+1)]+['q%d'%k for k in range(2*J+1)]
tv=['X','h','dl','e','sg']
names=['z1','z2']+uv+tv
K=Ctx(names); g=dict(zip(names,K.ctx.gens()))
def UQf(n):
    s=K.const(0)
    for j in range((n+2)//2+1):
        e=max(n+2-2*j,0)
        s+=Q(ucoef(n,j))*(g['p%d'%max(n-j,0)]*g['z1']**e+g['q%d'%max(n-j,0)]*g['z2']**e)
    t=g['B']*g['z1']+g['C']*g['z2'] if n==1 else K.const(0)
    return -s-t
E=expL(K,2*J,[K.const(0)]+[UQf(n) for n in range(1,2*J+1)])
print('E sizes',[len(e) for e in E])
Ts=[]
for j in range(1,J+1):
    N=3*j; acc=K.const(0); pairs={}
    for m,c in E[2*j].to_dict().items():
        i,k=int(m[0]),int(m[1]); pairs.setdefault((i,k),[]).append((m,c))
    for (i,k),lst in pairs.items():
        cp=K.ctx.from_dict({(0,0)+tuple(int(e) for e in m[2:]):c for m,c in lst})
        acc+=cp*momentQ(K,g['s11'],g['s12'],g['s22'],i,k)*g['Dv']**(N-(i+k)//2)
    Ts.append(acc)
T1,T2,T3,T4=Ts
P={1:T1,2:T2-T1*T1/2,3:T3-T1*T2+T1**3/3,4:T4-T1*T3-T2*T2/2+T1*T1*T2-T1**4/4}
idx={n:i for i,n in enumerate(names)}
for j in (2,3,4):
    d=P[j].to_dict()
    bc=max(int(m[idx['B']])+int(m[idx['C']]) for m in d)
    print('j',j,len(d),'bcmax',bc,'non7',sum(1 for c in d.values() if c.q%7==0))
pickle.dump({j:{tuple(int(e) for e in m):(int(c.p),int(c.q)) for m,c in P[j].to_dict().items()} for j in (1,2,3,4)},open('univ.pkl','wb'))
pickle.dump(names,open('univ_names.pkl','wb'))
