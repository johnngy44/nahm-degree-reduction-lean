# The universal Psi_1..Psi_5 of Univ5Defs.lean (30 variables), in python-flint; writes univ5all.pkl
# and prints, for each j and shift degree, (min, max exponent of the determinant variable, number of terms).
# Run: python3 -I univ5_all.py   (needs python-flint)
import os,sys,time,pickle
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','uflat'))
from fpsi import *
import fpsi
fpsi.Bn.update({9:Fr(0),10:Fr(5,66)})
J=5
uv=['Dv','s11','s12','s22','B','C']+['p%d'%k for k in range(2*J+1)]+['q%d'%k for k in range(2*J+1)]
names=['z1','z2']+uv
K=Ctx(names); g=dict(zip(names,K.ctx.gens())); idx={n:i for i,n in enumerate(names)}
def UQf(n):
    s=K.const(0)
    for j in range((n+2)//2+1):
        e=max(n+2-2*j,0)
        s+=Q(ucoef(n,j))*(g['p%d'%max(n-j,0)]*g['z1']**e+g['q%d'%max(n-j,0)]*g['z2']**e)
    t=g['B']*g['z1']+g['C']*g['z2'] if n==1 else K.const(0)
    return -s-t
E=expL(K,2*J,[K.const(0)]+[UQf(n) for n in range(1,2*J+1)])
Ts=[]
for j in range(1,J+1):
    N=3*j; acc=K.const(0); pairs={}
    for m,c in E[2*j].to_dict().items():
        i,k=int(m[0]),int(m[1]); pairs.setdefault((i,k),[]).append((m,c))
    for (i,k),lst in pairs.items():
        cp=K.ctx.from_dict({(0,0)+tuple(int(e) for e in m[2:]):c for m,c in lst})
        acc+=cp*momentQ(K,g['s11'],g['s12'],g['s22'],i,k)*g['Dv']**(N-(i+k)//2)
    Ts.append(acc)
T1,T2,T3,T4,T5=Ts
P={1:T1,2:T2-T1*T1/2,3:T3-T1*T2+T1**3/3,4:T4-T1*T3-T2*T2/2+T1*T1*T2-T1**4/4,5:T5-T1*T4-T2*T3+T1*T1*T3+T1*T2*T2-T1**3*T2+T1**5/5}
for j in range(1,6):
    prof={}
    for m,c in P[j].to_dict().items():
        sd=int(m[idx['B']])+int(m[idx['C']]); dv=int(m[idx['Dv']])
        a=prof.setdefault(sd,[99,0,0]); a[0]=min(a[0],dv); a[1]=max(a[1],dv); a[2]+=1
    print('j',j,{sd:tuple(v) for sd,v in sorted(prof.items())})
pickle.dump({j:{tuple(int(e) for e in m):(int(c.p),int(c.q)) for m,c in P[j].to_dict().items()} for j in range(1,6)},open('univ5all.pkl','wb'))
