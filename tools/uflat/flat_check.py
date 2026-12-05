# Verify: flat chain result minus explicit L_j satisfies flatOK, using the universal Psi from univ.pkl.
# Run after univ_psi.py: python3 -I flat_check.py   (the check flatChk of UnivDefs.lean)
import os,sys,pickle
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fpsi import *
class R(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
U=R(open('univ.pkl','rb')).load(); names=R(open('univ_names.pkl','rb')).load()
K=Ctx(names); g=dict(zip(names,K.ctx.gens())); idx={n:i for i,n in enumerate(names)}
X,h,dl,e,sg=[g[v] for v in ['X','h','dl','e','sg']]
def Pk(k,u): return horner(K,u,pnc(k))
Y0=-1-X; s11=dl-2*h+Y0; s22=1+X
sub={'Dv':s22*s11-h*h,'s11':s11,'s12':h,'s22':s22,'C':1+e/2+sg}
for k in range(9): sub['p%d'%k]=Pk(k,X); sub['q%d'%k]=Pk(k,Y0)
order=['C']+['p%d'%k for k in range(9)]+['q%d'%k for k in range(9)]+['s12','s22','s11','Dv']
L={2:dl*X*(X+1)**9/2-e*h*X*(X-1)*(X+1)**9/2+sg*X*(X+1)**10/2,
   3:dl*X*(X+1)**14*(7*X-4)/24-e*h*X*(X+1)**14*(X**2-4*X+1)/6+sg*X*(X-1)*(X+1)**15/6,
   4:dl*X*(X+1)**19*(3*X**2-6*X+1)/24-e*h*X*(X-1)*(X+1)**19*(X**2-10*X+1)/24+sg*X*(X+1)**20*(X**2-4*X+1)/24}
def flatOK(m,c):
    H,D,E,S=int(m[idx['h']]),int(m[idx['dl']]),int(m[idx['e']]),int(m[idx['sg']])
    s=H+D+E+S
    if c.q%7==0: return False
    lin=D>=1 or S>=1 or (E>=1 and H>=1)
    if not lin: return False
    return c.p%7==0 or s>=3 or (s==2 and not (E==1 and H==1))
for j in (2,3,4):
    d={}
    for m,c in U[j].items():
        m=list(m); a=m[idx['B']]; cc=m[idx['C']]
        m[idx['B']]=0; m[idx['e']]+=j+1-a-cc
        d[tuple(m)]=d.get(tuple(m),0)+Fr(c[0],c[1])
    P=K.ctx.from_dict({m:Q(c) for m,c in d.items() if c})
    for v in order:
        i=idx[v]; dd=P.to_dict(); groups={}
        for m,c in dd.items():
            kk=int(m[i]); mm=list(m); mm[i]=0
            groups.setdefault(kk,{})[tuple(mm)]=c
        md=max(groups); acc=K.ctx.from_dict(groups.get(md,{}))
        for kk in range(md-1,-1,-1): acc=acc*sub[v]+K.ctx.from_dict(groups.get(kk,{}))
        P=acc
    Rm=(P-L[j]).to_dict()
    bad=[(m,c) for m,c in Rm.items() if not flatOK(m,c)]
    univ_left=sum(1 for m in P.to_dict() if any(int(m[i])>0 for i in range(26)))
    print('j',j,'G0',len(P),'rem',len(Rm),'bad',len(bad),'univ-vars-left',univ_left)
