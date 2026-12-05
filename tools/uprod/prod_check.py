# The product chart of UnivProdDefs.lean (python-flint): XY = 1, W = 1/X carried in the unused
# variable z1.  Run after tools/uflat/univ_psi.py, in the folder that holds univ.pkl:
#   python3 -I prod_check.py
# Checks prodChk: e^(j+1) Psi_j + X^(3j) L_j(delta, -e h, sigma; W) has only flatOK terms.
import os,sys,pickle,collections
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','uflat'))
from fpsi import *
import sympy as sp
class R(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
U=R(open('univ.pkl','rb')).load(); names=R(open('univ_names.pkl','rb')).load()
K=Ctx(names); g=dict(zip(names,K.ctx.gens())); idx={n:i for i,n in enumerate(names)}
X,h,dl,e,sg,W=[g[v] for v in ['X','h','dl','e','sg','z1']]
def Pk(k,u): return horner(K,u,pnc(k))
s11=dl+(1+h)**2+W; s22=1+X
Cn=sg-1-h
sub={'Dv':(1+X)*(dl+(1+h)**2)+W+1-h*h,'s11':s11,'s12':h,'s22':s22,'C':Cn}
for k in range(9): sub['p%d'%k]=Pk(k,X); sub['q%d'%k]=Pk(k,W)
order=['C']+['p%d'%k for k in range(9)]+['q%d'%k for k in range(9)]+['s12','s22','s11','Dv']
def cancel(P):
    d={}
    for m,c in P.to_dict().items():
        m=[int(t) for t in m]; a=m[idx['X']]; b=m[idx['z1']]; k=min(a,b)
        m[idx['X']]=a-k; m[idx['z1']]=b-k
        d[tuple(m)]=d.get(tuple(m),0)+c
    return {m:c for m,c in d.items() if c!=0}
def flatOK(m,c):
    H,D,E,S=int(m[idx['h']]),int(m[idx['dl']]),int(m[idx['e']]),int(m[idx['sg']])
    s=H+D+E+S
    if c.q%7==0: return False
    lin=D>=1 or S>=1 or (E>=1 and H>=1)
    if not lin: return False
    return c.p%7==0 or s>=3 or (s==2 and not (E==1 and H==1))
Xs=sp.symbols('X')
out={}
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
    Pc=cancel(P)
    Lw={2:dl*W*(W+1)**9/2+e*h*W*(W-1)*(W+1)**9/2+sg*W*(W+1)**10/2,
        3:dl*W*(W+1)**14*(7*W-4)/24+e*h*W*(W+1)**14*(W**2-4*W+1)/6+sg*W*(W-1)*(W+1)**15/6,
        4:dl*W*(W+1)**19*(3*W**2-6*W+1)/24+e*h*W*(W-1)*(W+1)**19*(W**2-10*W+1)/24+sg*W*(W+1)**20*(W**2-4*W+1)/24}
    Lp=cancel(-(X**(3*j))*Lw[j])
    Rm=dict(Pc)
    for m,c in Lp.items():
        Rm[m]=Rm.get(m,0)-c
    Rm={m:c for m,c in Rm.items() if c!=0}
    bad=[(m,c) for m,c in Rm.items() if not flatOK(m,c)]
    both=sum(1 for m in Pc if int(m[idx['X']])>0 and int(m[idx['z1']])>0)
    print('j',j,'terms',len(Pc),'rem',len(Rm),'bad',len(bad),'XW-mixed',both, 'maxX',max(int(m[idx['X']]) for m in Pc),'maxW',max(int(m[idx['z1']]) for m in Pc))
