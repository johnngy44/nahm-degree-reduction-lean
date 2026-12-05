# The canonical reciprocity on the universal Psi_j (python-flint):
#   Psi_j(1,-1/h,tau*,B*,C*; -y,-x) = ((1-x)(1-y)/h^2)^(3j) Psi_j(1,-h,tau,B,C; X,Y)   (j = 2,3,4)
#   Psi_1* = fac^3 (Psi_1 - kappa D^3)
# chart: u = 1+X, ub = 1-x (u ub = 1), w = 1+Y, wb = 1-y (w wb = 1), h, hb = 1/h.
import os,sys,pickle,time
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','uflat'))
from fpsi import *
class R(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
U=R(open('univ.pkl','rb')).load(); names=R(open('univ_names.pkl','rb')).load()
chart=['ub','wb','u','w','hh','hb','tau','Bv','Cv']
allnames=list(names)+chart
K=Ctx(allnames); g=dict(zip(allnames,K.ctx.gens())); idx={n:i for i,n in enumerate(allnames)}
ub,wb,u,w,hh,hb,tau,Bv,Cv=[g[v] for v in chart]
def Pk(k,x): return horner(K,x,pnc(k))
half=Q(Fr(1,2))
orig={'B':Bv,'C':Cv,'s12':hh,'s22':u,'s11':tau+w-1,'Dv':u*(tau+w-1)-hh*hh}
for k in range(9): orig['p%d'%k]=Pk(k,u-1); orig['q%d'%k]=Pk(k,w-1)
s11s=hb*hb-tau*hb*hb+ub
star={'B':half+(Bv-half)*hb,'C':(tau-1)*(Bv-half)*hb*hb+Cv*hb+half-half*hb,'s12':hb,'s22':wb,'s11':s11s,'Dv':wb*s11s-hb*hb}
for k in range(9): star['p%d'%k]=Pk(k,wb-1); star['q%d'%k]=Pk(k,ub-1)
order=['B','C']+['p%d'%k for k in range(9)]+['q%d'%k for k in range(9)]+['s12','s22','s11','Dv']
def subst(P,sub,tag=''):
    for v in order:
        i=idx[v]; dd=P.to_dict(); groups={}
        for m,c in dd.items():
            kk=int(m[i]); mm=list(m); mm[i]=0
            groups.setdefault(kk,{})[tuple(mm)]=c
        md=max(groups); acc=K.ctx.from_dict(groups.get(md,{}))
        for kk in range(md-1,-1,-1): acc=acc*sub[v]+K.ctx.from_dict(groups.get(kk,{}))
        P=acc
        if tag: print('   ',tag,v,len(P),flush=True)
    return P
pairs=[('ub','u'),('wb','w'),('hh','hb')]
def cancel(P):
    d={}
    for m,c in P.to_dict().items():
        m=[int(t) for t in m]
        for a,b in pairs:
            k=min(m[idx[a]],m[idx[b]]); m[idx[a]]-=k; m[idx[b]]-=k
        d[tuple(m)]=d.get(tuple(m),0)+c
    return {m:c for m,c in d.items() if c!=0}
kap=Q(Fr(1,8))*hb*hb*(-4*Bv*Bv*tau+4*Bv*Bv-8*Bv*Cv*hh+4*Bv*hh+4*Bv*tau-4*Bv+4*Cv*hh+2*hh*hh-2*hh-tau+1)
fac=ub*wb*hb*hb
Dq=orig['Dv']
for j in (1,2,3,4):
    t0=time.time()
    P=K.ctx.from_dict({tuple(list(m)+[0]*len(chart)):Q(Fr(c[0],c[1])) for m,c in U[j].items()})
    verbose='-v' in sys.argv and j==4
    Po=subst(P,orig,'orig' if verbose else ''); Ps=subst(P,star,'star' if verbose else '')
    rhs=Po if j>1 else Po-kap*Dq**3
    R1=cancel(fac**(3*j)*rhs); S1=cancel(Ps)
    keys=set(R1)|set(S1); diff=sum(1 for m in keys if R1.get(m,0)!=S1.get(m,0))
    print('j',j,'univ',len(U[j]),'orig',len(Po),'star',len(Ps),'star-cancelled',len(S1),'diff',diff,'%.1fs'%(time.time()-t0),flush=True)
