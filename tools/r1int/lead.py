"""Leading forms H_j (j=1..4): t^{2j}-coefficient of h^{3j} Psi_j at a=t al, b=1+t be, d=t ga, X=h-t al, Y=((1+t be)^2+t de) hi - t ga."""
import pickle, time
from flint import fmpq_mpoly_ctx, fmpq, Ordering
from collections import defaultdict
t0=time.time()
P = pickle.load(open('psi4.pkl','rb'))   # vars a b d B C X Y
names=['t','al','be','ga','de','h','hi','B','C']
ctx=fmpq_mpoly_ctx.get(names, Ordering.lex)
t,al,be,ga,de,h,hi,B,C=ctx.gens()
one=ctx.from_dict({(0,)*9:fmpq(1)})
def trunc(p,N):
    return ctx.from_dict({m:c for m,c in zip(p.monoms(),p.coeffs()) if m[0]<=N})
def red(p):
    out=defaultdict(lambda: fmpq(0))
    for m,c in zip(p.monoms(),p.coeffs()):
        m=list(m); k=min(m[5],m[6]); m[5]-=k; m[6]-=k
        out[tuple(m)]+=c
    return ctx.from_dict({m:c for m,c in out.items() if c!=0})
res={}
for j in range(1,5):
    N=2*j
    p=P[j-1]
    groups=defaultdict(dict)
    for m,(nu,de_) in p.items():
        groups[(m[5],m[6])][(m[0],m[1],m[2],m[3],m[4])]=fmpq(nu,de_)
    Xb=h-t*al; Yb=((one+t*be)**2+t*de)*hi-t*ga
    maxi=max(k[0] for k in groups); maxk=max(k[1] for k in groups)
    Xp=[one]; 
    for i in range(maxi): Xp.append(trunc(Xp[-1]*Xb,N))
    Yp=[one]
    for i in range(maxk): Yp.append(red(trunc(Yp[-1]*Yb,N)))
    tot=ctx.from_dict({})
    for (i,k),cd in groups.items():
        c=ctx.from_dict({})
        for (ea,eb,ed,eB,eC),v in cd.items():
            term=v*(t*al)**ea*trunc((one+t*be)**eb,N)*(t*ga)**ed*B**eB*C**eC
            c+=trunc(term,N)
        tot+=trunc(trunc(c*Xp[i],N)*Yp[k],N)
    tot=red(trunc(tot*h**(3*j),N))
    lowt=min(m[0] for m in tot.monoms()) if len(tot) else None
    H={m[1:]:c for m,c in zip(tot.monoms(),tot.coeffs()) if m[0]==N}
    bad=[c for c in H.values() if int(c.q)%7==0]
    print('j',j,'min t-deg',lowt,'H terms',len(H),'non-integral',len(bad),f'{time.time()-t0:.0f}s',flush=True)
    res[j]={m:(int(c.p),int(c.q)) for m,c in H.items()}
pickle.dump(res,open('lead.pkl','wb'))
