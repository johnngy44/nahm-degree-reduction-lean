# Generic exact division: KA_j|_{tau=0} = G0^{j+1} * R_j  (mod 7), G0 = A4*X + A1 - 2*A2*X + A3*X^2
import sys, pickle
sys.path.insert(0,'/home/claude/part22')
from common import load
from flint import fmpz_mod_mpoly_ctx, Ordering
p=7
ctx=fmpz_mod_mpoly_ctx.get(['X','A1','A2','A3','A4','U'],p,Ordering.lex)
X,A1,A2,A3,A4,U=ctx.gens()
G0=A4*X+A1-2*A2*X+A3*X**2
out={}
for j in [1,2,3,4]:
    KA=load('/home/claude/part21/KA%d.pkl'%j)
    d={}
    xi=0
    for m,(n,dn) in KA.items():
        eX,eXi,a1,a2,a3,a4,eB,eta_,Dv,et=m
        if eta_: continue
        xi=max(xi,eXi)
        c=(int(n)*pow(int(dn),-1,p))%p
        if c: 
            k=(eX,a1,a2,a3,a4,eB); d[k]=(d.get(k,0)+c)%p
    P=ctx.from_dict({k:v for k,v in d.items() if v})
    q,r=divmod(P,G0**(j+1))
    # strip X powers
    e=0
    while q!=0 and all(m[0]>0 for m in q.to_dict()): 
        q=ctx.from_dict({(m[0]-1,)+m[1:]:c for m,c in q.to_dict().items()}); e+=1
    print('j',j,'terms',len(P),'maxXi',xi,'remainder zero:',r==0,'R terms',len(q),'X^e stripped',e,'degX',q.degrees()[0] if q!=0 else None,'degU',q.degrees()[5] if q!=0 else None)
    out[j]=(e,{k:int(v) for k,v in q.to_dict().items()})
pickle.dump(out,open('Rgen.pkl','wb'))
R2=out[2][1]
print('R2:',sorted(R2.items())[:40])
