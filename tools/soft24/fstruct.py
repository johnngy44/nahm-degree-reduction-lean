import pickle
from collections import defaultdict
from flint import fmpq_mpoly_ctx, fmpq, Ordering
from load import load
T0=load('T24.pkl')
T={j:{tuple(int(x) for x in m):(int(c[0]),int(c[1])) for m,c in v.items()} for j,v in T0.items()}
pickle.dump(T,open('T24i.pkl','wb'))
names=['a','bp','d','h','hi','D','Z','V','p']
ctx=fmpq_mpoly_ctx.get(names,Ordering.lex)
a,bp,d,h,hi,D,Z,V,p=ctx.gens()
F=(2*h+1)*a+(h-h*h)*bp-(h**3+2*h*h)*d
G={}
for j in (2,3,4):
    rec=defaultdict(dict)
    for m,(cn,cd) in T[j].items():
        r=(m[0]+m[1]+m[2],m[5],m[6],m[8]); rec[r][(m[0],m[1],m[2],m[3],m[4],0,0,m[7],0)]=fmpq(cn,cd)
    G[j]={}
    for r,dd in sorted(rec.items()):
        c=ctx.from_dict(dd); q,rm=divmod(c,F**r[0])
        ok=rm.is_zero() and all(mm[0]==mm[1]==mm[2]==0 for mm in q.to_dict())
        G[j][r]=q if ok else None
        print(j,r,'F^n * g(h,V):',ok, (q.factor() if ok else ''))
pickle.dump({j:{r:{m:(int(c.p),int(c.q)) for m,c in g.to_dict().items()} for r,g in G[j].items()} for j in G},open('G24.pkl','wb'))
