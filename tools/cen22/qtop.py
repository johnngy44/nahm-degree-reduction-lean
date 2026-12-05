# The leading forms Q_{j,j+1} = top_j / D^{j+1} (j <= 5) as polynomials in X, Y, a, b, d, u, v; writes Qtop.pkl.
# Run: python3 -I qtop.py   (needs python-flint and ../univ5/univ5all.pkl, written by ../univ5/univ5_all.py)
import os,pickle,sys,itertools,time
from fractions import Fraction as F
from flint import fmpq_mpoly_ctx, Ordering, fmpq, nmod_poly
class R(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
P=R(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','univ5','univ5all.pkl'),'rb')).load()
ctx=fmpq_mpoly_ctx.get(['X','Y','a','b','d','u','v'],Ordering.lex)
X,Y,a,b,d,u,v=ctx.gens()
def pnc(k):
    l=[0,1]
    for _ in range(k):
        dl=[i*c for i,c in enumerate(l)][1:]
        l=[x+y for x,y in itertools.zip_longest([0]+dl,[0,0]+dl,fillvalue=0)]
    return l
def Pk(k,t): return sum(c*t**i for i,c in enumerate(pnc(k)))
D=(a+X)*(d+Y)-b*b
sub={2:D,3:d+Y,4:-b,5:a+X,6:u,7:v}
for k in range(11): sub[8+k]=Pk(k,X); sub[19+k]=Pk(k,Y)
def part(j,i,lower):
    acc=ctx.from_dict({})
    cache={}
    for m,(p,q) in P[j].items():
        if m[6]+m[7]!=i: continue
        t=ctx.from_dict({(0,)*7:fmpq(p,q)})
        for idx,e in enumerate(m):
            if e:
                ee=e-(lower if idx==2 else 0)
                assert ee>=0
                if ee:
                    key=(idx,ee)
                    if key not in cache: cache[key]=sub[idx]**ee
                    t=t*cache[key]
        acc+=t
    return acc
t0=time.time()
Q={j:part(j,j+1,j+1) for j in range(1,6)}   # Q_{j,j+1} = top_j / D^{j+1}
print('Q sizes',{j:len(Q[j]) for j in Q},'%.1fs'%(time.time()-t0))
print('Q12 =',Q[1])
pickle.dump({j:{tuple(int(e) for e in m):(int(c.p),int(c.q)) for m,c in Q[j].to_dict().items()} for j in Q},open('Qtop.pkl','wb'))
