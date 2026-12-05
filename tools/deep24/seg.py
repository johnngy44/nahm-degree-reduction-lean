import pickle, sys
from flint import fmpq_mpoly_ctx, fmpq, Ordering
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
names=['a','bp','d','h','hi','D','Z','V','p','x','y']
ctx=fmpq_mpoly_ctx.get(names,Ordering.lex)
a,bp,d,h,hi,D,Z,V,p,x,y=ctx.gens()
one=ctx.from_dict({(0,)*11:fmpq(1)})
F=(2*h+1)*a+(h-h*h)*bp-(h**3+2*h*h)*d
for j in (2,3):
    S=R_(open('seg%d_exact.pkl'%j,'rb')).load()['seg']
    print('j',j)
    for i in range(j+2):
        part=ctx.from_dict({m:fmpq(c[0],c[1]) for m,c in S.items() if m[5]==i and m[8]==j+1-i})
        # divide by D^i p^(j+1-i)
        q=ctx.from_dict({tuple(list(m[:5])+[0]+list(m[6:8])+[0,0,0]):c for m,c in part.to_dict().items()})
        Fn=F**(2*j-i)
        # multiply by hi^k to clear? work with h, hi as independent: q = c * F^n ; try exact division
        ok=False
        try:
            quo,rem=divmod(q,Fn)
            ok=rem.is_zero()
        except Exception as e:
            print('  div error',e)
        if ok:
            f=quo.factor()
            print('  i',i,'terms',len(part),'coef = F^%d *'%(2*j-i), f[0], [(str(g),e) for g,e in f[1]])
        else:
            print('  i',i,'terms',len(part),'NOT divisible by F^n; rem terms',len(rem))
