import sys, pickle, itertools, json
from fractions import Fraction as Fr
from flint import fmpq_mpoly_ctx, fmpq, Ordering, nmod_poly
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
P5=R_(open('/home/claude/part20/univ5all.pkl','rb')).load()
z=int(sys.argv[1]); l0=0 if z==0 else -1; bp0=0 if z==0 else -1
ctx=fmpq_mpoly_ctx.get(['X','Xi','Q','ea','eb','eR'],Ordering.lex)
X,Xi,Q,ea,eb,eR=ctx.gens(); one=ctx.from_dict({(0,)*6:fmpq(1)}); zero=0*one
def tr(p):
    out={}
    for m,c in p.to_dict().items():
        m=list(m); k=min(m[0],m[1]); m[0]-=k; m[1]-=k
        if m[2]+m[3]+m[4]+m[5]>1: continue
        m=tuple(m); out[m]=out.get(m,0)+c
    return ctx.from_dict({mm:c for mm,c in out.items() if c!=0})
A=[l0*l0*one+ea, l0*one+eb, one, Q]
rows=[]
for j in (1,2,3,4):
    KA=R_(open('KA%d.pkl'%j,'rb')).load()
    acc=zero
    for m,(p,q) in KA.items():
        # m: X Xi A1 A2 A3 A4 Bp ta Dv eta
        if m[7]>0: continue          # ta -> 0
        if m[6]>0 and bp0==0: continue
        c=fmpq(int(p),int(q))*(bp0**m[6] if m[6] else 1)
        f=c*X**m[0]*Xi**m[1]
        for k in range(4):
            for _ in range(m[2+k]): f=tr(f*A[k])
        acc+=f
    acc=tr(acc)
    if j==1:
        d0=Xi*(l0*l0*one+ea)+X+Q-2*(l0*one+eb)
        acc=tr(acc - tr((fmpq(1,2)*one+eR)*tr(X**3*tr(tr(d0*d0)*d0))))
    lin={}
    for m,c in acc.to_dict().items():
        e=m[2:6]
        if sum(e)!=1: continue
        key=['n','La','Lb','LR'][e.index(1)]
        lin.setdefault(key,{}); lin[key][m[0]-m[1]]=lin[key].get(m[0]-m[1],0)+Fr(int(c.p),int(c.q))
    rows.append(lin)
# kbar from exact base (base2 style, Laurent): recompute quickly via base2 module output? use stored kbar json if exists
json.dump([{k:{str(e):[v.numerator,v.denominator] for e,v in d.items()} for k,d in r.items()} for r in rows],open('lin%d.json'%(z%7),'w'))
for i,r in enumerate(rows): print(i,{k:{e:str(v) for e,v in sorted(d.items())} for k,d in r.items()})
