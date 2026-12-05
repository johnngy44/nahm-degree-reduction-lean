import pickle, time
from flint import fmpq_mpoly_ctx, fmpq, Ordering
P=pickle.load(open('psi4.pkl','rb'))
ctx=fmpq_mpoly_ctx.get(['B','C','X','Y'],Ordering.lex)
B,C,X,Y=ctx.gens()
one=ctx.from_dict({(0,0,0,0):fmpq(1)})
G=X*Y-one
out={}
for j in range(1,5):
    d={}
    for m,(nu,de) in P[j-1].items():
        if m[0]!=0 or m[2]!=0: continue   # a=0,d=0
        key=(m[3],m[4],m[5],m[6]); d[key]=d.get(key,fmpq(0))+fmpq(nu,de)   # b=1
    p=ctx.from_dict({k:v for k,v in d.items() if v!=0})
    q,r=divmod(p,G**(2*j))
    print(j,len(p),'rem zero',r.is_zero(),'Xi terms',len(q),'nonint',sum(1 for c in q.coeffs() if int(c.q)%7==0))
    out[j]={tuple(int(e) for e in m):(int(c.p),int(c.q)) for m,c in zip(q.monoms(),q.coeffs())}
pickle.dump(out,open('xi.pkl','wb'))
