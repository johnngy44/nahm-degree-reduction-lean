# Re-read the emitted literals and replay the identities checked in TData.lean, with python-flint.
import re, sys, pickle, flint
from fractions import Fraction as Fr
src=open(sys.argv[1]).read()
lits={}
for m in re.finditer(r'def (R\d_\d+) : QPoly := ofString 8\n  "((?:[^"])*)"',src):
    body=m.group(2).replace('\\\n    ','')
    terms=[]
    for t in body.split(';'):
        w=t.split()
        assert len(w)==10, w
        terms.append((tuple(int(x) for x in w[:8]),Fr(int(w[8]),int(w[9]))))
    lits[m.group(1)]=terms
ctx=flint.fmpq_mpoly_ctx.get(['z1','z2','X','Y','h','t','B','C'],'lex')
z1,z2,X,Y,h,t,B,C=ctx.gens()
one=ctx.from_dict({(0,)*8:1})
H1=one+X; Dq=H1*(t+Y)-h*h; Wq=H1*C+h*B
def Q(c): return flint.fmpq(c.numerator,c.denominator)
def subWH(terms):
    r=ctx.from_dict({})
    for m,c in terms:
        assert m[0]==0 and m[2]==0 and m[7]==0
        r+=Q(c)*h**m[4]*t**m[5]*B**m[6]*Wq**m[1]*H1**m[3]
    return r
def hornerL(u,gs):
    r=ctx.from_dict({})
    for g in reversed(gs): r=g+u*r
    return r
qq=t*(t-one); DW=Dq*Wq
P2Q=flint.fmpq(1,48)*H1**8*hornerL(DW,[15*H1**6*qq**4,-30*H1**4*qq**3,24*H1**2*qq**2,-8*qq])
P3Q=flint.fmpq(1,1152)*H1**13*qq**2*hornerL(DW,[1105*H1**8*qq**4,-2160*H1**6*qq**3,1800*H1**4*qq**2,-768*H1**2*qq,144*one])
S1Q=Dq**3*flint.fmpq(1,2)*B**2*H1**3
class P(pickle.Unpickler):
    def find_class(self,m,n):
        if (m,n)==('flint.types.fmpz','fmpz'): return flint.fmpz
        raise pickle.UnpicklingError('refused')
psi=P(open(sys.argv[2],'rb')).load()
def poly(d): return ctx.from_dict({tuple(int(e) for e in k):flint.fmpq(int(v[0]),int(v[1])) for k,v in d.items()})
for j,a,extra in ((1,4,S1Q),(2,8,P2Q),(3,12,P3Q)):
    names=sorted([k for k in lits if k.startswith(f'R{j}_')],key=lambda s:int(s.split('_')[1]))
    rhs=hornerL(Dq,[subWH(lits[n]) for n in names])+extra
    lhs=H1**a*poly(psi[j])
    print(j,'identity holds:',lhs==rhs,'terms',len(lhs))
# term conditions
def okterm(j,l,m):
    v,e,i,f,u=m[1],m[3],m[4],m[5],m[6]
    c1 = l>=2*u+v
    if j==1: return c1 and u<=1 and u+v<=2
    nonprin = not (i==0 and u==0 and l==v)
    if j==2: return c1 and nonprin and u+v<=3
    return c1 and nonprin
for n,terms in lits.items():
    j=int(n[1]); l=int(n.split('_')[1])
    assert all(okterm(j,l,m) for m,c in terms), n
    assert all(c.denominator%7!=0 for m,c in terms), n
print('term conditions ok; max v',max(m[1] for ts in lits.values() for m,c in ts),'max e',max(m[3] for ts in lits.values() for m,c in ts))
