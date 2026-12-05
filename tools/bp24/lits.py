# Verify: KA_j specialized (A1 -> ab*A3, A2 -> bb*A3, Bp -> Bbar, ta -> 0) == literal (mod 7), j = 1,2,3.
import sys
sys.path.insert(0,'/home/claude/part22')
from common import load
from flint import fmpq_mpoly_ctx, fmpq, Ordering
ctx=fmpq_mpoly_ctx.get(['X','Xi','T','S'],Ordering.lex)
X,Xi,T,S=ctx.gens(); one=ctx.from_dict({(0,0,0,0):fmpq(1)})
def spec(j,ab,bb,Bp):
    KA=load('/home/claude/part21/KA%d.pkl'%j)
    acc={}
    for m,(n,dn) in KA.items():
        eX,eXi,A1,A2,A3,A4,eB,eta_,Dv,et=m
        assert Dv==0 and et==0
        if eta_: continue
        c=fmpq(int(n),int(dn))*fmpq(ab)**A1*fmpq(bb)**A2*fmpq(Bp)**eB
        if c==0: continue
        k=(eX,eXi,A1+A2+A3,A4)
        acc[k]=acc.get(k,fmpq(0))+c
    return ctx.from_dict({k:v for k,v in acc.items() if v!=0})
def lit(z,j):
    if z==0:
        G=S+X*T; l=X+2*one; e=S*(-2*X+5*one)+T*(X**2-3*X)
        if j==1: return -3*X**4*G**2
        if j==2: return X**7*S*l*G**3
        if j==3: return 2*X**10*S*(-2*G+l*e)*G**4
    else:
        G=S*X+T*(X+one)**2; l=X-one; e=S*(-2*X**2)+T*(X**3-X**2+2*X+4*one)
        if j==1: return -3*(X+one)**2*G**2
        if j==2: return X*S*l*(X+one)**3*G**3
        if j==3: return 2*X*S*(-2*G+l*e)*(X+one)**4*G**4
ok=True
for z,(ab,bb,Bp) in [(0,(0,0,0)),(1,(1,-1,-1))]:
    for j in [1,2,3]:
        sp=spec(j,ab,bb,Bp); d=sp-lit(z,j)
        bad=[(m,c) for m,c in d.to_dict().items() if int(c.q)%7==0 or int(c.p)%7!=0]
        xi=[m for m in sp.to_dict() if m[1]>0]
        print('z',z,'j',j,'spec terms',len(sp),'diff terms',len(d),'bad',len(bad),'Xi terms in spec',len(xi), 'maxden', max(int(c.q) for c in sp.to_dict().values()))
        ok&=not bad
print('ALL OK' if ok else 'MISMATCH')
