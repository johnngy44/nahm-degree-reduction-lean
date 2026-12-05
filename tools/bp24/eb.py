# E-B: coefficient of A4^(2j) in KA_j (A1=A2=A3=0), mod 7, at Bp = Bbar, ta = 0: Laurent polys in X.
import sys, json
sys.path.insert(0,'/home/claude/part22')
from common import load
from flint import nmod_poly
p=7
def kappa(j,Bp):
    KA=load('/home/claude/part21/KA%d.pkl'%j)
    out={}
    for m,(n,dn) in KA.items():
        X,Xi,A1,A2,A3,A4,eB,eta_,Dv,et=m
        assert Dv==0 and et==0
        if A1 or A2 or A3: continue
        assert A4==2*j, m
        if eta_: continue          # ta = 0
        c=(int(n)*pow(int(dn),-1,p))%p
        c=c*pow(Bp,eB,p)%p
        if c: out[X-Xi]=(out.get(X-Xi,0)+c)%p
    return {k:v for k,v in out.items() if v}
res={}
for z,Bp in [(0,0),(1,6)]:
    polys=[]
    for j in [1,2,3,4]:
        k=kappa(j,Bp)
        lo=min(k) if k else 0
        coeffs=[k.get(lo+i,0) for i in range(max(k)-lo+1)] if k else []
        print('z',z,'j',j,'lowest exp',lo,'coeffs',coeffs)
        res['%d_%d'%(z,j)]=(lo,coeffs)
        if j>=2: polys.append(nmod_poly(coeffs,p))
    g=polys[0]
    for q in polys[1:]: g=g.gcd(q)
    print('  gcd(j=2,3,4) =',g, ' factors', g.factor())
    g23=polys[0].gcd(polys[1]); print('  gcd(j=2,3) =',g23.factor())
json.dump(res,open('kappa.json','w'))
