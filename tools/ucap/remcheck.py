import pickle, io, sympy as sp
from fractions import Fraction as Fr
class R(pickle.Unpickler):
    def find_class(self, m, n):
        if (m,n) in {('flint.types.fmpz','fmpz'),('flint.types.fmpq','fmpq')}:
            import flint; return getattr(flint, n)
        raise pickle.UnpicklingError('blocked %s.%s'%(m,n))
import sys
# argument: the pickle of [Psi_0..Psi_3] at general h written by tools/tplace/run8.py
P=R(open(sys.argv[1],'rb')).load()
X,Y,h,t,B,C=sp.symbols('X Y h t B C')
D0=(1+X)*(t+Y)
main={1: B**2*(1+X)**2*(t+Y)**3/2 + C**2*(1+X)**3*(t+Y)**2/2,
      2: -B**3*X*(1+X)**4*(t+Y)**6/6 - C**3*Y*(1+Y)*(1+X)**6*(t+Y)**3/6,
      3: B**4*X*(X-1)*(1+X)**6*(t+Y)**9/24 - C**4*Y*(Y+1)*(-Y**2+2*Y*t-2*Y+t)*(1+X)**9*(t+Y)**4/24}
for j in (1,2,3):
    d={}
    for m,(p,q) in P[j].items():
        m=tuple(int(e) for e in m); d[m]=Fr(p,q)
    mp=sp.Poly(sp.expand(main[j]),X,Y,h,t,B,C)
    for mon,c in mp.terms():
        key=(0,0)+tuple(mon)
        d[key]=d.get(key,Fr(0))-Fr(int(c.p),int(c.q))
    d={k:v for k,v in d.items() if v!=0}
    bad=[(k,v) for k,v in d.items() if v.denominator%7==0 or not (k[6]+k[7]<=j or (k[6]+k[7]==j+1 and k[4]>=1)) or k[0] or k[1]]
    print(j,'Psi terms',len(P[j]),'Delta terms',len(d),'bad',len(bad),bad[:3], 'maxdeg',max(k[6]+k[7] for k in d))
