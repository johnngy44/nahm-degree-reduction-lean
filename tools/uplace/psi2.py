import os, sys, time, pickle
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'family_one'))
import count as M
import sympy as sp
nv = 8   # z1 z2 X Y h tau B C
t0=time.time()
res = M.PsiL(nv, M.const(nv,1), M.neg(M.var(nv,4)), M.var(nv,5), M.var(nv,6), M.var(nv,7), M.var(nv,2), M.var(nv,3), 2)
print(type(res), len(res) if hasattr(res,'__len__') else '')
P2 = res[0][2] if isinstance(res,tuple) else res[2]
print('Psi2 terms', len(P2), 'time', time.time()-t0)
pickle.dump(P2, open('psi2.pkl','wb'))
from fractions import Fraction
dens = set(); maxBC = 0; bcdeg = {}
for m,c in (P2.items() if isinstance(P2,dict) else P2):
    c = Fraction(c)
    dens.add(c.denominator)
    a, cc = m[6], m[7]
    maxBC = max(maxBC, a+cc)
print('denominators', sorted(dens)[:20], 'max shift degree', maxBC)
print('any den divisible by 7:', any(d % 7 == 0 for d in dens))
