import os, sys, pickle
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'family_one'))
import count as M
import sympy as sp
from fractions import Fraction
nv = 8
res = M.PsiL(nv, M.const(nv,1), M.neg(M.var(nv,4)), M.var(nv,5), M.var(nv,6), M.var(nv,7), M.var(nv,2), M.var(nv,3), 2)
L = res[0]
P1, P2 = L[1], L[2]
def items(P): return list(P.items()) if isinstance(P,dict) else list(P)
X,Y,h,t = sp.symbols('X Y h tau')
def split(P, maxdeg):
    out = {}
    for m,c in items(P):
        assert m[0]==0 and m[1]==0, 'z in Psi'
        a, cc = m[6], m[7]
        assert a+cc <= maxdeg
        out.setdefault((a,cc), {})
        key = tuple(m[:6])
        out[(a,cc)][key] = out[(a,cc)].get(key,0) + Fraction(c)
    return out
S2 = split(P2, 3); S1 = split(P1, 2)
print('Psi1 terms', len(items(P1)), {k: len(v) for k,v in sorted(S1.items())})
print('Psi2 split', {k: len(v) for k,v in sorted(S2.items())})
def tosym(d):
    return sp.expand(sum(sp.Rational(c.numerator,c.denominator)*X**m[2]*Y**m[3]*h**m[4]*t**m[5] for m,c in d.items()))
main30 = -X*(1+X)**4*(t+Y)**6/6
main03 = -Y*(1+Y)*(1+X)**6*(t+Y)**3/6
R30 = sp.expand(sp.cancel((tosym(S2[(3,0)]) - main30)/h))
R03 = sp.expand(sp.cancel((tosym(S2[(0,3)]) - main03)/h))
for nm,R in [('R30',R30),('R03',R03)]:
    p = sp.Poly(R, X,Y,h,t); assert all(sp.Rational(c).q % 7 != 0 for c in p.coeffs())
    print(nm, 'terms', len(p.terms()))
def todict(expr):
    p = sp.Poly(expr, X,Y,h,t)
    return {(0,0)+tuple(mon): Fraction(int(sp.Rational(c).p), int(sp.Rational(c).q)) for mon,c in p.terms()}
def tostring(d):
    terms = []
    for m,c in sorted(d.items(), reverse=True):
        if c == 0: continue
        terms.append(' '.join(map(str,m)) + f' {c.numerator} {c.denominator}')
    return ';'.join(terms)
data = {}
for k,v in S2.items(): data[('P2',)+k] = tostring(v)
for k,v in S1.items(): data[('P1',)+k] = tostring(v)
data[('R30',)] = tostring(todict(R30)); data[('R03',)] = tostring(todict(R03))
pickle.dump(data, open('split_strings.pkl','wb'))
print('total chars', sum(len(s) for s in data.values()))
print('all dens 7-free:', all(Fraction(c).denominator % 7 for P in (P1,P2) for m,c in items(P)))
