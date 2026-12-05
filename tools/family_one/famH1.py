import count as M, sympy as sp
from fractions import Fraction as Fr
X,Y,t,B,C,r = sp.symbols('X Y tau B C r')
def tosym(poly, names):
    return sp.expand(sum(sp.Rational(c.numerator,c.denominator)*sp.Mul(*[n**e for n,e in zip(names,m)]) for m,c in poly.items()))
nv=7  # z1 z2 X Y tau B C
res = M.PsiL(nv,M.const(nv,1),M.const(nv,-1),M.var(nv,4),M.var(nv,5),M.var(nv,6),M.var(nv,2),M.var(nv,3),1)[0][1]
P = tosym(res,[1,1,X,Y,t,B,C])
P1 = sp.factor(sp.expand(((1-X)**3*P).subs(Y, X/(1-X))))
P1 = sp.expand(sp.cancel(P1))
DN = sp.expand((1-X)*((1+X)*(t+X/(1-X))-1)); DN=sp.expand(sp.cancel(DN))
print('DN =', sp.factor(DN))
FH = sp.Poly(sp.expand(P1 - r*DN**3), X)
print('H degree', FH.degree())
for i,c in enumerate(reversed(FH.all_coeffs())): print('  c%d ='%i, sp.factor(c))
