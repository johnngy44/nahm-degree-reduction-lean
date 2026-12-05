# The exact conic (Section 24.10): on XY = 1 with a = t z^2, b = 1 + t z, d = t,
# N4c(X, 1, tX+1, tz^2+X, t w^2, 1+tz, B, C, 1) = X t^2 w^2 P0(w),  X = z + w.
import re
from sympy import symbols, Rational, expand, Poly, factor, cancel
src = open('NahmDR/M24.lean', encoding='utf-8').read()
def body(name):
    i = src.index('def ' + name + ' ')
    j = src.index(':=', i) + 2
    k = src.index('\n\n', j)
    return src[j:k]
def to_py(s):
    s = s.replace('^', '**')
    s = re.sub(r'(?<![\w.])(\d+)(?![\w.])', r'Rational(\1)', s)
    return ' '.join(s.split())
X, YN, h, A, Dp, b, B, C, U, V, q = symbols('X YN h A Dp b B C U V q')
env = dict(X=X, YN=YN, h=h, A=A, Dp=Dp, b=b, B=B, C=C, U=U, V=V, q=q, Rational=Rational)
N4c = eval(to_py(body('N4c')), env)
t, z, w, r = symbols('t z w r')
Xv = z + w
val = N4c.subs({X: Xv, YN: 1, h: t*Xv + 1, A: t*z**2 + Xv, Dp: t*w**2, b: 1 + t*z, U: B, V: C, q: 1}, simultaneous=True)
val = expand(val)
quo, rem = Poly(val, w).div(Poly(expand(Xv*t**2*w**2), w))
print('rem', rem)
P0 = quo.as_expr()
P0p = Poly(P0, w)
print('deg', P0p.degree())
cs = P0p.all_coeffs()[::-1]
for i, c in enumerate(cs):
    print(i, factor(c))
P = P0 - 24*t*r*w**4
print('P(0) - 36 z^2 (z+1)^2 (1+tz):', expand(P.subs(w, 0) - 36*z**2*(z+1)**2*(1+t*z)))
import pickle
print('terms of substituted N4c:', len(Poly(val, t, z, w, B, C).terms()))
# per-term sizes
terms = []
import sympy
N4c_terms = sympy.Add.make_args(N4c)
tot = 0
for T in N4c_terms:
    v = expand(T.subs({X: Xv, YN: 1, h: t*Xv + 1, A: t*z**2 + Xv, Dp: t*w**2, b: 1 + t*z, U: B, V: C, q: 1}, simultaneous=True))
    n = len(Poly(v, t, z, w, B, C).terms()); tot += n
print('sum of expanded sizes:', tot, 'number of summands', len(N4c_terms))
print(sympy.srepr(cs[2])[:10])
for i,c in enumerate(cs): print(i, c)
