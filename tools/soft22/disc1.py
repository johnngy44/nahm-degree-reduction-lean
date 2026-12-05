# kappa * disc = A(h) q + B(h) q'  with A, B in Z[c0..c3][h]
from sympy import *
from itertools import combinations_with_replacement
c0,c1,c2,c3,h = symbols('c0 c1 c2 c3 h')
q = c3*h**3 + c2*h**2 + c1*h + c0
dq = diff(q,h)
disc = c2**2*c1**2 - 4*c3*c1**3 - 4*c2**3*c0 - 27*c3**2*c0**2 + 18*c3*c2*c1*c0
cs = [c0,c1,c2,c3]
mons3 = [Mul(*t) for t in combinations_with_replacement(cs,3)]
unk = []
def form(name):
    us = symbols(f'{name}_0:{len(mons3)}')
    unk.extend(us)
    return sum(u*m for u,m in zip(us,mons3))
for degA, degB in ((1,2),(2,3)):
    unk.clear()
    A = sum(form(f'A{i}')*h**i for i in range(degA+1))
    B = sum(form(f'B{i}')*h**i for i in range(degB+1))
    kap = symbols('kap')
    expr = expand(A*q + B*dq - kap*disc)
    P = Poly(expr, h, *cs)
    eqs = [co for co in P.coeffs()]
    sol = solve(eqs, unk + [kap], dict=True)
    print(degA, degB, 'solutions:', len(sol))
    if sol:
        s = sol[0]
        free = set()
        for v in s.values(): free |= v.free_symbols
        print(' free:', free)
        # choose kap = smallest giving integer coefficients; set other free symbols to 0
        sub0 = {f:0 for f in free if f != kap}
        As = expand(A.subs(s).subs(sub0)); Bs = expand(B.subs(s).subs(sub0))
        print(' A =', As); print(' B =', Bs)
        break
