# Soft point: one-variable reduction of the Nahm equations at a base solution.
# G(s) = 1 + Y - Y (1 - X s)^{e1} (1+s)^{e2} - (1 - X s)^{e3} (1+s)^{e4}
# e1 = 1/b, e2 = -a/b, e3 = d/b, e4 = b - a d/b.
from sympy import *
a,b,d,X,Y,s,h,D = symbols('a b d X Y s h D')
e1, e2, e3, e4 = 1/b, -a/b, d/b, b - a*d/b
def binom(c, n):
    r = Integer(1)
    for i in range(n):
        r = r*(c-i)/(i+1)
    return r
def B(c, z, N=4):
    return sum(binom(c,n)*z**n for n in range(N+1))
G = 1 + Y - Y*B(e1, -X*s)*B(e2, s) - B(e3, -X*s)*B(e4, s)
G = expand(G)
g = [simplify(G.coeff(s, n)) for n in range(4)]
print('g0', g[0])
print('g1', factor(g[1]))
# substitute X = h - a, Y = (b^2 + D)/h - d
sub = {X: h-a, Y: (b**2 + D)/h - d}
qh = d*(d-1)*h**3 - b**2*(b+2*d-1)*h**2 + b**3*(2*a-1+b)*h - b**3*a*(a-1)
dq = diff(qh, h)
for n in (1,2,3):
    gn = together(g[n].subs(sub))
    num, den = fraction(gn)
    num = expand(num)
    print('n',n,'den', factor(den))
    P = Poly(num, D)
    c0 = P.coeff_monomial(1)
    print('  D^0 part factor:', factor(c0))
    if n>=2:
        qq, rr = div(Poly(c0, h), Poly(qh, h))
        print('  rem mod q:', factor(rr.as_expr()), ' quo:', factor(qq.as_expr()))
