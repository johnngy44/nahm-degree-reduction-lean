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
G = expand(1 + Y - Y*B(e1, -X*s)*B(e2, s) - B(e3, -X*s)*B(e4, s))
g = [G.coeff(s, n) for n in range(4)]
sub = {X: h-a, Y: (b**2 + D)/h - d}
qh = d*(d-1)*h**3 - b**2*(b+2*d-1)*h**2 + b**3*(2*a-1+b)*h - b**3*a*(a-1)
dq = diff(qh, h)
g3 = together(g[3].subs(sub)); num, den = fraction(g3); num = expand(num)
N3 = Poly(num, D).coeff_monomial(1)
print('den', factor(den))
# try N3 = (k0 + k1 h) q + c (h-a)(h-a+1) q'
k0,k1,c = symbols('k0 k1 c')
expr = expand(N3 - (k0 + k1*h)*qh - c*(h-a)*(h-a+1)*dq)
eqs = Poly(expr, h).all_coeffs()
sol = solve(eqs, [k0,k1,c], dict=True)
print(sol)
if sol:
    for k,v in sol[0].items(): print(k, factor(v))
# D-linear parts: also print g2 fully as -q/(2 b^2 h) + D * R2
g2 = together(g[2].subs(sub)); n2, d2 = fraction(g2); n2 = expand(n2)
P2 = Poly(n2, D)
print('g2 den', factor(d2), 'deg in D', P2.degree())
print('g2 D^1 coeff:', factor(P2.coeff_monomial(D)))
