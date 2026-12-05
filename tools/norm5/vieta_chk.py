from sympy import symbols, expand
c3,c2,c1,c0,h1,h2,h3,h4,l,m,s = symbols('c3 c2 c1 c0 h1 h2 h3 h4 l m s')
q = lambda z: c3*z**3 + c2*z**2 + c1*z + c0
r1, r2, r3 = q(h1), q(h2), q(h3)
A12 = c3*(h1**2 + h1*h2 + h2**2) + c2*(h1+h2) + c1
A13 = c3*(h1**2 + h1*h3 + h3**2) + c2*(h1+h3) + c1
B = c3*(h1+h2+h3) + c2
print(expand((h1-h2)*A12 - (r1 - r2)))            # e for A12
print(expand((h1-h3)*A13 - (r1 - r3)))
print(expand((h2-h3)*B - (A12 - A13)))            # e for B
print(expand((c2 - (-(c3*(h1+h2+h3)))) - B))      # goal 1
print(expand((c1 - c3*(h1*h2+h1*h3+h2*h3)) - (A12 - (h1+h2)*B)))   # goal 2
print(expand((c0 - (-(c3*(h1*h2*h3)))) - (r1 - h1**2*B - h1*(A12 - (h1+h2)*B))))   # goal 3
# four roots: v2 - w2 = c3 (h3 - h4)
v2 = c2 - (-(c3*(h1+h2+h3))); w2 = c2 - (-(c3*(h1+h2+h4)))
print(expand(c3*(h3-h4) - (v2 - w2)))
# key
Qs = -(c3*m**3) + c2*m**2*l - c1*m*l**2 + c0*l**3
Gc = -((l*s+m)**2*Qs)
lhs = c3*((l*h1+m)*((l*h2+m)*(l*h3+m))*(l*s+m)**2)
V2 = c2 - (-(c3*(h1+h2+h3))); V1 = c1 - c3*(h1*h2+h1*h3+h2*h3); V0 = c0 - (-(c3*(h1*h2*h3)))
print(expand(lhs - Gc - (((l*s+m)**2*(m**2*l))*V2 - ((l*s+m)**2*(m*l**2))*V1 + ((l*s+m)**2*l**3)*V0)))
# p3, p4 termwise with hD: h*(d+Y) - b^2
h,d,Y,b = symbols('h d Y b')
hD = h*(d+Y) - b**2
print(expand((-d*h + b**2) - (1*h+0)*Y - (-1)*hD))
print(expand(((1-d)*h + b**2) - (1*h+0)*(1+Y) - (-1)*hD))
