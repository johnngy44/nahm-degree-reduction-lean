import sympy as sp
v,U,h,L,D0,B,C = sp.symbols('v U h L D0 B C')
X = h*v*U - 1; Y = (1-v)/v
def lamOne(s11,s12,s22,B,C,X,Y):
    p = X*(1+X)/6; q = Y*(1+Y)/6; g1 = B + X/2; g2 = C + Y/2
    return (-(X*(1+X)*(1+2*X))/8*s11**2 + X*(1+X)/4*s11 - X/12
        - Y*(1+Y)*(1+2*Y)/8*s22**2 + Y*(1+Y)/4*s22 - Y/12
        + (15*p**2*s11**3 + 15*q**2*s22**3 + 2*p*q*(9*s11*s12*s22 + 6*s12**3)
           + g1**2*s11 + g2**2*s22 + 2*g1*g2*s12
           - 6*p*g1*s11**2 - 6*p*g2*s11*s12 - 6*q*g1*s12*s22 - 6*q*g2*s22**2)/2)
lhs = v*h*D0**3*lamOne(L/(v*h*D0), 1/D0, v*U/D0, B, C, X, Y)
w = 1 - v
e00 = (-3*X*U*(1+2*X)*L**2*D0 + 6*h*v*X*U*L*D0**2 - 2*v*h*X*D0**3 - 3*w*(2-v)*U**2*h*D0
       + 6*w*U*h*D0**2 - 2*w*h*D0**3 + 5*X**2*U**2*L**3 + 5*w**2*h*U**3 + 6*X*h*U**2*L*w
       + 4*X*h**2*U*w + 3*X**2*L*D0**2 + 3*w**2*U*h*D0**2 + 6*X*w*h*D0**2 - 6*X**2*U*L**2*D0
       - 6*X*h*U*w*L*D0 - 6*w*X*U*h*D0 - 6*w**2*U**2*h*D0)
e10 = X*L*D0**2 + w*h*D0**2 - X*U*L**2*D0 - w*U*h*D0
qc = w*U*D0**2 + X*D0**2 - X*U*L*D0 - w*U**2*D0
rhs = B**2*(L*D0**2/2) + B*C*(h*v*D0**2) + C**2*(h*v**2*U*D0**2/2) + B*e10/2 + C*h*v*qc/2 + e00/24
print('free identity:', sp.simplify(sp.expand(sp.together(lhs - rhs))) == 0)
base = {v:0, U:1, h:0, L:1, D0:1}
print('e00 base', sp.expand(e00).subs(base), 'e10 base', sp.expand(e10).subs(base))
# hessDet relation and arguments
tau = sp.symbols('tau'); Lt = 1 + (tau-1)*v; Dt = U*Lt - h
hd = (1 + X)*(tau + Y) - h**2
print('hessDet = h D0:', sp.simplify(hd - h*Dt) == 0)
print('s11:', sp.simplify((tau+Y)/hd - Lt/(v*h*Dt)) == 0, 's12:', sp.simplify(h/hd - 1/Dt)==0, 's22:', sp.simplify((1+X)/hd - v*U/Dt)==0)
num = sp.fraction(sp.together(lhs))[0]
print('numerator terms after clearing:', len(sp.Poly(sp.expand(num), v,U,h,L,D0,B,C).terms()))
