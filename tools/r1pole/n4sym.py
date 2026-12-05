from sympy import symbols, Rational as R, cancel, expand, together, fraction
X, YN, h1, A1, Dp, b, B, C, q, U, V = symbols('X YN h1 A1 Dp b B C q U V')
def lamOne(s11, s12, s22, B, C, X, Y):
    p = X*(1+X)/6; qq = Y*(1+Y)/6; g1 = B + X/2; g2 = C + Y/2
    return (-(X*(1+X)*(1+2*X))/8*s11**2 + X*(1+X)/4*s11 - X/12
        - Y*(1+Y)*(1+2*Y)/8*s22**2 + Y*(1+Y)/4*s22 - Y/12
        + (15*p**2*s11**3 + 15*qq**2*s22**3 + 2*p*qq*(9*s11*s12*s22 + 6*s12**3)
           + g1**2*s11 + g2**2*s22 + 2*g1*g2*s12
           - 6*p*g1*s11**2 - 6*p*g2*s11*s12 - 6*qq*g1*s12*s22 - 6*qq*g2*s22**2)/2)
lhs = X*Dp**3*lamOne(h1/Dp, -(b*X)/Dp, A1*X/Dp, B, C, X, YN/X)
p = X*(1+X)/6
g1 = B + X/2
G = 2*X*C + YN
Lam = (-R(1,8)*X*X*(1+X)*(1+2*X)*h1**2*Dp + R(1,4)*X*X*(1+X)*h1*Dp**2 - R(1,12)*X*X*Dp**3
       - R(1,8)*YN*(X+YN)*(X+2*YN)*A1**2*Dp + R(1,4)*YN*(X+YN)*A1*Dp**2 - R(1,12)*YN*Dp**3
       + R(15,2)*X*p*p*h1**3 + R(15,72)*YN**2*(X+YN)**2*A1**3
       + R(1,6)*X*p*YN*(X+YN)*(-9*b*h1*A1 - 6*b**3*X)
       + R(1,2)*X*g1**2*h1*Dp**2 + R(1,8)*G**2*A1*Dp**2 - R(1,2)*g1*G*b*X*Dp**2
       - 3*X*p*g1*h1**2*Dp + R(3,2)*p*G*h1*b*X*Dp + R(1,2)*YN*(X+YN)*g1*b*A1*X*Dp
       - R(1,4)*YN*(X+YN)*G*A1**2*Dp)
print('Lambda check:', cancel(together(lhs - Lam)))
# second step: 24 q^2 Lam(B = U/q, C = V/q) = N4expr
G1 = U + q*X/2; G2 = 2*X*V + q*YN
N4e = 24*(q**2*(-R(1,8))*X*X*(1+X)*(1+2*X)*h1**2*Dp + q**2*R(1,4)*X*X*(1+X)*h1*Dp**2 + q**2*(-R(1,12))*X*X*Dp**3
       + q**2*(-R(1,8))*YN*(X+YN)*(X+2*YN)*A1**2*Dp + q**2*R(1,4)*YN*(X+YN)*A1*Dp**2 + q**2*(-R(1,12))*YN*Dp**3
       + q**2*R(15,2)*X*p*p*h1**3 + q**2*R(15,72)*YN**2*(X+YN)**2*A1**3
       + q**2*R(1,6)*X*p*YN*(X+YN)*(-9*b*h1*A1 - 6*b**3*X)
       + R(1,2)*X*G1**2*h1*Dp**2 + R(1,8)*G2**2*A1*Dp**2 - R(1,2)*G1*G2*b*X*Dp**2
       - 3*q*X*p*G1*h1**2*Dp + R(3,2)*q*p*G2*h1*b*X*Dp + R(1,2)*q*YN*(X+YN)*G1*b*A1*X*Dp
       - R(1,4)*q*YN*(X+YN)*G2*A1**2*Dp)
print('N4e check:', cancel(together(24*q**2*Lam.subs({B: U/q, C: V/q}) - N4e)))
