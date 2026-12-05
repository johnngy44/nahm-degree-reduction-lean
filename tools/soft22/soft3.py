# Certificates for the Lean file Soft22.lean (checked as polynomial identities).
from sympy import *
a,b,d,X,Y,h = symbols('a b d X Y h')
A1,A2,A3,B1,B2,B3,C1,C2,C3,D1,D2,D3 = symbols('A1 A2 A3 B1 B2 B3 C1 C2 C3 D1 D2 D3')
FA, FB, FC, FD = Integer(1), -a, d, b**2 - a*d
def p2(F): return F*(F-b)
def p3(F): return F*(F-b)*(F-2*b)
hyp = {
 'A1': (b*A1, FA), 'A2': (2*b**2*A2, p2(FA)), 'A3': (6*b**3*A3, p3(FA)),
 'B1': (b*B1, FB), 'B2': (2*b**2*B2, p2(FB)), 'B3': (6*b**3*B3, p3(FB)),
 'C1': (b*C1, FC), 'C2': (2*b**2*C2, p2(FC)), 'C3': (6*b**3*C3, p3(FC)),
 'D1': (b*D1, FD), 'D2': (2*b**2*D2, p2(FD)), 'D3': (6*b**3*D3, p3(FD)),
}
def lc(goal_l, goal_r, coeffs):
    e = goal_l - goal_r - sum(c*(hyp[k][0]-hyp[k][1]) for k,c in coeffs.items())
    return expand(e)
hh = a + X
qc = lambda t: d*(d-1)*t**3 - b**2*(b+2*d-1)*t**2 + b**3*(2*a-1+b)*t - b**3*a*(a-1)
dqc = lambda t: 3*d*(d-1)*t**2 - 2*b**2*(b+2*d-1)*t + b**3*(2*a-1+b)
# coefficients of the products: kappa = -X
P2 = B2 - A1*X*B1 + A2*X**2
Q2 = D2 - C1*X*D1 + C2*X**2
P3 = B3 - A1*X*B2 + A2*X**2*B1 - A3*X**3
Q3 = D3 - C1*X*D2 + C2*X**2*D1 - C3*X**3
mP = -(b**2 - d*hh); mQ = -hh
# J2: 2 b^2 (mP P2 + mQ Q2) = -q(h)
c2 = {'B2': mP, 'A1': mP*(-X)*2*(b*B1), 'B1': mP*(-X)*2*FA, 'A2': mP*X**2,
      'D2': mQ, 'C1': mQ*(-X)*2*(b*D1), 'D1': mQ*(-X)*2*FC, 'C2': mQ*X**2}
print('J2:', lc(2*b**2*(mP*P2 + mQ*Q2), -qc(hh), c2))
# J3: 6 b^3 (mP P3 + mQ Q3) = k q - b X (1+X) q'
k = -b**2 + 3*b + (d+1)*hh
c3 = {'B3': mP, 'A1': mP*(-X)*3*(2*b**2*B2), 'B2': mP*(-X)*3*FA,
      'A2': mP*X**2*3*(b*B1), 'B1': mP*X**2*3*p2(FA), 'A3': mP*(-X**3),
      'D3': mQ, 'C1': mQ*(-X)*3*(2*b**2*D2), 'D2': mQ*(-X)*3*FC,
      'C2': mQ*X**2*3*(b*D1), 'D1': mQ*X**2*3*p2(FC), 'C3': mQ*(-X**3)}
print('J3:', lc(6*b**3*(mP*P3 + mQ*Q3), k*qc(hh) - b*X*(1+X)*dqc(hh), c3))
# scaled choose: from 2*A2 = E(E-1), 6*A3 = E(E-1)(E-2), b*E = F
E,F,x2,x3 = symbols('E F x2 x3')
print('s2:', expand(2*b**2*x2 - F*(F-b) - (b**2*(2*x2 - E*(E-1)) + (b*E + F - b)*(b*E - F))))
print('s3:', expand(6*b**3*x3 - F*(F-b)*(F-2*b) - (b**3*(6*x3 - E*(E-1)*(E-2)) + ((b*E)**2 + b*E*F + F**2 - 3*b*(b*E+F) + 2*b**2)*(b*E - F))))
# the first-order coefficient and the D-shift
D = hh*(d+Y) - b**2
aG2 = -(Y*P2) - Q2
print('key2:', expand(2*b**2*hh*aG2 - (-qc(hh) - 2*b**2*D*P2) - (2*b**2*(mP*P2+mQ*Q2) + qc(hh))))
aG3 = -(Y*P3) - Q3
print('key3:', expand(6*b**3*hh*aG3 - (k*qc(hh) - b*X*(1+X)*dqc(hh) - 6*b**3*D*P3) - (6*b**3*(mP*P3+mQ*Q3) - (k*qc(hh) - b*X*(1+X)*dqc(hh)))))
# exponent relations in C7
m,al,be,de,E1,E2,E3,E4 = symbols('m al be de E1 E2 E3 E4')
# hb: b*m = be ; ha: a*m = al ; hd: d*m = de ; R1: be*E1 = m ; R2: be*E2 = -al ; R3: m*E3 = de*E1 ; R4: m*E4 = be + de*E2
print('e1:', expand((b*E1-1)*m - (E1*(b*m-be) + (be*E1 - m))))
print('e2:', expand((b*E2+a)*m - (E2*(b*m-be) + (be*E2 + al) + (a*m - al))))
print('e3:', expand((b*E3-d)*m - (b*(m*E3 - de*E1) + (-(b*E1))*(d*m - de) + (d*m)*(b*E1 - 1))))
print('e4:', expand((b*E4 - (b**2 - a*d))*m - (b*(m*E4 - be - de*E2) + (-b)*(b*m - be) + de*(b*E2 + a) + a*(d*m - de))))
# Z7 relations
mi,bi = symbols('mi bi')
e1,e2,e3,e4 = m*bi, -al*bi, de*bi, (be*be - al*de)*bi*mi
print('r1:', expand(be*e1 - m - m*(be*bi-1)))
print('r2:', expand(be*e2 + al - (-al)*(be*bi-1)))
print('r3:', expand(m*e3 - de*e1))
print('r4:', expand(m*e4 - (be + de*e2) - (((be*be - al*de)*bi)*(m*mi-1) + be*(be*bi-1))))
