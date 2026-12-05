# Re-check J2, J3 exactly as stated in Soft22.lean
from sympy import *
a,b,d,X = symbols('a b d X')
A1,A2,A3,B1,B2,B3,C1,C2,C3,D1,D2,D3 = symbols('A1 A2 A3 B1 B2 B3 C1 C2 C3 D1 D2 D3')
H = dict(
 hA1=(b*A1, 1), hA2=(2*b**2*A2, 1*(1-b)), hA3=(6*b**3*A3, 1*(1-b)*(1-2*b)),
 hB1=(b*B1, -a), hB2=(2*b**2*B2, -a*(-a-b)), hB3=(6*b**3*B3, -a*(-a-b)*(-a-2*b)),
 hC1=(b*C1, d), hC2=(2*b**2*C2, d*(d-b)), hC3=(6*b**3*C3, d*(d-b)*(d-2*b)),
 hD1=(b*D1, b**2-a*d), hD2=(2*b**2*D2, (b**2-a*d)*(b**2-a*d-b)), hD3=(6*b**3*D3, (b**2-a*d)*(b**2-a*d-b)*(b**2-a*d-2*b)))
def qcub(a,b,d,h): return d*(d-1)*h**3 - b**2*(b+2*d-1)*h**2 + b**3*(2*a-1+b)*h - b**3*(a*(a-1))
def dqcub(a,b,d,h): return 3*(d*(d-1))*h**2 - 2*(b**2*(b+2*d-1))*h + b**3*(2*a-1+b)
def chk(lhs, rhs, combo):
    return expand(lhs - rhs - sum(c*(H[k][0]-H[k][1]) for c,k in combo))
lhs2 = 2*b**2*(-(b**2 - d*(a+X))*(B2 + A1*-X*B1 + A2*(-X)**2) + -(a+X)*(D2 + C1*-X*D1 + C2*(-X)**2))
combo2 = [((-(b**2 - d*(a+X))), 'hB2'), ((-(b**2 - d*(a+X))*(-X)*2*(b*B1)), 'hA1'),
          ((-(b**2 - d*(a+X))*(-X)*2*1), 'hB1'), ((-(b**2 - d*(a+X))*X**2), 'hA2'),
          ((-(a+X)), 'hD2'), ((-(a+X)*(-X)*2*(b*D1)), 'hC1'),
          ((-(a+X)*(-X)*2*d), 'hD1'), ((-(a+X)*X**2), 'hC2')]
print('J2', chk(lhs2, -qcub(a,b,d,a+X), combo2))
lhs3 = 6*b**3*(-(b**2 - d*(a+X))*(B3 + A1*-X*B2 + A2*(-X)**2*B1 + A3*(-X)**3) + -(a+X)*(D3 + C1*-X*D2 + C2*(-X)**2*D1 + C3*(-X)**3))
rhs3 = (-b**2 + 3*b + (d+1)*(a+X))*qcub(a,b,d,a+X) - b*X*(1+X)*dqcub(a,b,d,a+X)
combo3 = [((-(b**2 - d*(a+X))), 'hB3'),
          ((-(b**2 - d*(a+X))*(-X)*3*(2*b**2*B2)), 'hA1'),
          ((-(b**2 - d*(a+X))*(-X)*3*1), 'hB2'),
          ((-(b**2 - d*(a+X))*X**2*3*(b*B1)), 'hA2'),
          ((-(b**2 - d*(a+X))*X**2*3*(1*(1-b))), 'hB1'),
          ((-(b**2 - d*(a+X))*(-X**3)), 'hA3'),
          ((-(a+X)), 'hD3'), ((-(a+X)*(-X)*3*(2*b**2*D2)), 'hC1'),
          ((-(a+X)*(-X)*3*d), 'hD2'), ((-(a+X)*X**2*3*(b*D1)), 'hC2'),
          ((-(a+X)*X**2*3*(d*(d-b))), 'hD1'), ((-(a+X)*(-X**3)), 'hC3')]
print('J3', chk(lhs3, rhs3, combo3))
# key2/key3 as in soft_core
Y = symbols('Y')
P2 = B2 + A1*-X*B1 + A2*(-X)**2; Q2 = D2 + C1*-X*D1 + C2*(-X)**2
P3 = B3 + A1*-X*B2 + A2*(-X)**2*B1 + A3*(-X)**3; Q3 = D3 + C1*-X*D2 + C2*(-X)**2*D1 + C3*(-X)**3
g2 = 0 - Y*(P2 - 0) - Q2; g3 = 0 - Y*(P3 - 0) - Q3
D = (a+X)*(d+Y) - b**2
print('key2', expand(2*b**2*(a+X)*g2 - (-qcub(a,b,d,a+X) - 2*b**2*D*P2) - (lhs2 - (-qcub(a,b,d,a+X)))))
print('key3', expand(6*b**3*(a+X)*g3 - (-(b*X*(1+X)*dqcub(a,b,d,a+X)) + ((-b**2+3*b+(d+1)*(a+X))*qcub(a,b,d,a+X) - 6*b**3*D*P3)) - (lhs3 - rhs3)))
