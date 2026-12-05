from sympy import *
c0,c1,c2,c3,h,a,b,d = symbols('c0 c1 c2 c3 h a b d')
disc4 = c2*c2*c1*c1 - 4*c3*c1**3 - 4*c2**3*c0 - 27*c3*c3*c0*c0 + 18*c3*c2*c1*c0
discA = -(27*(c0*c3**2)) + 15*(c1*c2*c3) - 4*c2**3 + (18*(c1*c3**2) - 6*(c2**2*c3))*h
discB = 3*(c0*c2*c3) - 4*(c1**2*c3) + c1*c2**2 + (9*(c0*c3**2) - 7*(c1*c2*c3) + 2*c2**3)*h + (2*(c2**2*c3) - 6*(c1*c3**2))*h**2
print(expand(disc4 - (discA*(c3*h**3 + c2*h**2 + c1*h + c0) + discB*(3*c3*h**2 + 2*c2*h + c1))))
qcub = d*(d-1)*h**3 - b**2*(b+2*d-1)*h**2 + b**3*(2*a-1+b)*h - b**3*(a*(a-1))
dqcub = 3*(d*(d-1))*h**2 - 2*(b**2*(b+2*d-1))*h + b**3*(2*a-1+b)
print(expand(qcub - (d*(d-1)*h**3 + (-(b**2*(b+2*d-1)))*h**2 + b**3*(2*a-1+b)*h + (-(b**3*(a*(a-1)))))))
print(expand(dqcub - (3*(d*(d-1))*h**2 + 2*(-(b**2*(b+2*d-1)))*h + b**3*(2*a-1+b))), expand(diff(qcub,h)-dqcub))
# disc of q versus disc of q_A
C3,C2,C1,C0 = d*(d-1), b*(b+2*d-1), b*(2*a-1+b), a*(a-1)
dA = disc4.subs({c3:C3,c2:C2,c1:C1,c0:C0}, simultaneous=True)
dq = disc4.subs({c3:d*(d-1), c2:-(b**2*(b+2*d-1)), c1:b**3*(2*a-1+b), c0:-(b**3*(a*(a-1)))}, simultaneous=True)
print(expand(dq - b**6*dA))
