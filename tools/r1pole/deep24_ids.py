"""Polynomial identities used in NahmDR/Deep24.lean (cubic_deep, det_deep, deep_count); all outputs 0."""
from sympy import symbols, expand, simplify
t,z,e,w,h,X,Y,x0,y0,p1,Xp = symbols('t z e w h X Y x0 y0 p1 Xp')
A = t*(z**2+e); b = 1+t*z; d=t
def qcub(a,b,d,h): return d*(d-1)*h**3 - b**2*(b+2*d-1)*h**2 + b**3*(2*a-1+b)*h - b**3*(a*(a-1))
def dqcub(a,b,d,h): return 3*(d*(d-1))*h**2 - 2*(b**2*(b+2*d-1))*h + b**3*(2*a-1+b)
E = (t-1)*h**3 - b**2*(z+2)*h**2 + b**3*(2*(z**2+e)+z)*h - b**3*(z**2+e)*(A-1)
print(expand(qcub(A,b,d,h) - t*E))
E2 = 3*(t-1)*h**2 - 2*(b**2*(z+2))*h + b**3*(2*(z**2+e)+z)
print(expand(dqcub(A,b,d,h) - t*E2))
Yq = (0-1)*z**3 - 1**2*(z+2)*z**2 + 1**3*(2*(z**2+0)+z)*z - 1**3*(z**2+0)*(0-1)
print(expand(Yq))
Yd = 3*(0-1)*z**2 - 2*(1**2*(z+2))*z + 1**3*(2*(z**2+0)+z)
print(expand(Yd + 3*z*(1+z)))
Xv = z+w
hess = (A+Xv)*(t+Y) - b**2
rhs = (Xv*Y-1) + t*(z*((Xv*Y-1)-w*Y) + w + e*Y + t*e)
print(expand(hess-rhs))
# linear combinations
hXx = X*(1-x0)-x0; hYy = Y*(1-y0)-y0
print(expand((X*Y-1)*((1-x0)*(1-y0)) - (x0+y0-1) - ((Y*(1-y0))*hXx + x0*hYy)))
hXpx = Xp*(1-p1)-p1
print(expand((Xp-X)*((1-p1)*(1-x0)) - (p1-x0) - ((1-x0)*hXpx - (1-p1)*hXx)))
