from sympy import *
a,b,d,X,Y,y,hi,B,C,th,w = symbols('a b d X Y y hi B C th w')
h = a + X
D = h*(d+Y) - b**2
# C1: Y0of = Y - D*hi ; h*Y0 = b^2 - d h   via c*(h*hi - 1)
Y0 = Y - D*hi
print('C1', expand(h*Y0 - (b**2 - d*h) - (-(h*(d+Y) - b**2))*(h*hi - 1)))
def qcub(a,b,d,h): return d*(d-1)*h**3 - b**2*(b+2*d-1)*h**2 + b**3*(2*a-1+b)*h - b**3*(a*(a-1))
def dqcub(a,b,d,h): return 3*(d*(d-1))*h**2 - 2*(b**2*(b+2*d-1))*h + b**3*(2*a-1+b)
def qW(b,h,X,Y0): return h**3*(Y0*(1+Y0)) - b**3*(X*(1+X))
def dqW(b,h,X,Y0): return 3*((b*b - h*Y0)*(b*b - h*Y0 - h)) - 2*(b*b*(b*h + 2*(b*b - h*Y0) - h)) + b**3*(2*(h - X) - 1 + b)
e0 = h*y - (b**2 - d*h)
print('C2', expand(qW(b,h,X,y) - qcub(a,b,d,h) - (h*(h + h*y + (b**2 - d*h)))*e0))
print('C3', expand(dqW(b,h,X,y) - dqcub(a,b,d,h) - (3*(h*y) + 3*(b**2 - d*h) + 3*h - 2*b**2)*e0))
print('C4', expand(y - (b**2*hi - d) - (hi*e0 - (y + d)*(h*hi - 1))))
# Lof = w * l, with w*th = D  (hwth : w*th = D)
Dsym = symbols('Dv')
Lof = h*(b*(Dsym*B) - h*(Dsym*C))
ell = h*(b*(th*B) - h*(th*C))
print('L', expand(Lof - w*ell - (-(h*(b*B - h*C)))*(w*th - Dsym)))
# l - l' = lt (h - h'), l(h) = h (b u - h v)
hp,u,v = symbols('hp u v')
print('lt', expand(h*(b*u - h*v) - hp*(b*u - hp*v) - (b*u - v*(h + hp))*(h - hp)))
# q(h) - q(h') = (h - h') qdd ; qdd - dq(h) = -(h-h')(k3 (2h+h') + k2)
k3 = d*(d-1); k2 = -(b**2*(b+2*d-1)); k1 = b**3*(2*a-1+b)
hs = symbols('hs')
qdd = k3*(hs**2 + hs*hp + hp**2) + k2*(hs + hp) + k1
print('qdd', expand(qcub(a,b,d,hs) - qcub(a,b,d,hp) - (hs - hp)*qdd))
print('qdd2', expand(qdd - dqcub(a,b,d,hs) + (hs - hp)*(k3*(2*hs + hp) + k2)))
# e1: h^3 * (D^3 r) = rho h^3 w^3, rho = r th^3, D = w th
r = symbols('r')
print('e1', expand(h**3*((w*th)**3*r) - (r*th**3)*h**3*w**3))
