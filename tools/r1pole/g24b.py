from sympy import symbols, expand
m,N1,N2,s,xi,yi,x,y,z,w,Sa,Sb,A,B = symbols('m N1 N2 s xi yi x y z w Sa Sb A B')
a = -(s*yi); b = -(s*xi)
Aexp = 1 + (m*N2)*a + a**2*Sa
Bexp = 1 + (m*(-N1))*b + b**2*Sb
R = m*N2*xi*yi*z + (yi**2*Sa + xi**2*Sb - m**2*N1*N2*xi*yi + m*N1*xi*s*yi**2*Sa - m*N2*yi*s*xi**2*Sb + s**2*yi**2*xi**2*Sa*Sb)
goal = (A*B - 1) - (-(m*N2*xi*yi*(1-x)*w*s) + s**2*R)
eA = A - Aexp; eB = B - Bexp
hN = N1 - N2*z
hX = (w+z)*(1-x) - x
hs = s - (x+y-1)
hxi = x*xi - 1
hyi = y*yi - 1
lc = B*eA + Aexp*eB + (m*s*xi)*hN + (m*N2*xi*yi*s)*hX + (N2*m*s*yi)*hxi + (-(N2*m*s*z*xi))*hyi + (-(N2*m*s*z*xi*yi))*hs
print(expand(goal - lc))
# x_factor: x = q*(1+g), g = w*(1-x)*zi ; q = z*c ; hc1 : (1+z)*c = 1 ; hzi: z*zi=1 ; hX
c,zi,g = symbols('c zi g')
hc1 = (1+z)*c - 1; hzi = z*zi - 1
goal2 = x - z*c*(1 + w*(1-x)*zi)
# try: goal2 = a1*hc1 + a2*hX + a3*hzi
from sympy import reduced
lc2 = (-x)*hc1 + (-c)*hX + (-(c*w*(1-x)))*hzi
print(expand(goal2 - lc2))
