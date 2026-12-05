import pickle, sympy as sp
from fractions import Fraction
P2 = pickle.load(open('psi2.pkl','rb'))
X,Y,h,t,B,C = sp.symbols('X Y h tau B C')
items = P2.items() if isinstance(P2,dict) else P2
def coef(a,c):
    s = 0
    for m,co in items:
        if m[6]==a and m[7]==c:
            co=Fraction(co); s += sp.Rational(co.numerator,co.denominator)*X**m[2]*Y**m[3]*h**m[4]*t**m[5]
    return sp.expand(s)
items=list(items)
P30 = coef(3,0); P03 = coef(0,3)
e30 = sp.factor(P30.subs(h,0)); e03 = sp.factor(P03.subs(h,0))
print('[B^3] at h=0:', e30)
print('[C^3] at h=0:', e03)
print('check B3:', sp.expand(P30.subs(h,0) + X*(1+X)**4*(t+Y)**6/6) == 0)
print('check C3:', sp.expand(P03.subs(h,0) + Y*(1+Y)*(1+X)**6*(t+Y)**3/6) == 0)
for a in range(4):
    for c in range(4-a):
        p = coef(a,c)
        print((a,c), len(sp.Poly(p, X,Y,h,t).terms()) if p!=0 else 0)
