# L_j = X(1+X)^(5j-1) * Lred_j for j = 2, 3, 4 (sympy).
import sympy as sp
X,d,e,h,s=sp.symbols('X d e h s')
X1=1+X; Xm=X-1; q41=X**2-4*X+1
L={2: d*sp.Rational(1,2)*X*X1**9 + e*h*sp.Rational(-1,2)*X*Xm*X1**9 + s*sp.Rational(1,2)*X*X1**10,
3: d*sp.Rational(1,24)*X*X1**14*(7*X-4) + e*h*sp.Rational(-1,6)*X*X1**14*q41 + s*sp.Rational(1,6)*X*Xm*X1**15,
4: d*sp.Rational(1,24)*X*X1**19*(3*X**2-6*X+1) + e*h*sp.Rational(-1,24)*X*Xm*X1**19*(X**2-10*X+1) + s*sp.Rational(1,24)*X*X1**20*q41}
Lr={2: sp.Rational(1,2)*d + e*h*sp.Rational(-1,2)*Xm + s*sp.Rational(1,2)*X1,
3: d*sp.Rational(1,24)*(7*X-4) + e*h*sp.Rational(-1,6)*q41 + s*sp.Rational(1,6)*Xm*X1,
4: d*sp.Rational(1,24)*(3*X**2-6*X+1) + e*h*sp.Rational(-1,24)*Xm*(X**2-10*X+1) + s*sp.Rational(1,24)*X1*q41}
for j in (2,3,4):
    print(j, sp.expand(L[j]-X*X1**(5*j-1)*Lr[j]))
