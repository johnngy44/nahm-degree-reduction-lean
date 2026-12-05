# The reduced matrix of UFlat.lean: det = X^2(X-1)(X+1)/576 and adj * R = det * I (sympy).
import sympy as sp
X=sp.symbols('X')
R=sp.Matrix([[sp.Rational(1,2), -(X-1)/2, (X+1)/2],
 [(7*X-4)/24, -(X**2-4*X+1)/6, (X-1)*(X+1)/6],
 [(3*X**2-6*X+1)/24, -(X-1)*(X**2-10*X+1)/24, (X+1)*(X**2-4*X+1)/24]])
A=sp.Matrix([[-X*(X+1)*(X**2-X+1)/36, X*(X-1)*(X+1)/8, -X*(X+1)/6],
 [X*(X+1)*(5*X**2-4*X+5)/576, -X*(X-1)*(X+1)/24, X*(X+1)/16],
 [X*(5*X**3+9*X**2-9*X+11)/576, -X*(X-1)*(X+2)/24, X*(3*X+5)/48]])
det=X**2*(X-1)*(X+1)/576
print(sp.simplify(R.det()-det))
print(sp.simplify(A*R-det*sp.eye(3)))
