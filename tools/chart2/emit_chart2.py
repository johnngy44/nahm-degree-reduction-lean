import sympy as sp, pickle
E = pickle.load(open('E201.pkl','rb'))
items = sorted(E.items())
lines = [f"  ⟨{int(co)}, {ip}, {l}, {n}, {d}, {a}, {c}⟩" for (ip,l,n,d,a,c),co in items]
open('Gcert.lean.txt','w').write("def Gcert : List Mono2 := [\n" + ",\n".join(lines) + "]\n")
v,h,tau,J,C,Z = sp.symbols('v h tau J C Z')
G24 = sum(int(co)*h**ip*Z**l*v**n*tau**d*J**a*C**c for (ip,l,n,d,a,c),co in items)
U = h*Z; X = h*v*U - 1; L = 1 + (tau-1)*v; D = h*Z*L - h; w_ = 1 - v
B = sp.Rational(1,2) + h*(J - sp.Rational(1,2))
e00 = (-3*X*U*(1+2*X)*L**2*D + 6*h*v*X*U*L*D**2 - 2*v*h*X*D**3 - 3*w_*(2-v)*U**2*h*D
       + 6*w_*U*h*D**2 - 2*w_*h*D**3 + 5*X**2*U**2*L**3 + 5*w_**2*h*U**3 + 6*X*h*U**2*L*w_
       + 4*X*h**2*U*w_ + 3*X**2*L*D**2 + 3*w_**2*U*h*D**2 + 6*X*w_*h*D**2 - 6*X**2*U*L**2*D
       - 6*X*h*U*w_*L*D - 6*w_*X*U*h*D - 6*w_**2*U**2*h*D)
e10 = X*L*D**2 + w_*h*D**2 - X*U*L**2*D - w_*U*h*D
qc = w_*U*D**2 + X*D**2 - X*U*L*D - w_*U**2*D
P = B**2*(L*D**2/2) + B*C*(h*v*D**2) + C**2*(h*v**2*U*D**2/2) + B*e10/2 + C*(h*v*qc)/2 + e00/24
q0 = (tau-1)/2*(J-sp.Rational(1,2))**2 + (J-sp.Rational(1,2))*(C-sp.Rational(1,2)) - sp.Rational(1,6)
lhs = 24*P + 24*h**4*q0*v*(Z*L-1)**3
rhs = h**4*(12*J**2-1) + 3*h**2*Z*(1-2*h*v*C)**2 + G24
print('identity:', sp.expand(lhs-rhs)==0, 'entries', len(lines))
