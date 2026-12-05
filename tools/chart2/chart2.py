import sympy as sp, pickle
v,h,tau,J,C,Z = sp.symbols('v h tau J C Z')
U = h*Z
X = h*v*U - 1; L = 1 + (tau-1)*v; D = U*L - h; w_ = 1 - v
j = J - sp.Rational(1,2); B = sp.Rational(1,2) + h*j
e00 = (-3*X*U*(1+2*X)*L**2*D + 6*h*v*X*U*L*D**2 - 2*v*h*X*D**3 - 3*w_*(2-v)*U**2*h*D
       + 6*w_*U*h*D**2 - 2*w_*h*D**3 + 5*X**2*U**2*L**3 + 5*w_**2*h*U**3 + 6*X*h*U**2*L*w_
       + 4*X*h**2*U*w_ + 3*X**2*L*D**2 + 3*w_**2*U*h*D**2 + 6*X*w_*h*D**2 - 6*X**2*U*L**2*D
       - 6*X*h*U*w_*L*D - 6*w_*X*U*h*D - 6*w_**2*U**2*h*D)
e10 = X*L*D**2 + w_*h*D**2 - X*U*L**2*D - w_*U*h*D
qc = w_*U*D**2 + X*D**2 - X*U*L*D - w_*U**2*D
P = B**2*(L*D**2/2) + B*C*(h*v*D**2) + C**2*(h*v**2*U*D**2/2) + B*e10/2 + C*(h*v*qc)/2 + e00/24
q0 = (tau-1)/2*j**2 + j*(C - sp.Rational(1,2)) - sp.Rational(1,6)
lhs = sp.expand(24*P + 24*h**4*q0*v*(Z*L-1)**3)
princ = sp.expand(h**4*(12*J**2-1) + 3*h**2*Z*(1-2*h*v*C)**2)
E = sp.Poly(sp.expand(lhs - princ), h, Z, v, tau, J, C)
print('h-degree range: min h exponent in lhs', min(m[0] for m in sp.Poly(lhs,h,Z,v,tau,J,C).monoms()))
terms = E.terms()
print('E monomials (in h^(i+4) form):', len(terms))
bad=[]; dens=set()
for (ip,l,n,d,a,c), co in terms:
    dens.add(sp.Rational(co).q)
    i = ip - 4
    lamZ = max(0, -i)   # = 2 lambda_Z
    ok = (a + c + lamZ <= 2) and (c + lamZ <= 2*l) and (c <= n) and (i > 0 or c + lamZ < 2*l or c < n)
    if not ok: bad.append(((ip,l,n,d,a,c),co))
print('certificate failures', len(bad), bad[:5])
print('coefficient denominators', sorted(dens))
print('exponent maxima', [max(m[q] for m,_ in terms) for q in range(6)], 'min h', min(m[0] for m,_ in terms))
pickle.dump(dict(terms), open('E201.pkl','wb'))
