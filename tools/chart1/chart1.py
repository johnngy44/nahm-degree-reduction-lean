import sympy as sp, pickle
v,U,h,tau,B,C,t,R = sp.symbols('v U h tau B C t R')
X = h*v*U - 1
L = 1 + (tau-1)*v; D = U*L - h
w = 1 - v
e00 = (-3*X*U*(1+2*X)*L**2*D + 6*h*v*X*U*L*D**2 - 2*v*h*X*D**3 - 3*w*(2-v)*U**2*h*D
       + 6*w*U*h*D**2 - 2*w*h*D**3 + 5*X**2*U**2*L**3 + 5*w**2*h*U**3 + 6*X*h*U**2*L*w
       + 4*X*h**2*U*w + 3*X**2*L*D**2 + 3*w**2*U*h*D**2 + 6*X*w*h*D**2 - 6*X**2*U*L**2*D
       - 6*X*h*U*w*L*D - 6*w*X*U*h*D - 6*w**2*U**2*h*D)
e10 = X*L*D**2 + w*h*D**2 - X*U*L**2*D - w*U*h*D
qc = w*U*D**2 + X*D**2 - X*U*L*D - w*U**2*D
P = B**2*(L*D**2/2) + B*C*(h*v*D**2) + C**2*(h*v**2*U*D**2/2) + B*e10/2 + C*(h*v*qc)/2 + e00/24
Pp = sp.Poly(sp.expand(P), v, U, h, tau, B, C)
print('P terms', len(Pp.terms()))
# divide by U^2: v^n U^m h^i tau^d B^a C^c -> t^(m-2) h^(i-m+2) (m>=2) or R^(2-m) h^(i+m-2)
F = {}
for (n,m,i,d,a,c), co in Pp.terms():
    if m >= 2: j, l, ii = m-2, 0, i-m+2
    else: j, l, ii = 0, 2-m, i+m-2
    assert ii >= 0, ((n,m,i,d,a,c), ii)
    key = (ii,j,l,n,d,a,c)
    F[key] = F.get(key,0) + co
F = {k:v_ for k,v_ in F.items() if v_ != 0}
print('F monomials', len(F))
# principal: F_B = (12B^2-1)/24 -> (0,0,0,0,0,2,0): 1/2 ; (0,..,0): -1/24 ; (1/2) t v^2 C^2 -> (0,1,0,2,0,0,2)
princ = {(0,0,0,0,0,2,0): sp.Rational(1,2), (0,0,0,0,0,0,0): sp.Rational(-1,24), (0,1,0,2,0,0,2): sp.Rational(1,2)}
for k,c0 in princ.items(): print('principal', k, F.get(k), 'expected', c0)
E = {k:v_ for k,v_ in F.items() if k not in princ}
for k in princ:
    if F.get(k) != princ[k]: E[k] = F.get(k,0) - princ[k]
E = {k:v_ for k,v_ in E.items() if v_ != 0}
print('E monomials', len(E))
bad = []
for (i,j,l,n,d,a,c), co in E.items():
    X1, X2, X3 = i + 2*l, i + 2*j - c, n - c
    ok = a + c <= 2 and X1 >= 0 and X2 >= 0 and X3 >= 0 and (X1 > 0 or X2 > 0 or X3 > 0)
    den = sp.Rational(co).q
    if not ok or den % 7 == 0: bad.append(((i,j,l,n,d,a,c), co))
print('bad', bad[:5], len(bad))
dens = sorted(set(sp.Rational(co).q for co in E.values()))
print('denominators', dens)
print('max exps', [max(k[q] for k in E) for q in range(7)])
pickle.dump(E, open('E152.pkl','wb'))
