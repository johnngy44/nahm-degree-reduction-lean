import sympy as sp, pickle
E = pickle.load(open('E152.pkl','rb'))
items = sorted(E.items())
lines = []
for (i,j,l,n,d,a,c), co in items:
    k = sp.Rational(co)*24
    assert k.q == 1
    lines.append(f"  ⟨{int(k)}, {i}, {j}, {l}, {n}, {d}, {a}, {c}⟩")
body = "def Ecert : List Mono := [\n" + ",\n".join(lines) + "]\n"
open('Ecert.lean.txt','w').write(body)
# round trip: rebuild 24*P*... identity
v,U,h,tau,B,C = sp.symbols('v U h tau B C')
t = h*U; R = h/U
E24 = sum(int(sp.Rational(co)*24)*h**i*t**j*R**l*v**n*tau**d*B**a*C**c for (i,j,l,n,d,a,c),co in items)
X = h*v*U - 1; L = 1 + (tau-1)*v; D = U*L - h; w = 1 - v
e00 = (-3*X*U*(1+2*X)*L**2*D + 6*h*v*X*U*L*D**2 - 2*v*h*X*D**3 - 3*w*(2-v)*U**2*h*D
       + 6*w*U*h*D**2 - 2*w*h*D**3 + 5*X**2*U**2*L**3 + 5*w**2*h*U**3 + 6*X*h*U**2*L*w
       + 4*X*h**2*U*w + 3*X**2*L*D**2 + 3*w**2*U*h*D**2 + 6*X*w*h*D**2 - 6*X**2*U*L**2*D
       - 6*X*h*U*w*L*D - 6*w*X*U*h*D - 6*w**2*U**2*h*D)
e10 = X*L*D**2 + w*h*D**2 - X*U*L**2*D - w*U*h*D
qc = w*U*D**2 + X*D**2 - X*U*L*D - w*U**2*D
P = B**2*(L*D**2/2) + B*C*(h*v*D**2) + C**2*(h*v**2*U*D**2/2) + B*e10/2 + C*(h*v*qc)/2 + e00/24
lhs = 24*P
rhs = U**2*(12*B**2 - 1 + 12*t*v**2*C**2 + E24)
print('identity:', sp.expand(sp.together(lhs - rhs)) == 0)
print('entries', len(lines))
print(body[:300])
