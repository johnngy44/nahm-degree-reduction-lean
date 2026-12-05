# M4 = N4/t^2 at the integral regime: lowest packet 36 z^3 (z+1)^2 w^2 q^2 ?
from flint import fmpq_mpoly_ctx, fmpq, Ordering
ctx = fmpq_mpoly_ctx.get(('z','w','t','e','S','U','V','q'), Ordering.lex)
z,w,t,e,S,U,V,q = ctx.gens()
one = ctx.from_dict({(0,)*8: fmpq(1)})
def c(a,b=1): return ctx.from_dict({(0,)*8: fmpq(a,b)})
X = w + z; Y = one + t*S; b = one + t*z; h = t*X + Y; A = t*(z*z + e) + X
D = A*h - b*b*X
def prod(L):
    r = one
    for p in L: r = r*p
    return r
def N4of(Up,Vp):
    G1 = Up + c(1,2)*q*X
    G2 = c(2)*X*Vp + q*Y
    p = c(1,6)*X*(one+X)
    X1 = one+X; X2 = one + c(2)*X; Y1 = X+Y; Y2 = X + c(2)*Y
    K = c(-9)*prod([b,h,A]) - c(6)*prod([b,b,b,X])
    terms = [
     c(-1,8)*prod([q,q,X,X,X1,X2,h,h,D]),
     c(1,4)*prod([q,q,X,X,X1,h,D,D]),
     c(-1,12)*prod([q,q,X,X,D,D,D]),
     c(-1,8)*prod([q,q,Y,Y1,Y2,A,A,D]),
     c(1,4)*prod([q,q,Y,Y1,A,D,D]),
     c(-1,12)*prod([q,q,Y,D,D,D]),
     c(15,2)*prod([q,q,X,p,p,h,h,h]),
     c(15,72)*prod([q,q,Y,Y,Y1,Y1,A,A,A]),
     c(1,6)*prod([q,q,X,p,Y,Y1,K]),
     c(1,2)*prod([X,G1,G1,h,D,D]),
     c(1,8)*prod([G2,G2,A,D,D]),
     c(-1,2)*prod([G1,G2,b,X,D,D]),
     c(-3)*prod([q,X,p,G1,h,h,D]),
     c(3,2)*prod([q,p,G2,h,b,X,D]),
     c(1,2)*prod([q,Y,Y1,G1,b,A,X,D]),
     c(-1,4)*prod([q,Y,Y1,G2,A,A,D])]
    s = c(0)
    for x in terms: s = s + x
    return c(24)*s
N4 = N4of(U,V)
d = N4.to_dict()
print('N4 terms', len(d), 'min t-degree', min(k[2] for k in d))
M4 = ctx.from_dict({(k[0],k[1],k[2]-2)+k[3:]: v for k,v in d.items()})
Lead3 = c(36)*z*z*z*(z+one)*(z+one)*w*w*q*q
R = M4 - Lead3
bad = []
for k,v in R.to_dict().items():
    ok = k[1] >= 3 or k[2] >= 1 or k[3] >= 1 or k[4] >= 1
    num, den = int(v.p), int(v.q)
    if den % 7 == 0: bad.append(('den',k,v))
    if not ok and num % 7 != 0: bad.append((k,v))
print('M4 terms', len(M4.to_dict()), 'Rem3 terms', len(R.to_dict()), 'bad', len(bad))
for x in bad[:20]: print(x)
