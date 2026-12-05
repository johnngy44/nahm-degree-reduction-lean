import count as M, sympy as sp, pickle
from fractions import Fraction as Fr
X,Y,h,t,B,C,r = sp.symbols('X Y h tau B C r')
def tosym(poly, names):
    return sp.expand(sum(sp.Rational(c.numerator,c.denominator)*sp.Mul(*[n**e for n,e in zip(names,m)]) for m,c in poly.items()))
def tolist(expr, names, nv):
    P=sp.Poly(sp.expand(expr), *names)
    out=[]
    for mon,c in P.terms():
        e=[0,0]+list(mon); e=e+[0]*(nv-len(e))
        out.append((tuple(e), sp.Rational(c)))
    out.sort(key=lambda t:t[0], reverse=True)
    return out
# ---------- family T
_,_,_,resT = M.run('famT',1)
P1T = tosym(resT,[1,1,X,h,B,C])
FT0 = sp.cancel(P1T/(1+X+h)); assert sp.expand(FT0*(1+X+h)-P1T)==0
FT0 = sp.expand(FT0)
FTr = sp.Poly(sp.expand(FT0 - r*(1+X+h)**2*(1+X-h)**3), X)
cT = [sp.expand(c) for c in reversed(FTr.all_coeffs())]
litFT0 = tolist(FT0,(X,h,B,C),6)
# ---------- family H: vars z1 z2 X Y tau B C
nv=7
resH = M.PsiL(nv,M.const(nv,1),M.const(nv,-1),M.var(nv,4),M.var(nv,5),M.var(nv,6),M.var(nv,2),M.var(nv,3),1)[0][1]
P1H = tosym(resH,[1,1,X,Y,t,B,C])
print('Psi1 H terms',len(resH),'max Y degree',sp.Poly(P1H,Y).degree())
Nxy = sp.expand((1-X)**3*P1H)
FH0 = sp.expand(sp.cancel(Nxy.subs(Y,X/(1-X))))
W = sp.cancel((Nxy-FH0)/((1-X)*Y-X)); W=sp.expand(W)
assert sp.expand(W*((1-X)*Y-X)+FH0-Nxy)==0
DNx = sp.expand((t-1)*(1-X**2)+2*X)
FHr = sp.Poly(sp.expand(FH0 - r*DNx**3), X)
cH = [sp.expand(c) for c in reversed(FHr.all_coeffs())]
litFH0 = tolist(FH0,(X,Y,t,B,C),7)
litW = tolist(W,(X,Y,t,B,C),7)
print('FT0 terms',len(litFT0),'deg',sp.Poly(FT0,X).degree(),'| FH0 terms',len(litFH0),'deg',sp.Poly(FH0,X).degree(),'| W terms',len(litW))
pickle.dump(dict(cT=[str(c) for c in cT],cH=[str(c) for c in cH],litFT0=[(m,str(c)) for m,c in litFT0],
                 litFH0=[(m,str(c)) for m,c in litFH0],litW=[(m,str(c)) for m,c in litW]),open('fam1.pkl','wb'))
# sanity: compare with earlier coefficient lists
