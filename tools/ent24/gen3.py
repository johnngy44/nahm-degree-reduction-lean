# Generic identities (mod 7) in F7[X,U,A1,A2,A3,S]:
#   A^2 R'_3 = R'_2 K_3 + 5 (X+1)(X-U) Dt Phi_3 ,  A^3 R'_4 = R'_2 K_4 + 2 (X+1)(X-U) Dt^2 Phi_4
# with A = X^2+(2U+2)X+U, bt = 3A1+4(X+U)A2+3UX A3, Lam = A1-2A2X+A3X^2, Dt = A*Lam - X(X+1) bt.
import sys, pickle, collections
sys.path.insert(0,'/home/claude/part23')
from flint import fmpz_mod_mpoly_ctx, Ordering, nmod_poly
p=7
ctx=fmpz_mod_mpoly_ctx.get(['S','A1','A2','A3','X','U'],p,Ordering.lex)
S,A1,A2,A3,X,U=ctx.gens()
red=pickle.load(open('/home/claude/part23/Rred.pkl','rb'))
def R(j):
    r=ctx.from_dict({})
    for (eX,a1,a2,a3,a4,eU),c in red[j][1].items():
        r+=c*X**eX*U**eU*A1**a1*A2**a2*A3**a3*S**a4
    return r
A=X**2+(2*U+2)*X+U
bt=3*A1+4*(X+U)*A2+3*U*X*A3
Lam=A1-2*A2*X+A3*X**2
Dt=A*Lam-X*(X+1)*bt
R2,R3,R4=R(2),R(3),R(4)
assert R2==A*S+(X+1)*bt
res={}
for j,Rj,c,de in [(3,R3,5,1),(4,R4,2,2)]:
    lhs=A**(j-1)*Rj
    K,rem=divmod(lhs,R2)     # lex order with S first: remainder is free of S ? check
    assert all(m[0]==0 for m in rem.to_dict()), 'remainder has S'
    q,r2=divmod(rem,c*(X+1)*(X-U)*Dt**de)
    assert r2==0
    Phi=q
    degs=set(m[1]+m[2]+m[3] for m in Phi.to_dict())
    assert lhs==R2*K+c*(X+1)*(X-U)*Dt**de*Phi
    print('j',j,'K terms',len(K),'Phi terms',len(Phi),'Phi A-degrees',degs,'Phi degX',Phi.degrees()[4],'degU',Phi.degrees()[5])
    res[j]=(K.to_dict(),Phi.to_dict())
pickle.dump({j:({k:int(v) for k,v in K.items()},{k:int(v) for k,v in P.items()}) for j,(K,P) in res.items()},open('/home/claude/part23/Phi.pkl','wb'))
# coefficient of S^(j-1) in R'_j : e_j(X,U)  (T = 0 row)
for j,Rj in [(2,R2),(3,R3),(4,R4)]:
    e=ctx.from_dict({m:c for m,c in Rj.to_dict().items() if m[0]==j-1})
    print('top S coefficient of R_%d:'%j, e if len(e)<12 else ('%d terms'%len(e)))
# per-pair gcd shapes in the A-unit branch
from entry import dirs
x=nmod_poly([0,1],p)
def uni(P,al,be,ga,u):
    out=nmod_poly([0],p)
    for (s,a1,a2,a3,eX,eU),c in P.items():
        assert s==0
        out+= int(c)*pow(al,a1,p)*pow(be,a2,p)*pow(ga,a3,p)*pow(u,eU,p)*x**eX
    return out
def strip(g,f):
    e=0
    while g!=0 and g.degree()>=1 and (g%f)==0: g=g//f; e+=1
    return e,g
shapes=collections.Counter(); pts={}
for (al,be,ga) in dirs():
    for u in range(p):
        F3=uni(res[3][1],al,be,ga,u); F4=uni(res[4][1],al,be,ga,u)
        Au=x**2+(2*u+2)*x+u
        if F3==0 and F4==0: shapes['zero']+=1; continue
        g=F3.gcd(F4)
        _,h=strip(g,x); _,h=strip(h,x+1)
        # remove common factors with A (branch A unit)
        while h.degree()>=1 and h.gcd(Au).degree()>=1: h=h//h.gcd(Au)
        if h.degree()<=0: shapes['const']+=1; continue
        fac=h.factor()[1]
        key=tuple(sorted((f.degree(),m) for f,m in fac))
        shapes[key]+=1
        if len(fac)==1 and fac[0][0].degree()==1: pts[(al,be,ga,u)]=int(-fac[0][0][0]/fac[0][0][1])
print('A-unit branch shapes:',dict(shapes))
pickle.dump(pts,open('/home/claude/part23/pts_main.pkl','wb'))
