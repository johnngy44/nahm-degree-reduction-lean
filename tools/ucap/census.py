import sympy as sp, itertools, collections
X,Y,W=sp.symbols('X Y W')
def eqs(tau,t,rho):
    tY=Y+tau
    f1=sp.Rational(1,2)/(1+X); g1=sp.Rational(1,2)/tY
    f2=-X/(6*(1+X)**2); g2=-Y*(Y+1)/(6*tY**3)
    f3=X*(X-1)/(24*(1+X)**3); g3=-Y*(Y+1)*(-Y**2+2*Y*tau-2*Y+tau)/(24*tY**5)
    f4=-X*(X**2-4*X+1)/(120*(1+X)**4)
    g4=-Y*(Y+1)*(Y**4-8*Y**3*tau+6*Y**3+6*Y**2*tau**2-18*Y**2*tau+6*Y**2+6*Y*tau**2-8*Y*tau+tau**2)/(120*tY**7)
    E=[f1+t**2*g1-rho, f2+t**3*g2, f3+t**4*g3, f4+t**5*g4]
    out=[]
    for e in E:
        n,d=sp.fraction(sp.together(e))
        out.append(sp.expand(n))
    unit=X*(1+X)*Y*(1+Y)*tY
    return out, unit
def count(tau,t,rho):
    E,u=eqs(tau,t,rho)
    G=sp.groebner(E+[sp.expand(W*u-1)],W,X,Y,modulus=7,order='lex')
    if list(G.exprs)==[1]: return 0,None
    # elimination ideal in X,Y
    GXY=[g for g in G.exprs if not g.has(W)]
    # dimension check: need univariate in Y and a poly with leading X power
    gy=[g for g in GXY if not g.has(X)]
    if not gy: return 'curve',GXY
    py=sp.Poly(gy[0],Y,modulus=7)
    # count distinct geometric points: for each irreducible factor of py, adjoin root
    tot=0
    for fac,mult in sp.factor_list(py.as_expr(),modulus=7)[1]:
        fp=sp.Poly(fac,Y,modulus=7)
        tot+=('deg',fp.degree())
    return tot,GXY
res=collections.Counter(); special=[]
for tau in range(7):
    for t in range(1,7):
        for rho in range(7):
            E,u=eqs(tau,t,rho)
            G=sp.groebner(E+[sp.expand(W*u-1)],W,X,Y,modulus=7,order='grevlex')
            ex=list(G.exprs)
            if ex==[1]:
                res['empty']+=1; continue
            # compute dimension/degree via lex on X,Y after elimination
            GL=sp.groebner(E+[sp.expand(W*u-1)],W,X,Y,modulus=7,order='lex')
            GXY=[g for g in GL.exprs if not g.has(W)]
            special.append((tau,t,rho,GXY))
            res['nonempty']+=1
print(res)
for s in special: print(s)
