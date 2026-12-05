# Find polynomial multipliers g_i (total degree <= d) with sum g_i c_i = target, by exact linear algebra.
import sympy as sp, pickle, sys, itertools, time
from sympy.polys.matrices import DomainMatrix
r,B,C,t = sp.symbols('r B C tau')
V=(r,B,C,t)
cs=[sp.Poly(sp.sympify(s),*V) for s in pickle.load(open(sys.argv[1],'rb'))]
target=sp.Poly(sp.sympify(sys.argv[2]),*V)
def monos(d): return [e for e in itertools.product(range(d+1),repeat=4) if sum(e)<=d]
for d in range(0,9):
    t0=time.time()
    unk=[(i,e) for i in range(len(cs)) for e in monos(d)]
    rows={}
    cols=[]
    for j,(i,e) in enumerate(unk):
        prod=cs[i]*sp.Poly(sp.Mul(*[v**k for v,k in zip(V,e)]),*V)
        for m,c in prod.terms():
            rows.setdefault(m,{})[j]=c
    keys=list(rows)
    for m,c in target.terms(): rows.setdefault(m,{})
    keys=list(rows)
    A=[[rows[m].get(j,0) for j in range(len(unk))] for m in keys]
    b=[target.as_dict().get(m,0) for m in keys]
    M=DomainMatrix([[sp.QQ.from_sympy(sp.sympify(x)) for x in row]+[sp.QQ.from_sympy(sp.sympify(y))] for row,y in zip(A,b)],(len(keys),len(unk)+1),sp.QQ)
    R,piv=M.rref()
    ok = len(unk) not in piv
    print('d',d,'unknowns',len(unk),'eqs',len(keys),'solvable',ok,'%.1fs'%(time.time()-t0)); sys.stdout.flush()
    if ok:
        Rl=R.to_Matrix()
        sol=[0]*len(unk)
        for row_i,pc in enumerate(piv): sol[pc]=Rl[row_i,len(unk)]
        gs=[0]*len(cs)
        for (i,e),s in zip(unk,sol):
            if s!=0: gs[i]+=s*sp.Mul(*[v**k for v,k in zip(V,e)])
        chk=sp.expand(sum(g*c.as_expr() for g,c in zip(gs,cs))-target.as_expr())
        print('check',chk)
        pickle.dump([str(sp.expand(g)) for g in gs],open(sys.argv[3],'wb'))
        for i,g in enumerate(gs): print(' g%d ='%i, sp.expand(g))
        break
