"""Psi_j = D^(3j) lambda_j from Section 3, with FLINT polynomials (same definitions as psi.py).
T_j is kept as a Laurent expansion sum_m c_{j,m} D^(-m); Psi_j = sum_m c_m D^(3j-m)."""
import flint
from fractions import Fraction
from math import factorial
NAMES=('a','b','d','B','C','X','Y')
CTX=flint.fmpq_mpoly_ctx.get(NAMES,'degrevlex')
a,b,d,B,C,X,Y=CTX.gens()
Q=lambda x: flint.fmpq(Fraction(x).numerator,Fraction(x).denominator)
def bernoulli(n):
    Bn=[Fraction(1)]
    for m in range(1,n+1):
        Bn.append(-sum(Fraction(factorial(m+1),factorial(k)*factorial(m+1-k))*Bn[k] for k in range(m))/(m+1))
    if n>=1: Bn[1]=Fraction(-1,2)
    return Bn[n]
def P_list(nmax, var):
    """P_0 .. P_nmax evaluated at a variable (as flint polys): P_{n+1} = u(1+u) P_n'(u)"""
    # univariate coefficient lists in u
    polys=[[0,1]]
    for _ in range(nmax):
        p=polys[-1]; dp=[k*p[k] for k in range(1,len(p))]           # derivative
        q=[0]*(len(dp)+2)
        for k,c in enumerate(dp): q[k+1]+=c; q[k+2]+=c               # u(1+u) * dp
        polys.append(q)
    return [sum((Q(c)*var**k for k,c in enumerate(p) if c), CTX.from_dict({})) for p in polys]
def U_dict(n, PX, PY, Bv, Cv):
    """U_n as {(e1,e2): coefficient poly}"""
    out={}
    def add(k,v):
        out[k]=out.get(k,CTX.from_dict({}))+v
    for j in range(0,(n+2)//2+1):
        e=n-2*j+2
        if e<0 or n-j<0: continue
        c=Fraction(bernoulli(j)*(-1)**e,factorial(j)*factorial(e))
        add((e,0),-Q(c)*PX[n-j]); add((0,e),-Q(c)*PY[n-j])
    if n==1: add((1,0),-Bv); add((0,1),-Cv)
    return {k:v for k,v in out.items() if not v.is_zero()}
def mul_z(A,Bd):
    out={}
    for (i1,k1),p in A.items():
        for (i2,k2),q in Bd.items():
            key=(i1+i2,k1+k2); out[key]=out.get(key,CTX.from_dict({}))+p*q
    return out
def psi(jmax, a_=a,b_=b,d_=d,B_=B,C_=C,X_=X,Y_=Y):
    N=2*jmax
    PX=P_list(N,X_); PY=P_list(N,Y_)
    Us={n:U_dict(n,PX,PY,B_,C_) for n in range(1,N+1)}
    # exp(sum U_n s^n) as series in s with z-dict coefficients: E_m for m = 0..N
    one={(0,0):CTX.from_dict({(0,)*7:flint.fmpq(1)})}
    S=[{}]+[Us[n] for n in range(1,N+1)]
    Ex=[one]+[{} for _ in range(N)]
    term=[one]+[{} for _ in range(N)]
    for k in range(1,N+1):
        new=[{} for _ in range(N+1)]
        for m1 in range(N+1):
            if not term[m1]: continue
            for n in range(1,N+1-m1):
                pr=mul_z(term[m1],S[n])
                for key,v in pr.items(): new[m1+n][key]=new[m1+n].get(key,CTX.from_dict({}))+v
        term=[{key:v*Q(Fraction(1,k)) for key,v in t.items()} for t in new]
        for m in range(N+1):
            for key,v in term[m].items(): Ex[m][key]=Ex[m].get(key,CTX.from_dict({}))+v
    S11=d_+Y_; S22=a_+X_; S12=-b_
    def moment_num(i,k):
        tot=CTX.from_dict({})
        for m in range(0,min(i,k)+1):
            if (i-m)%2 or (k-m)%2: continue
            p,q=(i-m)//2,(k-m)//2
            c=Fraction(factorial(i)*factorial(k),factorial(p)*factorial(q)*factorial(m)*2**(p+q))
            tot+=Q(c)*S11**p*S22**q*S12**m
        return tot
    # T_j as {m: c} meaning sum c * D^(-m)
    T=[{0:CTX.from_dict({(0,)*7:flint.fmpq(1)})}]
    for j in range(1,jmax+1):
        Tj={}
        for (i,k),cpoly in Ex[2*j].items():
            if (i+k)%2: continue
            m=(i+k)//2; Tj[m]=Tj.get(m,CTX.from_dict({}))+cpoly*moment_num(i,k)
        T.append(Tj)
    def lmul(A,Bd):
        out={}
        for m1,p in A.items():
            for m2,q in Bd.items(): out[m1+m2]=out.get(m1+m2,CTX.from_dict({}))+p*q
        return out
    def ladd(A,Bd,c=1):
        out=dict(A)
        for m,q in Bd.items(): out[m]=out.get(m,CTX.from_dict({}))+q*Q(c)
        return out
    lam=[None]
    for n in range(1,jmax+1):          # lambda_n = T_n - (1/n) sum_{k<n} k lambda_k T_{n-k}
        acc=dict(T[n])
        for k in range(1,n):
            acc=ladd(acc,lmul(lam[k],T[n-k]),Fraction(-k,n))
        lam.append(acc)
    Dexpr=(a_+X_)*(d_+Y_)-b_**2
    out=[]
    for j in range(1,jmax+1):
        tot=CTX.from_dict({})
        for m,c in lam[j].items():
            assert 3*j-m>=0, ('negative D power',j,m)
            if not c.is_zero(): tot+=c*Dexpr**(3*j-m)
        out.append(tot)
    return out
def to_sympy(p):
    import sympy as sp
    syms=sp.symbols(' '.join(NAMES))
    return sp.Add(*[sp.Rational(int(c.p),int(c.q))*sp.Mul(*[v**e for v,e in zip(syms,m)]) for m,c in zip(p.monoms(),p.coeffs())])
if __name__=='__main__':
    import time, pickle
    t0=time.time(); R1,P2=psi(2); print('Psi_1, Psi_2',f'{time.time()-t0:.1f}s')
    xy=lambda p: {(m[5],m[6]) for m in p.monoms()}
    S2=xy(P2); n=6
    print('Psi_2: XY-monomials',len(S2),'total XY degree',max(i+j for i,j in S2),'in octagon P6:',all(i<=n and j<=n and (i,j) not in [(0,0),(0,n),(n,0),(n,n)] for i,j in S2),'terms',len(P2.monoms()))
    t0=time.time(); R1,P2,P3=psi(3); print('Psi_3',f'{time.time()-t0:.1f}s')
    S3=xy(P3); n=9
    print('Psi_3: XY-monomials',len(S3),'total XY degree',max(i+j for i,j in S3),'in octagon P9:',all(i<=n and j<=n and (i,j) not in [(0,0),(0,n),(n,0),(n,n)] for i,j in S3),'terms',len(P3.monoms()))
    pickle.dump({'R1':str(R1),'Psi2':str(P2),'Psi3':str(P3)},open('psi123.pkl','wb'))
