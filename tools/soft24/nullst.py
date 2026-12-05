# Find A_j in F7[y] with sum A_j N_j = y^alpha (mod 7), for face polynomials in 1 or 2 unit variables.
import pickle, itertools
from fractions import Fraction as Fr
P=7
def fr7(c):
    c=Fr(c); assert c.denominator%P!=0
    return c.numerator*pow(c.denominator,P-2,P)%P
def solve_mod(A,b):
    # A: list of rows (lists), b: list; returns x or None (mod P)
    n=len(A); m=len(A[0]) if A else 0
    M=[row[:]+[bb] for row,bb in zip(A,b)]
    piv=[]; r=0
    for c in range(m):
        pr=next((i for i in range(r,n) if M[i][c]%P),None)
        if pr is None: continue
        M[r],M[pr]=M[pr],M[r]; inv=pow(M[r][c],P-2,P)
        M[r]=[x*inv%P for x in M[r]]
        for i in range(n):
            if i!=r and M[i][c]%P:
                f=M[i][c]; M[i]=[(x-f*y)%P for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
        if r==n: break
    for i in range(r,n):
        if M[i][m]%P: return None
    x=[0]*m
    for i,c in enumerate(piv): x[c]=M[i][m]
    return x
def monos(nv,deg):
    return [e for e in itertools.product(range(deg+1),repeat=nv) if sum(e)<=deg]
def find_cert(Ns,nv,dmax=8,amax=12):
    # Ns: list of dict{exp tuple: Fraction}
    Ns=[{e:fr7(c) for e,c in N.items() if fr7(c)} for N in Ns]
    for dA in range(0,dmax+1):
        cols=[(jj,e) for jj in range(len(Ns)) for e in monos(nv,dA)]
        prods={}
        for ci,(jj,e) in enumerate(cols):
            for f,c in Ns[jj].items():
                k=tuple(x+y for x,y in zip(e,f)); prods.setdefault(k,{})[ci]=c
        keys=sorted(prods)
        for tot in range(0,amax+1):
            for alpha in [e for e in itertools.product(range(tot+1),repeat=nv) if sum(e)==tot]:
                ks=sorted(set(keys)|{alpha})
                A=[[prods.get(k,{}).get(ci,0) for ci in range(len(cols))] for k in ks]
                b=[1 if k==alpha else 0 for k in ks]
                x=solve_mod(A,b)
                if x is not None:
                    cert=[{} for _ in Ns]
                    for ci,(jj,e) in enumerate(cols):
                        if x[ci]: cert[jj][e]=x[ci]
                    return alpha,cert
    return None
