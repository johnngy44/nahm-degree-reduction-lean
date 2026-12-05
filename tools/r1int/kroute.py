"""Check: H_j(h,δ) = Σ_m δ^m S1(h)^{e_m} Klo_{j,m}, e_m = max(2j-2m,0), N_m = 2j - m - e_m,
Klo = part of K̃_{j,m} of degree exactly N_m in (a, be, d) with a->α, be->β, d->γ; order(K̃) ≥ N_m."""
import pickle
from flint import fmpq_mpoly_ctx, fmpq, Ordering
from collections import defaultdict
lead=pickle.load(open('lead.pkl','rb'))
# K vars: b X Y0 Q h hi a be d B C (chart2 ctx2 order) -> exponents tuple len 11
ctx=fmpq_mpoly_ctx.get(['al','be','ga','de','h','hi','B','C'],Ordering.lex)
al,be,ga,de,h,hi,B,C=ctx.gens(); one=ctx.from_dict({(0,)*8:fmpq(1)})
S1 = ga*(-1)*h**3 - (be+2*ga)*h**2 + (2*al+be)*h + al   # q/t at t->0 with b=1: d(d-1)h^3 -> -γ h^3 t ...
def red(p):
    out=defaultdict(lambda: fmpq(0))
    for m,c in zip(p.monoms(),p.coeffs()):
        m=list(m); k=min(m[4],m[5]); m[4]-=k; m[5]-=k; out[tuple(m)]+=c
    return ctx.from_dict({m:c for m,c in out.items() if c!=0})
for j in range(1,5):
    KS=pickle.load(open(f'ktil{j}.pkl','rb'))
    H=ctx.from_dict({})
    okord=True
    for m,K in KS.items():
        e=max(2*j-2*m,0); N=2*j-m-e
        if N<0: continue
        lo={}
        for mm,(p,q) in K.items():
            deg=mm[6]+mm[7]+mm[8]
            if deg<N: okord=False
            if deg==N:
                assert mm[0]==mm[1]==mm[2]==mm[3]==0
                key=(mm[6],mm[7],mm[8],0,mm[4],mm[5],mm[9],mm[10])
                lo[key]=lo.get(key,fmpq(0))+fmpq(p,q)
        Klo=ctx.from_dict({k:v for k,v in lo.items() if v!=0})
        H+=de**m*S1**e*Klo
    H=red(H)
    L=ctx.from_dict({(a,b,c,d,e_,f,g,hh):fmpq(*v) for (a,b,c,d,e_,f,g,hh),v in lead[j].items()})
    print(j,'order ok',okord,'equal',red(H-L).is_zero(),len(H))
