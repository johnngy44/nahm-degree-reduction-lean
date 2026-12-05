import pickle, itertools
from flint import fq_default_ctx, fq_default_poly_ctx
L=pickle.load(open('lead.pkl','rb')); C=pickle.load(open('census.pkl','rb'))
def md(nu,de): return nu*pow(de,-1,7)%7
Hm={j:[(m,md(*v)) for m,v in L[j].items() if md(*v)] for j in L}
from collections import Counter
need=Counter(); fails=[]
for key,v in C.items():
    if v=='flat' or v[0]==0: continue
    al,be,ga,Bb,Cb,rho=key
    for coeffs,_ in v[2]:
        f=len(coeffs)-1
        F=fq_default_ctx(7,f); PR=fq_default_poly_ctx(F)
        h0=PR([F(c) for c in coeffs]).roots()[0][0]
        d0=F(al)/h0-F(2*be)+F(ga)*h0
        def val(j,dh,dd):
            s=F(0)
            for (ea,eb,eg,ed,eh,ehi,eB,eC),c in Hm[j]:
                cc=c*pow(al,ea,7)*pow(be,eb,7)*pow(ga,eg,7)*pow(Bb,eB,7)*pow(Cb,eC,7)%7
                if not cc: continue
                e=eh-ehi
                # derivative
                if dh: coef=e; e2=e-1; ed2=ed
                elif dd: coef=ed; e2=e; ed2=ed-1
                else: coef=1; e2=e; ed2=ed
                if coef%7==0: continue
                s+=F(cc*coef%7)*h0**e2*d0**ed2 if ed2>=0 else F(0)
            if j==1:
                # -rho h^3 d^3
                if dh: s-=F(3*rho)*h0**2*d0**3
                elif dd: s-=F(3*rho)*h0**3*d0**2
                else: s-=F(rho)*h0**3*d0**3
            return s
        vals=[val(j,0,0) for j in range(1,5)]
        assert all(x==0 for x in vals), (key,vals)
        Jh=[val(j,1,0) for j in range(1,5)]; Jd=[val(j,0,1) for j in range(1,5)]
        ok=[(i+1,k+1) for i,k in itertools.combinations(range(4),2) if Jh[i]*Jd[k]-Jh[k]*Jd[i]!=0]
        if not ok: fails.append((key,coeffs))
        need[tuple(ok[:1])]+=1
        need[('has12' if (1,2) in ok else 'no12')]+=1
        need[('has123' if any(p in ok for p in [(1,2),(1,3),(2,3)]) else 'no123')]+=1
print(need); print('fails',fails)
