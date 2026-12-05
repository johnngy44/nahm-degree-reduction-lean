import pickle, itertools
from flint import nmod_poly, fq_default_ctx, fq_default_poly_ctx
from collections import Counter
exec(open('sub12.py').read().split("res={s:Counter()")[0])
out=Counter(); bad=[]; mult=0; ent={}
for (al,be,ga) in dirs:
    Ld={k:v%7 for k,v in {-1:al,0:-2*be,1:ga}.items() if v%7}
    Lp=[lpow(Ld,n) for n in range(25)]
    hL=tp({e+1:c for e,c in Ld.items()})
    for Bb in range(7):
      for Cb in range(7):
        terms={}
        for j in range(1,4):
            terms[j]=[]
            for (ea,eb,eg,ed,eh,ehi,eB,eC),c in Hm[j]:
                cc=c*pow(al,ea,7)*pow(be,eb,7)*pow(ga,eg,7)*pow(Bb,eB,7)*pow(Cb,eC,7)%7
                if cc: terms[j].append((eh-ehi,ed,cc))
        for rho in range(7):
            T={j:list(terms[j]) for j in terms}
            if rho: T[1].append((3,3,(-rho)%7))
            Fs=[]
            for j in (1,2,3):
                acc={}
                for e,ed,cc in T[j]:
                    for e2,c2 in Lp[ed].items(): acc[e+e2]=(acc.get(e+e2,0)+cc*c2)%7
                acc={k:v for k,v in acc.items() if v}
                if acc: Fs.append(tp(acc))
            if not Fs: continue
            g=Fs[0]
            for q in Fs[1:]: g=g.gcd(q)
            for r in [nmod_poly([0,1],7),nmod_poly([1,1],7),hL]:
                if r is None or r.degree()<1: continue
                while True:
                    gg=g.gcd(r)
                    if gg.degree()<1: break
                    g=g//gg
            if g.degree()<1: continue
            fac=g.factor()[1]
            if any(e>1 for _,e in fac): mult+=1
            for f,_ in fac:
                F=fq_default_ctx(7,f.degree()); PR=fq_default_poly_ctx(F)
                h0=PR([F(int(c)) for c in f.coeffs()]).roots()[0][0]
                d0=F(al)/h0-F(2*be)+F(ga)*h0
                def J(j):
                    sh=F(0); sd=F(0)
                    for e,ed,cc in T[j]:
                        if e%7: sh+=F(cc*e%7)*h0**(e-1)*d0**ed
                        if ed%7 and ed>0: sd+=F(cc*ed%7)*h0**e*d0**(ed-1)
                    return sh,sd
                Js={j:J(j) for j in (1,2,3)}
                ok=[(i,k) for i,k in [(1,2),(1,3),(2,3)] if Js[i][0]*Js[k][1]-Js[k][0]*Js[i][1]!=0]
                out[tuple(ok)]+=1
                if not ok: bad.append(((al,be,ga,Bb,Cb,rho),[int(c) for c in f.coeffs()]))
print(out); print('mult entries',mult); print('bad',bad[:10],len(bad))
