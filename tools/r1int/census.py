import pickle, time, itertools
from flint import nmod_poly, nmod
p7=7
L=pickle.load(open('lead.pkl','rb'))  # j -> {(al,be,ga,de,h,hi,B,C):(num,den)}
def md(nu,de): return nu*pow(de,-1,7)%7
Hm={j:[(m,md(*v)) for m,v in L[j].items() if md(*v)] for j in L}
dirs=[d for d in itertools.product(range(7),repeat=3) if d!=(0,0,0) and next(x for x in d if x)==1]
assert len(dirs)==57
def poly_from(dct):  # dct: exponent(int, may be negative) -> coeff
    if not dct: return None,0
    lo=min(dct); 
    cs=[0]*(max(dct)-lo+1)
    for e,c in dct.items(): cs[e-lo]=(cs[e-lo]+c)%7
    return nmod_poly(cs,7), lo
# L(h) = al/h - 2be + ga h as Laurent dict
def lpow(Ld, n):
    r={0:1}
    for _ in range(n):
        nr={}
        for e1,c1 in r.items():
            for e2,c2 in Ld.items():
                nr[e1+e2]=(nr.get(e1+e2,0)+c1*c2)%7
        r={e:c for e,c in nr.items() if c}
    return r
t0=time.time()
out={}
stats={}
for (al,be,ga) in dirs:
    Ld={k:v%7 for k,v in {-1:al,0:-2*be,1:ga}.items() if v%7}
    Lp=[lpow(Ld,n) for n in range(25)]
    for Bb in range(7):
        for Cb in range(7):
            base={}
            for j in range(1,5):
                acc={}
                for (ea,eb,eg,ed,eh,ehi,eB,eC),c in Hm[j]:
                    cc=c*pow(al,ea,7)*pow(be,eb,7)*pow(ga,eg,7)*pow(Bb,eB,7)*pow(Cb,eC,7)%7
                    if not cc: continue
                    for e,c2 in Lp[ed].items():
                        k=eh-ehi+e
                        acc[k]=(acc.get(k,0)+cc*c2)%7
                base[j]={k:v for k,v in acc.items() if v}
            # rho h^3 delta^3 term
            rt={}
            for e,c2 in Lp[3].items(): rt[3+e]=(rt.get(3+e,0)+c2)%7
            for rho in range(7):
                F1=dict(base[1])
                for k,v in rt.items(): F1[k]=(F1.get(k,0)-rho*v)%7
                F1={k:v for k,v in F1.items() if v}
                polys=[]
                for F in [F1,base[2],base[3],base[4]]:
                    pp,lo=poly_from(F)
                    if pp is not None and not pp.is_zero(): polys.append(pp)
                if not polys: out[(al,be,ga,Bb,Cb,rho)]='flat'; continue
                g=polys[0]
                for q in polys[1:]: g=g.gcd(q)
                if g.is_zero(): out[(al,be,ga,Bb,Cb,rho)]='flat'; continue
                # remove h, h+1, h*L(h)
                hL,_=poly_from({e+1:c for e,c in Ld.items()})
                rem=[nmod_poly([0,1],7), nmod_poly([1,1],7), hL]
                for r in rem:
                    if r.degree()<1: continue
                    while True:
                        q,rr=divmod(g,r) if False else (None,None)
                        gg=g.gcd(r)
                        if gg.degree()<1: break
                        g=g//gg
                # squarefree part
                fac=g.factor()[1] if g.degree()>0 else []
                deg=sum(f.degree() for f,e in fac)
                mult=any(e>1 for f,e in fac)
                out[(al,be,ga,Bb,Cb,rho)]=(deg,mult,[ (list(int(c) for c in f.coeffs()),e) for f,e in fac])
print(f'{time.time()-t0:.0f}s')
from collections import Counter
print(Counter(v if v=='flat' else (v[0],v[1]) for v in out.values()))
pickle.dump(out,open('census.pkl','wb'))
