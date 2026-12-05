import pickle, itertools
from flint import nmod_poly
from collections import Counter
L=pickle.load(open('lead.pkl','rb'))
def md(nu,de): return nu*pow(de,-1,7)%7
Hm={j:[(m,md(*v)) for m,v in L[j].items() if md(*v)] for j in L}
dirs=[d for d in itertools.product(range(7),repeat=3) if d!=(0,0,0) and next(x for x in d if x)==1]
def lpow(Ld,n):
    r={0:1}
    for _ in range(n):
        nr={}
        for e1,c1 in r.items():
            for e2,c2 in Ld.items(): nr[e1+e2]=(nr.get(e1+e2,0)+c1*c2)%7
        r={e:c for e,c in nr.items() if c}
    return r
def tp(d):
    if not d: return None
    lo=min(d); cs=[0]*(max(d)-lo+1)
    for e,c in d.items(): cs[e-lo]=c
    return nmod_poly(cs,7)
res={s:Counter() for s in ['12','123','1234']}
for (al,be,ga) in dirs:
    Ld={k:v%7 for k,v in {-1:al,0:-2*be,1:ga}.items() if v%7}
    Lp=[lpow(Ld,n) for n in range(25)]
    hL=tp({e+1:c for e,c in Ld.items()})
    for Bb in range(7):
      for Cb in range(7):
        base={}
        for j in range(1,5):
            acc={}
            for (ea,eb,eg,ed,eh,ehi,eB,eC),c in Hm[j]:
                cc=c*pow(al,ea,7)*pow(be,eb,7)*pow(ga,eg,7)*pow(Bb,eB,7)*pow(Cb,eC,7)%7
                if not cc: continue
                for e,c2 in Lp[ed].items(): acc[eh-ehi+e]=(acc.get(eh-ehi+e,0)+cc*c2)%7
            base[j]={k:v for k,v in acc.items() if v}
        for rho in range(7):
            F1=dict(base[1])
            for e,c2 in Lp[3].items(): F1[3+e]=(F1.get(3+e,0)-rho*c2)%7
            F1={k:v for k,v in F1.items() if v}
            Fs=[F1,base[2],base[3],base[4]]
            for name,idx in [('12',[0,1]),('123',[0,1,2]),('1234',[0,1,2,3])]:
                ps=[tp(Fs[i]) for i in idx if Fs[i]]
                if not ps: res[name][('flat',rho==0)]+=1; continue
                g=ps[0]
                for q in ps[1:]: g=g.gcd(q)
                for r in [nmod_poly([0,1],7),nmod_poly([1,1],7),hL]:
                    if r is None or r.degree()<1: continue
                    while True:
                        gg=g.gcd(r)
                        if gg.degree()<1: break
                        g=g//gg
                res[name][(g.degree(), rho==0)]+=1
for k,v in res.items(): print(k, sorted(v.items(), key=str))
