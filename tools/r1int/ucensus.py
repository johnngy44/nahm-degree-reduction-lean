import pickle, time
from flint import nmod_mpoly_ctx, nmod_poly, fq_default_ctx, fq_default_poly_ctx, Ordering
XI=pickle.load(open('xi.pkl','rb'))
ctx=nmod_mpoly_ctx.get(['X','Y'],ordering=Ordering.lex,modulus=7)
X,Y=ctx.gens()
def md(nu,de): return nu*pow(de,-1,7)%7
def xi(j,Bb,Cb):
    d={}
    for (eB,eC,eX,eY),v in XI[j].items():
        c=md(*v)*pow(Bb,eB,7)*pow(Cb,eC,7)%7
        if c: d[(eX,eY)]=(d.get((eX,eY),0)+c)%7
    return ctx.from_dict({k:v for k,v in d.items() if v})
G=X*Y-1
bad=X*(X+1)*Y*(Y+1)*G
def uni(p):  # nmod_mpoly in X only -> nmod_poly
    cs={}
    for m,c in zip(p.monoms(),p.coeffs()):
        assert m[1]==0; cs[m[0]]=int(c)
    if not cs: return nmod_poly([],7)
    return nmod_poly([cs.get(i,0) for i in range(max(cs)+1)],7)
t0=time.time()
res={}
for Bb in range(7):
  for Cb in range(7):
    base=[xi(j,Bb,Cb) for j in (2,3,4)]
    for r in range(7):
        fs=[f for f in base+[xi(1,Bb,Cb)-r*G] if not f.is_zero()]
        # common gcd (curve component)?
        g=fs[0]
        for f in fs[1:]: g=g.gcd(f)
        if not g.is_constant():
            # remove bad factors from g
            gg=g
            curve = None
            for fac,e in g.factor()[1]:
                if bad.gcd(fac).is_constant(): curve=fac
            if curve is not None:
                res[(Bb,Cb,r)]=('curve',str(curve)); continue
        # resultants in Y
        Rs=[]
        for i in range(len(fs)):
            for k in range(i+1,len(fs)):
                R=fs[i].resultant(fs[k],'Y')
                Rs.append(uni(R))
        Rg=None
        for R in Rs:
            if R.is_zero(): continue
            Rg=R if Rg is None else Rg.gcd(R)
        if Rg is None: res[(Bb,Cb,r)]=('zero-res',); continue
        pts=[]
        for fac,e in Rg.factor()[1]:
            f=fac.degree()
            if fac.degree()==1 and int(fac.coeffs()[0])==0: continue
            F=fq_default_ctx(7,f) if f>1 else fq_default_ctx(7,1)
            PR=fq_default_poly_ctx(F)
            # roots of fac in F
            fp=PR([F(int(c)) for c in fac.coeffs()])
            roots=[rt for rt,_ in fp.roots()]
            for x0 in roots[:1]:   # one representative per closed point in X
                # univariate in Y over F: gcd of fs(x0,Y)
                gY=None
                for fpoly in fs:
                    cs={}
                    for m,c in zip(fpoly.monoms(),fpoly.coeffs()):
                        cs[m[1]]=cs.get(m[1],F(0))+F(int(c))*x0**m[0]
                    py=PR([cs.get(i,F(0)) for i in range(max(cs)+1)]) if cs else PR([])
                    gY=py if gY is None else gY.gcd(py)
                if any(v==0 for v in [x0,x0+1]): continue
                if gY.degree()<1: continue
                for fy,e in gY.factor()[1]:
                    yb=PR([F(0),F(1)]); y1=PR([F(1),F(1)]); yg=PR([F(-1),x0])
                    if any(fy.gcd(q).degree()>0 for q in (yb,y1,yg)): continue
                    pts.append((f*fy.degree(), str(x0), str(fy), e))
        res[(Bb,Cb,r)]=('pts',pts)
print(f'{time.time()-t0:.0f}s')
from collections import Counter
print(Counter(v[0] for v in res.values()))
cnt=Counter()
for k,v in res.items():
    if v[0]=='pts': cnt[len(v[1])]+=1
print('pts per entry (reps of X-closed points x Y roots):',cnt)
for k,v in res.items():
    if v[0]!='pts' or len(v[1])>0: print(k,v)
pickle.dump(res,open('ucensus.pkl','wb'))
