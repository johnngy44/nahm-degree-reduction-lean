"""R1 non-cusp candidates: F_j(h, delta)=0 (j=1..4) over F7bar, h != 0,-1, delta != L(h), delta != 0; with/without N(h)=0."""
import pickle, itertools, time
from flint import nmod_mpoly_ctx, nmod_poly, fq_default_ctx, fq_default_poly_ctx, Ordering
L=pickle.load(open('lead.pkl','rb'))
def md(nu,de): return nu*pow(de,-1,7)%7
Hm={j:[(m,md(*v)) for m,v in L[j].items() if md(*v)] for j in L}
ctx=nmod_mpoly_ctx.get(['h','e'],ordering=Ordering.lex,modulus=7)
h,e=ctx.gens()
dirs=[d for d in itertools.product(range(7),repeat=3) if d!=(0,0,0) and next(x for x in d if x)==1]
def uni(p):
    cs={}
    for m,c in zip(p.monoms(),p.coeffs()): cs[m[0]]=int(c)
    return nmod_poly([cs.get(i,0) for i in range(max(cs)+1)],7) if cs else nmod_poly([],7)
t0=time.time(); tot={}; 
for (al,be,ga) in dirs:
  Nh=nmod_poly([al]+[0]*0,7)  # placeholder
  # N(H)=ga H^8 - be(H^7+H) + al
  Nc=[0]*9; Nc[8]=ga; Nc[7]=(-be)%7; Nc[1]=(-be)%7; Nc[0]=al%7; Np=nmod_poly(Nc,7)
  for Bb in range(7):
    for Cb in range(7):
      base={}
      for j in range(1,5):
        d={}
        for (ea,eb,eg,ed,eh,ehi,eB,eC),c in Hm[j]:
          cc=c*pow(al,ea,7)*pow(be,eb,7)*pow(ga,eg,7)*pow(Bb,eB,7)*pow(Cb,eC,7)%7
          if cc:
            k=(eh-ehi,ed); d[k]=(d.get(k,0)+cc)%7
        base[j]=d
      for rho in range(7):
        fs=[]
        for j in range(1,5):
          d=dict(base[j])
          if j==1:
            d[(3,3)]=(d.get((3,3),0)-rho)%7
          d={k:v for k,v in d.items() if v}
          if not d: continue
          lo=min(k[0] for k in d)
          fs.append(ctx.from_dict({(k[0]-lo,k[1]):v for k,v in d.items()}))
        if not fs: tot[(al,be,ga,Bb,Cb,rho)]='flat'; continue
        g=fs[0]
        for f in fs[1:]: g=g.gcd(f)
        if not g.is_constant():
          tot[(al,be,ga,Bb,Cb,rho)]=('curve',str(g)); continue
        Rg=None
        for i in range(len(fs)):
          for k in range(i+1,len(fs)):
            R=uni(fs[i].resultant(fs[k],'e'))
            if not R.is_zero(): Rg=R if Rg is None else Rg.gcd(R)
        if Rg is None: tot[(al,be,ga,Bb,Cb,rho)]='zres'; continue
        pts=[]
        for fac,_ in Rg.factor()[1]:
          f=fac.degree()
          F=fq_default_ctx(7,f); PR=fq_default_poly_ctx(F)
          fp=PR([F(int(c)) for c in fac.coeffs()])
          x0=fp.roots()[0][0]
          if x0==0 or x0+1==0: continue
          gY=None
          for fpoly in fs:
            cs={}
            for m,c in zip(fpoly.monoms(),fpoly.coeffs()):
              cs[m[1]]=cs.get(m[1],F(0))+F(int(c))*x0**m[0]
            py=PR([cs.get(i,F(0)) for i in range(max(cs)+1)])
            gY=py if gY is None else gY.gcd(py)
          if gY.degree()<1: continue
          Lx=F(al)/x0-F(2*be)+F(ga)*x0
          Nx=sum((F(c)*x0**i for i,c in enumerate(Nc)),F(0))
          for fy,mu in gY.factor()[1]:
            if fy.degree()==1:
              y0=-fy.coeffs()[0]/fy.coeffs()[1]
              if y0==Lx or y0==0: continue
            pts.append((f*fy.degree(), Nx==0, mu))
        tot[(al,be,ga,Bb,Cb,rho)]=('pts',pts)
print(f'{time.time()-t0:.0f}s')
from collections import Counter
print(Counter(v if isinstance(v,str) else v[0] for v in tot.values()))
allp=[(k,p) for k,v in tot.items() if not isinstance(v,str) and v[0]=='pts' for p in v[1]]
print('points', len(allp), 'with N=0', sum(1 for k,p in allp if p[1]), Counter(p[0] for k,p in allp))
print('N=0 points', [ (k,p) for k,p in allp if p[1]][:20])
pickle.dump(tot,open('r1cand.pkl','wb'))
