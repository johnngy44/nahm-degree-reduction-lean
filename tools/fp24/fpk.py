# flat pairs z̄ = c (1..5): base at ℓ = u + c, τB = ℓ, τC = 1; check divisibility by t^{2j} τ; K̄ = coeff of t^{2j} τ at u = 0
import sys, json
src=open('base2.py').read().split("z=int(sys.argv[1]); j=int(sys.argv[2])")[0]
exec(src)
from fractions import Fraction as Fr
c0=int(sys.argv[1]); out=[]
for j in (1,2,3,4):
    l = u + c0
    a=t*l*l; b=one+t*l; d=t*one; Y=Xi
    Bn=l
    base={2:Dv,3:d+Y,4:-b,5:a+X}
    for k in range(11): base[8+k]=Pn(k,X); base[19+k]=Pn(k,Y)
    pw={}
    def power(i,e):
        if (i,e) not in pw: pw[(i,e)]=one if e==0 else canc(power(i,e-1)*base[i])
        return pw[(i,e)]
    acc=zero
    for m,(cn,cd) in P5[j].items():
        e1,e2=m[6],m[7]; s=j+1-e1-e2
        f=fmpq(cn,cd)*ta**s*X**(3*j)*Bn**e1
        for i in [2,3,4,5]+list(range(8,30)):
            if m[i]: f=canc(f*power(i,m[i]))
        acc+=f
    acc=canc(acc)
    Dval=canc(t*Xi*(X-l)**2)
    dd={}
    for mm,c in acc.to_dict().items():
        e=mm[5]; m2=list(mm); m2[5]=0; dd.setdefault(e,{})[tuple(m2)]=c
    E=max(dd); r=ctx.from_dict(dd[E])
    for e in range(E-1,-1,-1): r=canc(r*Dval)+ctx.from_dict(dd.get(e,{}))
    r=canc(r)
    if j==1:
        # E0 base: τ² X³ Ψ1 − t² (1/2) (X−ℓ)^6 /X^3 ... : subtract R* X^3 δ^3 t^2 with δ = (X-ℓ)^2/X, R* = 1/2
        r = canc(r - fmpq(1,2)*t**2*canc((X-l)**6))
    mint=min(mm[2] for mm in r.to_dict()) if len(r) else None
    minta=min(mm[4] for mm in r.to_dict()) if len(r) else None
    kb={}
    for mm,c in r.to_dict().items():
        if mm[2]==2*j and mm[3]==0 and mm[4]==1:
            kb[int(mm[0])-int(mm[1])]=kb.get(int(mm[0])-int(mm[1]),0)+Fr(int(c.p),int(c.q))
    dens=set()
    for mm,c in r.to_dict().items():
        q=int(c.q)
        while q%7==0: dens.add(7); q//=7
    out.append({str(e):[v.numerator,v.denominator] for e,v in kb.items()})
    print(j,'terms',len(r),'min t-deg',mint,'(need',2*j,') min τ-deg',minta,'7 in denominators:',bool(dens),flush=True)
json.dump(out,open('kbar%d.json'%c0,'w'))
