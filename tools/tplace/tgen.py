import pickle, flint, sys
from fractions import Fraction as Fr
from collections import defaultdict
class P(pickle.Unpickler):
    def find_class(self,m,n):
        if (m,n)==('flint.types.fmpz','fmpz'): return flint.fmpz
        raise pickle.UnpicklingError('refused')
psi=P(open('psi8_3.pkl','rb')).load()
names=['h','D','B','W','H','t']
ctx=flint.fmpq_mpoly_ctx.get(names,'lex')
h,D,B,W,H,t=ctx.gens()
one=ctx.from_dict({(0,)*6:1})
def v7(fr):
    n,d=fr.numerator,fr.denominator; v=0
    while n%7==0: n//=7; v+=1
    while d%7==0: d//=7; v-=1
    return v
q=t*(t-one); DW=D*W
P2=H**8*(-8*DW**3*q+24*DW**2*H**2*q**2-30*DW*H**4*q**3+15*H**6*q**4)*flint.fmpq(1,48)
P3=H**13*q**2*(144*DW**4-768*DW**3*H**2*q+1800*DW**2*H**4*q**2-2160*DW*H**6*q**3+1105*H**8*q**4)*flint.fmpq(1,1152)
out={}
for j in (1,2,3):
    p={tuple(int(e) for e in k):Fr(*c) for k,c in psi[j].items()}
    groups=defaultdict(dict); a=0
    for m,c in p.items():
        assert m[0]==0 and m[1]==0
        qq,cc=m[3],m[7]; a=max(a,qq+cc)
        groups[(qq,cc)][m]=c
    G=ctx.from_dict({})
    Ys=h*h+D-t*H; Cs=W-h*B
    for (qq,cc),dd in groups.items():
        byX=defaultdict(dict)
        for m,c in dd.items():
            byX[m[2]][(m[4],0,m[6],0,0,m[5])]=flint.fmpq(c.numerator,c.denominator)
        A=ctx.from_dict({})
        for e,d2 in byX.items(): A+=ctx.from_dict(d2)*(H-one)**e
        G+=A*Ys**qq*Cs**cc*H**(a-qq-cc)
    Gd={tuple(int(x) for x in k):Fr(int(v.p),int(v.q)) for k,v in G.to_dict().items()}
    # special / principal
    if j==1:
        k=(0,3,2,0,3,0); assert Gd[k]==Fr(1,2); del Gd[k]; prin=None
    else:
        Pd={tuple(int(x) for x in k):Fr(int(v.p),int(v.q)) for k,v in (P2 if j==2 else P3).to_dict().items()}
        tight={m:c for m,c in Gd.items() if m[0]==0 and m[2]==0 and m[1]==m[3]}
        print('j',j,'principal matches closed form:',tight==Pd, len(tight))
        for m in tight: del Gd[m]
    bad=[m for m in Gd if m[1]<2*m[2]+m[3]]
    prinleft=[m for m in Gd if m[0]==0 and m[2]==0 and m[1]==m[3]]
    nonint=[m for m,c in Gd.items() if v7(c)<0]
    print('j',j,'a',a,'R terms',len(Gd),'bad',len(bad),'principal left',len(prinleft),'nonint',len(nonint),
          'max u',max(m[2] for m in Gd),'max u+v',max(m[2]+m[3] for m in Gd),'max l',max(m[1] for m in Gd),
          'max v',max(m[3] for m in Gd),'max e',max(m[4] for m in Gd))
    out[j]=(a,Gd)
pickle.dump({j:(a,{k:(c.numerator,c.denominator) for k,c in G.items()}) for j,(a,G) in out.items()},open('tform.pkl','wb'))
