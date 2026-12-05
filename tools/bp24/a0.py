# Psi_j top shift part at A0 = (a,b,d) = (0,1,0), with tau*B = Bp (number), tau*C = 1.
import sys, json
sys.path.insert(0,'/home/claude/part22')
from common import load
from flint import fmpq_mpoly_ctx, fmpq, Ordering
P5=load('/home/claude/part20/univ5all.pkl')
ctx=fmpq_mpoly_ctx.get(['X','Y'],Ordering.lex)
X,Y=ctx.gens(); one=ctx.from_dict({(0,0):fmpq(1)}); zero=0*one
def Pn(k,x):
    co=[0,1]
    for _ in range(k):
        der=[i*co[i] for i in range(1,len(co))]
        new=[0]*(len(der)+2)
        for i,c in enumerate(der): new[i+1]+=c; new[i+2]+=c
        co=new
    r=zero; pw=one
    for c in co: r+=c*pw; pw=pw*x
    return r
D=X*Y-one
base={2:D,3:Y,4:-one,5:X}
for k in range(11): base[8+k]=Pn(k,X); base[19+k]=Pn(k,Y)
def top(j,Bp):
    acc=zero
    for m,(cn,cd) in P5[j].items():
        e1,e2=m[6],m[7]
        if e1+e2!=j+1: continue
        if Bp==0 and e1>0: continue
        f=fmpq(cn,cd)*fmpq(Bp)**e1*one
        for i in [2,3,4,5]+list(range(8,30)):
            if m[i]: f=f*base[i]**m[i]
        acc+=f
    return acc
if __name__=='__main__':
    out={}
    for z,Bp in [(0,0),(1,-1)]:
        for j in [1,2,3,4]:
            p=top(j,Bp)
            q=p; k=0
            while True:
                ok,qq=q.divides(D) if hasattr(q,'divides') else (None,None)
                break
            # divide by D^(2j)
            Dp=D**(2*j)
            quo,rem=divmod(p,Dp)
            dens=set()
            for mm,c in quo.to_dict().items(): dens.add(int(c.q))
            print('z',z,'j',j,'terms',len(p),'rem zero',rem.is_zero(),'Xi terms',len(quo),'degs',quo.degrees(),'dens',sorted(dens))
            out['%d_%d'%(z,j)]={('%d,%d'%mm):(str(c.p),str(c.q)) for mm,c in quo.to_dict().items()}
    json.dump(out,open('xi.json','w'))
