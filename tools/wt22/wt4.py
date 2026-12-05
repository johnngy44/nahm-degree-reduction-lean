# Normal form with Q:  ring Z_(7)[b,h,hi,X,Y0,Q,D,U,V] / (h*hi - 1,  Y0^2 + Y0 - (Q + b^3 X(1+X)) hi^3).
# Run from this directory: python3 -I wt4.py 4.   Mirror of NahmDR/Wt22Defs.lean (chartW, normY, formC, wtChk).
# Check: N(h^{3j} Psi_j - C_j(L, Q/6, H D)) has every monomial of weight (Q,U,V: 1; D: 2) >= 2j+1 and contains Q or D.
import pickle,sys,time
from flint import fmpq_mpoly_ctx, fmpq, Ordering
HERE0=__import__('os').path.dirname(__import__('os').path.abspath(__file__))
exec(open(__import__('os').path.join(HERE0,'wt3.py')).read().split("if __name__")[0])   # ctx (b,h,hi,X,Y0,D,U,V), psi(j), q, dq, C, v7
names2=['b','h','hi','X','Y0','Q','D','U','V']
ctx2=fmpq_mpoly_ctx.get(names2,Ordering.lex)
b2,h2,hi2,X2,Y02,Q2,D2,U2,V2=ctx2.gens()
one2=ctx2.from_dict({(0,)*9:fmpq(1)})
def lift(p):   # from ctx to ctx2
    return ctx2.from_dict({(m[0],m[1],m[2],m[3],m[4],0,m[5],m[6],m[7]):c for m,c in p.to_dict().items()})
def red_h2(p):
    out={}
    for m,c in p.to_dict().items():
        m=list(m); k=min(m[1],m[2]); m[1]-=k; m[2]-=k; m=tuple(m); out[m]=out.get(m,0)+c
    return ctx2.from_dict({m:c for m,c in out.items() if c!=0})
cY=(Q2+b2**3*X2*(1+X2))*hi2**3          # Y0^2 = -Y0 + cY
def normal(p):
    # Horner in Y0 with pairs (r0, r1) ~ r0 + r1*Y0
    groups={}
    for m,c in p.to_dict().items():
        n=m[4]; mm=list(m); mm[4]=0; groups.setdefault(int(n),{})[tuple(mm)]=c
    r0=0*one2; r1=0*one2
    for n in range(max(groups) if groups else 0,-1,-1):
        # (r0 + r1 Y0) * Y0 = r1*cY + (r0 - r1) Y0
        r0,r1=red_h2(r1*cY),r0-r1
        if n in groups: r0=r0+ctx2.from_dict(groups[n])
    return red_h2(r0),red_h2(r1)
def wt(m): return int(m[5])+int(m[7])+int(m[8])+2*int(m[6])
if __name__=='__main__':
    J=int(sys.argv[1])
    L2=h2*(b2*U2-h2*V2); T2=Q2/6
    H2=lift(b*X*(1+X)*dq*h)/24; W2=H2*D2
    for j in range(1,J+1):
        t0=time.time()
        Pj=lift(psi(j,False))
        n0,n1=normal(Pj)
        c0,c1=normal(C(j,L2,T2,W2))
        e0,e1=n0-c0,n1-c1
        mw=min([wt(m) for e in (e0,e1) for m in e.to_dict()]+[99])
        qd=all(m[5]>0 or m[6]>0 for e in (e0,e1) for m in e.to_dict())
        iv=min([v7(c) for e in (n0,n1,c0,c1) for c in e.to_dict().values()])
        mxhi=max([m[2] for e in (n0,n1) for m in e.to_dict()]+[0])
        print('j',j,'N(chart) terms',len(n0),len(n1),'N(C) terms',len(c0),len(c1),'E terms',len(e0),len(e1),
              'min weight of E',mw,'(need',2*j+1,') every E monomial has Q or D:',qd,'min v7',iv,'max hi exp',mxhi,'time',round(time.time()-t0,1),flush=True)
