# The leading census of Lemma 22.3: for each of the 5600 fibres (regular residue, direction, rho) a derivation
# in the format of NahmDR/Deriv7.lean, checked by the mirror checker of deriv.py.
# Expected output: {'empty': 5300, 'point': 268, 'curve': 32}.
# Run: python3 -I census.py   (from this folder, after qtop.py)
import pickle,sys,itertools,time,collections
exec(open('deriv.py').read())
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
Q=R_(open('Qtop.pkl','rb')).load()
def disc3(c3,c2,c1,c0): return (c2*c2*c1*c1-4*c3*c1**3-4*c2**3*c0-27*c3*c3*c0*c0+18*c3*c2*c1*c0)%p
def Ereg(a,b,d):
    De=a*d-b*b
    return (b*(a-1)*(d-1)*(De-a)*(De-d)*(De-a-d+1)*disc3(d*(d-1),b*(b+2*d-1),b*(2*a-1+b),a*(a-1)))%p
regs=[(a,b,d) for a in range(p) for b in range(p) for d in range(p) if Ereg(a,b,d)]
dirs=[(1,v) for v in range(p)]+[(0,1)]
def spec(j,a,b,d,u,v):
    out=collections.defaultdict(int)
    for m,(n,den) in Q[j].items():
        c=(n%p)*inv(den)%p
        c=c*pow(a,m[2],p)*pow(b,m[3],p)*pow(d,m[4],p)*pow(u,m[5],p)*pow(v,m[6],p)%p
        if c: out[(m[0],m[1])]=(out[(m[0],m[1])]+c)%p
    return norm(out)
one=const(1)
def exactdiv(N,axis,x1):
    H=divlin(N,axis,x1)
    lin=sub(Xv if axis=='X' else Yv,const(x1))
    assert not sub(N,mul(lin,H)), 'inexact'
    return H
def vertical_final(S_idx_L1,F2,F3,Dp,x1,nS):
    """smalls = [E0,F2,F3,...,L1 at index S_idx_L1]; returns final step deriving 1, or None."""
    if x1%p==0: return ('s',[{}]*S_idx_L1+[one],1,[1,0,0,0,0],one,1)
    if (x1+1)%p==0: return ('s',[{}]*S_idx_L1+[one],1,[0,1,0,0,0],one,1)
    ld=linedata(F2,F3,x1,'X',[Yv,add(Yv,one),Dp])
    if ld is None: return None
    P,Qq,es,c=ld
    Pb,Qb=uy(P),uy(Qq)
    Uu=mul(mul(pw(Yv,es[0]),pw(add(Yv,one),es[1])),pw(Dp,es[2]))
    N=sub(add(mul(Pb,F2),mul(Qb,F3)),smul(c,Uu))
    M=exactdiv(N,'X',x1)
    gs=[{},Pb,Qb]+[{}]*(S_idx_L1-3)+[smul(-1,M)]
    return ('s',gs,c,[0,0,es[0],es[1],es[2]],one,1)
def build(a,b,d,u,v,rho):
    i2=inv(2)
    al0,al1=(i2*u*u-rho*a)%p,(-rho)%p
    be0,be1=(i2*d*u*u-b*u*v+i2*a*v*v-rho*(a*d-b*b))%p,(i2*v*v-rho*d)%p
    A=ux([al0,al1]); B=ux([be0,be1])
    Dp=sub(mul(add(const(a),Xv),add(const(d),Yv)),const(b*b))
    E0=add(mul(A,Yv),B)
    F2=spec(2,a,b,d,u,v); F3=spec(3,a,b,d,u,v)
    S0=[E0,F2,F3]; U0=[Xv,add(Xv,one),Yv,add(Yv,one),Dp]
    steps=[]
    if al0==0 and al1==0:
        # E0 = B
        if be1==0:
            if be0==0: return S0,U0,None,'E0=0'
            return S0,U0,[('s',[one],be0,[0]*5,one,1)],None
        x1=(-be0*inv(be1))%p
        L1=sub(Xv,const(x1))
        steps.append(('s',[one],be1,[0]*5,L1,1))
        fin=vertical_final(3,F2,F3,Dp,x1,4)
        if fin is None: return S0,U0,None,'vert-nonempty'
        return S0,U0,steps+[fin],None
    res=(al0*be1-al1*be0)%p
    if al1==0 or res!=0:
        if al1==0: s,t=inv(al0),0
        else: s,t=be1*inv(res)%p,(-al1*inv(res))%p
        W=sub(const(s),smul(t,Yv))
        steps.append(('u',[const(-t)],1,[0]*5,W,A))            # units[5]=A
        if not B:  return S0,U0,steps+[('s',[one],1,[0,0,1,0,0,1],one,1)],None
        steps.append(('u',[one],-1,[0,0,1,0,0,1],one,B))        # units[6]=B
        AmB=sub(A,B)
        if not AmB: return S0,U0,steps+[('s',[one],1,[0,0,0,1,0,1],one,1)],None
        steps.append(('u',[const(-1)],1,[0,0,0,1,0,1],one,AmB)) # units[7]=A-B
        aX=add(const(a),Xv)
        Dt=sub(mul(aX,sub(smul(d,A),B)),smul(b*b,A))
        if not Dt: return S0,U0,steps+[('s',[aX],1,[0,0,0,0,1,1],one,1)],None
        steps.append(('u',[smul(-1,aX)],1,[0,0,0,0,1,1],one,Dt)) # units[8]=Dt
        n2,R2,G2=elim(F2,A,B); n3,R3,G3=elim(F3,A,B)
        steps.append(('s',[smul(-1,G2),pw(A,n2)],1,[0]*9,R2,1))   # smalls[3]=R2
        steps.append(('s',[smul(-1,G3),{},pw(A,n3)],1,[0]*9,R3,1)) # smalls[4]=R3
        if not R2 and not R3: return S0,U0,None,'curve'
        g,P,Qq=xgcd(coefX(R2),coefX(R3))
        es=[]
        for uu in [[0,1],[1,1],coefX(A),coefX(B),coefX(AmB),coefX(Dt)]:
            e,g=strip(g,uu); es.append(e)
        esfull=[es[0],es[1],0,0,0,es[2],es[3],es[4],es[5]]
        # factors of Dt that divide g: each gcd h = gcd(g, Dt) is a unit (Dt = psi*h), at most two rounds
        for _ in range(2):
            h,_,_=xgcd(g,coefX(Dt))
            if len(h)<2: break
            h=psm(inv(h[-1]),h)
            psi,rem=pdivmod(coefX(Dt),h); assert not rem
            steps.append(('u',[],1,[0]*8+[1]+[0]*(len(esfull)-9),ux(psi),ux(h)))   # new unit h
            e,g=strip(g,h); esfull=esfull+[e]
        if len(g)==1:
            steps.append(('s',[{},{},{},ux(P),ux(Qq)],g[0],esfull,one,1))
            return S0,U0,steps,None
        # g = c (X-x0)^m ?
        m=len(g)-1; c=g[-1]
        roots=[x for x in range(p) if pev(g,x)==0]
        if len(roots)!=1 or trim(psm(c,coefX(pw(sub(Xv,const(roots[0])),m))))!=trim(g): return S0,U0,None,'multi'
        x0=roots[0]
        steps.append(('s',[{},{},{},ux(P),ux(Qq)],c,esfull,sub(Xv,const(x0)),m))   # smalls[5]=X-x0
        y0=(-pev([be0,be1],x0)*inv(pev([al0,al1],x0)))%p
        K=(be1+y0*al1)%p
        steps.append(('s',[one,{},{},{},{},const(-K)],1,[0,0,0,0,0,1],sub(Yv,const(y0)),1))
        return S0,U0,steps,(x0,y0)
    # lines: A = al1 (X-x1), B = be1 (X-x1)
    x1=(-al0*inv(al1))%p
    assert (be0+be1*x1)%p==0
    L1=sub(Xv,const(x1)); y1=(-be1*inv(al1))%p
    if y1==0: steps.append(('s',[one],al1,[0,0,1,0,0],L1,1))
    elif (y1+1)%p==0: steps.append(('s',[one],al1,[0,0,0,1,0],L1,1))
    else:
        ld=linedata(F2,F3,y1,'Y',[Xv,add(Xv,one),Dp])
        if ld is None: return S0,U0,None,'horiz-nonempty'
        P,Qq,es,c=ld
        Pb,Qb=ux(P),ux(Qq)
        Uu=mul(mul(pw(Xv,es[0]),pw(add(Xv,one),es[1])),pw(Dp,es[2]))
        N=sub(add(mul(Pb,F2),mul(Qb,F3)),smul(c,Uu))
        Mp=exactdiv(N,'Y',y1)
        aL=smul(al1,L1)
        steps.append(('s',[smul(-1,Mp),mul(aL,Pb),mul(aL,Qb)],al1*c,[es[0],es[1],0,0,es[2]],L1,1))
    fin=vertical_final(3,F2,F3,Dp,x1,4)
    if fin is None: return S0,U0,None,'vert-nonempty'
    return S0,U0,steps+[fin],None
if __name__=='__main__':
    t0=time.time(); stat=collections.Counter(); curves=[]; sizes=collections.Counter(); maxterms=0
    pts={}
    for (a,b,d) in regs:
        for (u,v) in dirs:
            for rho in range(p):
                S0,U0,steps,out=build(a,b,d,u,v,rho)
                if steps is None:
                    stat[out]+=1
                    if out=='curve': curves.append((a,b,d,u,v,rho))
                    continue
                r=run(steps,S0,U0)
                if r[0]!='ok': stat['CHECKFAIL']+=1; print('fail',(a,b,d,u,v,rho),r[1]); continue
                S=r[1]
                if out is None:
                    assert one in S; stat['empty']+=1
                else:
                    assert sub(Xv,const(out[0])) in S and sub(Yv,const(out[1])) in S; stat['point']+=1; pts[(a,b,d,u,v,rho)]=out
                for st in steps:
                    for g in st[1]: maxterms=max(maxterms,len(g))
    print(dict(stat),'%.1fs'%(time.time()-t0),'max cofactor terms',maxterms)
    print(len(curves),'curves; first:',curves[:5])
    pickle.dump({'curves':curves,'pts':pts},open('census4.pkl','wb'))
