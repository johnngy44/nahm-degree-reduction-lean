# Mirror of the Lean builder order (Norm22Defs.buildN): the four elimination steps first (places 5..8),
# then the gcd chain (places 9, ...). mode 'bug' reproduces the cofactor placement of the first Lean
# version (replicate ci ++ [s] ++ replicate (pi-ci-1) ++ [t]); mode 'fix' puts s at ci and t at pi.
# Run from this directory: python3 -I normal3b.py fix   (or: bug)   [after normal1.py; reads normal1.pkl]
# Result of 20 November 2026: mode 'fix' gives 12,788 derivations ending with 1 and 12 ending with T - t0;
# mode 'bug' reproduces the rejections of the first Lean run (Norm22Probe).
import sys,os
HERE=os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE,'normal3.py')).read().split("if __name__")[0])
def build_lean(g0,hs,U0l,mode):
    steps=[]; bad=pmul(pmul(U0l[0],U0l[1]),U0l[2])
    P={}
    for j in range(2,6):
        P[j]=padd(pmul(g0[1],hs[j]),psm(-1,pmul(g0[j],hs[1])))
        steps.append(('s',[ux(psm(-1,g0[j]))]+[{}]*(j-2)+[ux(g0[1])],1,[],ux(P[j]),1))
    nS=9; cur=None; ci=None
    for j in range(2,6):
        pi=3+j
        if not P[j]: continue
        if cur is None: cur,ci=P[j],pi; continue
        g,s,t=xgcd(cur,P[j])
        if mode=='bug':
            gs=[{}]*ci+[ux(s)]+[{}]*max(pi-ci-1,0)+[ux(t)]
        else:
            gs=[{}]*(max(ci,pi)+1); gs[ci]=ux(s); gs[pi]=ux(t)
        steps.append(('s',gs,1,[],ux(g),1)); cur,ci=g,nS; nS+=1
    if cur is None: return steps,'zero'
    g,gi,nS,nU=strip_steps(cur,ci,nS,3,bad,steps)
    if len(g)==1:
        steps.append(('s',at(gi,one),g[0],[],one,1)); return steps,None
    m=len(g)-1; c=g[-1]
    roots=[x for x in range(p) if pev(g,x)==0]
    if roots:
        x0=roots[0]; lin=[(-x0)%p,1]; t=[1]
        for _ in range(m): t=pmul(t,lin)
        if psm(c,t)==g:
            steps.append(('s',at(gi,one),c,[],ux(lin),m)); return steps,x0
    return steps,'fail'
if __name__=='__main__':
    mode=sys.argv[1]; only=sys.argv[2:] 
    tot=collections.Counter(); per={}
    for c in curves:
        (name,f),=fam(c); a=c[0]
        S={j:[spec(N1[name][j][1],a,f),spec(N1[name][j][2],a,f)] for j in range(1,6)}
        Dl=spec(N1[name]['D'],a,f)[0]
        es=[e for j in S for q in S[j] for i in q for e in q[i]]+list(Dl)
        sh=-min(es); dg=max(es)+sh
        g0={j:tolist(S[j][0][0],sh,dg) for j in S}
        gi={j:[tolist(S[j][1][i],sh,dg) for i in range(1,5)] for j in S}
        Dt=tolist(Dl,sh,dg)
        U0l=[[0,1],([6,1] if name=='dual' else [1,1]),Dt]
        U0=[ux(u) for u in U0l]
        st=collections.Counter(); st1=collections.Counter()
        for nu in dirs:
            hs={j:[] for j in S}
            for j in S:
                for i in range(4): hs[j]=padd(hs[j],psm(nu[i],gi[j][i]))
            steps,res=build_lean(g0,hs,U0l,mode)
            S0=[add(mul(ux(g0[j]),Yv),ux(hs[j])) for j in range(1,6)]
            r=run(steps,S0,U0)
            if r[0]!='ok': k=3
            elif res is None: k=0 if one in r[1] else 4
            elif isinstance(res,int): k=1 if sub(Xv,const(res)) in r[1] else 4
            else: k=2
            st[k]+=1; tot[k]+=1
            if nu[0]==1: st1[k]+=1
        key=(name,a,f)
        if key in [('sum',0,2),('prod',5,2),('dual',0,4)]: print(key,'all 400:',dict(st),' (1,x,y,z):',dict(st1))
    print(mode,'TOTAL',dict(tot))
