# Per-polynomial minimal clearing of W (Lean: clearW p = cancelXW (T^(maxExp W p) * p)), Lean builder order, fixed cofactors.
# mode 'min': shift_j = max(0, -min exponent of G_j); mode '16': shift 16 for all (first Lean version).
# Run from this directory: python3 -I normal3c.py min   (or: 16)   [after normal1.py; reads normal1.pkl]
# Result of 20 November 2026 (mode 'min', the version checked in Lean): 12,788 + 12.
import sys,os
HERE=os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE,'normal3b.py')).read().split("\nif __name__=='__main__':")[0])
mode=sys.argv[1]
tot=collections.Counter(); degP=collections.Counter(); nsteps=collections.Counter(); cost=0
def polycost(a,b): # QPoly.mul cost model: |a| * (|b| + |acc|~|a|+|b|)
    return len(a)*(2*len(b)+len(a))
for c in curves:
    (name,f),=fam(c); a=c[0]
    S={j:[spec(N1[name][j][1],a,f),spec(N1[name][j][2],a,f)] for j in range(1,6)}
    Dl=spec(N1[name]['D'],a,f)[0]
    def shift(dcts):
        es=[e for q in dcts for e in q]
        return 16 if mode=='16' else max(0,-min(es))
    g0={}; gi={}
    for j in S:
        parts=[S[j][0][0]]+[S[j][1][i] for i in range(1,5)]
        shj=shift(parts); dg=max(e for q in parts for e in q)+shj
        g0[j]=tolist(S[j][0][0],shj,dg); gi[j]=[tolist(S[j][1][i],shj,dg) for i in range(1,5)]
    shD=shift([Dl]); Dt=tolist(Dl,shD,max(Dl)+shD)
    U0l=[[0,1],([6,1] if name=='dual' else [1,1]),Dt]
    U0=[ux(u) for u in U0l]
    stA,okA=phaseA(g0[1],U0l); assert okA,c
    r=run(stA,[ux(g0[1])],U0); assert r[0]=='ok' and one in r[1],(c,r[:2])
    for nu in dirs:
        hs={j:[] for j in S}
        for j in S:
            for i in range(4): hs[j]=padd(hs[j],psm(nu[i],gi[j][i]))
        steps,res=build_lean(g0,hs,U0l,'fix')
        S0=[add(mul(ux(g0[j]),Yv),ux(hs[j])) for j in range(1,6)]
        r=run(steps,S0,U0)
        if r[0]!='ok': k=3
        elif res is None: k=0 if one in r[1] else 4
        elif isinstance(res,int): k=1 if sub(Xv,const(res)) in r[1] else 4
        else: k=2
        tot[k]+=1; nsteps[len(steps)]+=1
        degP[max(len(st[4]) for st in steps[:4])//10*10]+=1
print(mode,'TOTAL',dict(tot),'steps',dict(sorted(nsteps.items())),'max len P_j (by tens)',dict(sorted(degP.items())))
