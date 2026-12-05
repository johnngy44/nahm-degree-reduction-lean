# Entry calculation (paper Section 24.3) in the KA-form framework, all 57 x 7 pairs with tau = 1/C.
# P_j(X,S,T) = KA_j(A1 = al*T, A2 = be*T, A3 = ga*T, A4 = S; tauB = u, tau = 0) mod 7.
import sys, json
sys.path.insert(0,'/home/claude/part22')
from common import load
p=7
KA={j:load('/home/claude/part21/KA%d.pkl'%j) for j in [1,2,3,4]}
def dirs():
    out=[]
    for a in range(p):
        for b in range(p):
            for g in range(p):
                v=(a,b,g)
                nz=[x for x in v if x]
                if not nz: continue
                if nz[0]==1: out.append(v)
    return out
def P(j,al,be,ga,u):
    out={}
    for m,(n,dn) in KA[j].items():
        eX,eXi,A1,A2,A3,A4,eB,eta_,Dv,et=m
        if eta_: continue
        c=(int(n)*pow(int(dn),-1,p))%p
        c=c*pow(al,A1,p)*pow(be,A2,p)*pow(ga,A3,p)*pow(u,eB,p)%p
        if not c: continue
        k=(eX-eXi,A4,A1+A2+A3)
        out[k]=(out.get(k,0)+c)%p
    return {k:v for k,v in out.items() if v}
if __name__=='__main__':
    D=dirs(); assert len(D)==57
    res={}
    for (al,be,ga) in D:
        for u in range(p):
            for j in [1,2,3,4]:
                q=P(j,al,be,ga,u)
                res['%d%d%d_%d_%d'%(al,be,ga,u,j)]=[[k[0],k[1],k[2],v] for k,v in sorted(q.items())]
    json.dump(res,open('entry.json','w'))
    # sizes
    import collections
    xs=[k[0] for v in res.values() for k in v]
    print('pairs',len(D)*p,'min/max X exp',min(xs),max(xs),'total terms',sum(len(v) for v in res.values()))
