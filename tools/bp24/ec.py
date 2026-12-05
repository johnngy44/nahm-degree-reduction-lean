# E-C: Kbar_j(X,Q) = KA_j(A1=abar, A2=bbar, A3=1, A4=Q; Bp=Bbar, ta=0) mod 7, Laurent in X.
import sys, json
sys.path.insert(0,'/home/claude/part22')
from common import load
p=7
def kbar(j,ab,bb,Bp):
    KA=load('/home/claude/part21/KA%d.pkl'%j)
    out={}
    for m,(n,dn) in KA.items():
        X,Xi,A1,A2,A3,A4,eB,eta_,Dv,et=m
        if eta_: continue
        c=(int(n)*pow(int(dn),-1,p))%p
        c=c*pow(ab,A1,p)*pow(bb,A2,p)*pow(Bp,eB,p)%p
        if c: out[(X-Xi,A4)]=(out.get((X-Xi,A4),0)+c)%p
    return {k:v for k,v in out.items() if v}
res={}
for z,(ab,bb,Bp) in [(0,(0,0,0)),(1,(1,6,6))]:
    for j in [1,2,3,4]:
        k=kbar(j,ab,bb,Bp)
        lo=min(e for e,_ in k); hi=max(e for e,_ in k); qd=max(q for _,q in k); qlo=min(q for _,q in k)
        print('z',z,'j',j,'terms',len(k),'X exps',lo,hi,'Q degs',qlo,qd)
        res['%d_%d'%(z,j)]={'%d,%d'%kk:v for kk,v in k.items()}
json.dump(res,open('kbarEC.json','w'))
