import sys
sys.path.insert(0,"/home/claude/part23")
import json
from entry import dirs
p=7
res=json.load(open('entry.json'))
def poly(terms,T1=True):
    # terms: [eX, eS, eT, c]; with T=1 -> poly in X,s ; T=0,S=1 -> poly in X
    out=[]
    for eX,eS,eT,c in terms:
        if T1: out.append('%d*X^%d*s^%d'%(c,eX,eS))
        else:
            if eT==0: out.append('%d*X^%d'%(c,eX))
    return '+'.join(out) if out else '0'
L=['LIB "primdec.lib"; LIB "elim.lib"; option(noredefine);','ring r=7,(X,s),dp;','ideal I; ideal J; ideal J0; ideal J1; ideal JN; poly ell; poly N; poly g; list pr; int i;']
for (al,be,ga) in dirs():
    for u in range(p):
        key='%d%d%d_%d'%(al,be,ga,u)
        P2,P3,P4=[res[key+'_%d'%j] for j in (2,3,4)]
        L.append('"PAIR %d %d %d %d";'%(al,be,ga,u))
        # T = 0 row
        L.append('g=gcd(gcd(%s,%s),%s);'%(poly(P2,False),poly(P3,False),poly(P4,False)))
        L.append('"T0GCD "+string(g);')
        L.append('I=%s,%s,%s;'%(poly(P2),poly(P3),poly(P4)))
        L.append('ell=%d-%d*X+%d*X^2;'%(al,(2*be)%p,ga))   # L(X)
        L.append('N=%d*X^8-%d*(X^7+X)+%d;'%(ga,be,al))
        L.append('J=sat(I,X*(X+1)); J=sat(J,s*X+ell); J=std(J);')
        L.append('"DIM "+string(dim(J))+" VDIM "+string(vdim(J));')
        L.append('J0=std(sat(sat(J+ideal(s),X*(X+1)),ell)); "S0 DIM "+string(dim(J0))+" VDIM "+string(vdim(J0))+" GEN "+string(J0);')
        L.append('J1=std(sat(J,s)); "S1 DIM "+string(dim(J1))+" VDIM "+string(vdim(J1));')
        L.append('if(dim(J1)==0){ pr=minAssGTZ(J1); for(i=1;i<=size(pr);i++){ "  PT vdim "+string(vdim(std(pr[i])))+" : "+string(std(pr[i])); } JN=std(J1+ideal(N)); "  S1+N DIM "+string(dim(JN))+" VDIM "+string(vdim(JN)); }')
        L.append('if(dim(J1)==1){ pr=minAssGTZ(J1); for(i=1;i<=size(pr);i++){ "  COMP dim "+string(dim(std(pr[i])))+" : "+string(std(pr[i])); } }')
L.append('quit;')
open('entry.sing','w').write('\n'.join(L)+'\n')
print(len(L))
