# The shallow row (T small): c_j(X,U) = R'_j at A1 = A2 = A3 = 0, S = 1 (j = 2, 3, 4).
# In F_7[X,U] the ideal (c_2, c_3, c_4) contains X^3 (X+1)^2; the cofactors are computed with
# Singular (lift) and checked with the mirror of Deriv7.run.  Output: shG.pkl (for emit.py).
import sys, re, pickle, subprocess, os
sys.path.insert(0,'/home/claude/part24')
from mirror import *
from proto import red
def ctopXU(j):
    return '+'.join('%d*X^%d*U^%d'%(int(c),eX,eU) for (eX,a1,a2,a3,a4,eU),c in red[j][1].items() if a1+a2+a3==0)
if os.path.exists('g.txt'): os.remove('g.txt')
open('shallow.sing','w').write('ring r=7,(X,U),dp;\nideal I=%s,%s,%s;\nmatrix M=lift(I,ideal(X^3*(X+1)^2));\nint i; for(i=1;i<=3;i++){ write(":a g.txt", string(M[i,1])); }\nquit;\n'%(ctopXU(2),ctopXU(3),ctopXU(4)))
subprocess.run('timeout 120 Singular -q < shallow.sing',shell=True,check=True)
def litXU(s):
    out={}
    s=s.replace('-','+-').replace(' ','')
    for term in s.split('+'):
        if not term: continue
        m=re.fullmatch(r'(-?\d*)((?:[XU]\d*)*)',term); assert m,term
        c=m.group(1); c=-1 if c=='-' else (1 if c=='' else int(c))
        mon=[0]*NV
        for v,e in re.findall(r'([XU])(\d*)',m.group(2)):
            mon[{'X':6,'U':7}[v]]+=int(e) if e else 1
        out[tuple(mon)]=(out.get(tuple(mon),0)+c)%p
    return {k:v for k,v in out.items() if v}
G=[litXU(l) for l in open('g.txt').read().strip().split('\n')]
shC=lambda j: subst(0,{},subst(1,{},subst(2,{},subst(3,cA(1),Rr[j]))))
ok=chkA([sStep(G,1,[3,2],one,1)],[shC(2),shC(3),shC(4)],[xA(6),add(xA(6),cA(1))],[one])
print('cofactor sizes',[len(g) for g in G],'check',ok,'R_j free of x4',all(all(m[4]==0 for m in Rr[j]) for j in (2,3,4)))
assert ok
pickle.dump(G,open('shG.pkl','wb'))
