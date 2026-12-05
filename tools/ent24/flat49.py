# The three flat pairs with A irreducible (u = 1, 5, 3): S = g1*A + g2*R_3 + g3*(S X + T L - X) in F_7[X,S,T],
# by Singular (lift).  Output: g49.txt (read by mirror_run.py).
import sys, subprocess, os
sys.path.insert(0,'/home/claude/part24')
from tree3 import *
def sing(P):
    if not P: return '0'
    return '+'.join('%d*X^%d*S^%d*T^%d'%(c,m[6],m[3],m[4]) for m,c in P.items())
if os.path.exists('g49.txt'): os.remove('g49.txt')
L=['ring r=7,(X,S,T),dp;','ideal I; matrix M; int i;']
for (al,be,ga,u) in [(1,1,1,1),(1,3,2,5),(1,5,4,3)]:
    f=lambda q: sp(al,be,ga,u,q)
    N0=[f(aP),f(Rr[2]),f(Rr[3]),f(Rr[4]),f(hG)]
    L.append('I=%s,%s,%s;'%(sing(N0[0]),sing(N0[2]),sing(N0[4])))
    L.append('M=lift(I,ideal(S)); for(i=1;i<=3;i++){ write(":a g49.txt",string(M[i,1])); }')
L.append('quit;')
open('flat49b.sing','w').write('\n'.join(L)+'\n')
print(subprocess.run('timeout 300 Singular -q < flat49b.sing',shell=True,capture_output=True,text=True).stdout[:500])
print(open('g49.txt').read())
