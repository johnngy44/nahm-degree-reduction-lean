import itertools, numpy as np
from scipy.optimize import linprog
def W(j): return [(2*j,0,0,j+1),(j-1,j+1,j+1,0),(0,2*j,2,0),(0,2*j+2,0,0),(0,2*j,0,1)]
FACES={'A':[0],'B':[1],'C':[2],'D':[3],'E':[4],'AB':[0,1],'AE':[0,4],'BC':[1,2],'CD':[2,3],'CE':[2,4],'DE':[3,4],'CDE':[2,3,4],'ABCE':[0,1,2,4]}
def feas(eqs,strict,weak=[]):
    A_ub=[[-x for x in v] for v in strict]+[[-x for x in v] for v in weak]
    b_ub=[-1]*len(strict)+[0]*len(weak)
    r=linprog(np.zeros(4),A_ub=A_ub or None,b_ub=b_ub or None,A_eq=[list(v) for v in eqs] or None,b_eq=[0]*len(eqs) or None,bounds=[(1,None)]*4,method='highs')
    return r.status==0
sub=lambda a,b: tuple(x-y for x,y in zip(a,b))
w2=W(2); bad=0
for k in range(1,6):
  for S in itertools.combinations(range(5),k):
    b=S[0]; eqs=[sub(w2[i],w2[b]) for i in S[1:]]; st=[sub(w2[i],w2[b]) for i in range(5) if i not in S]
    f=feas(eqs,st); face=list(S) in FACES.values()
    if f!=face: print('mismatch',S); bad+=1
    if not f: continue
    for j in (3,4):
      wj=W(j)
      for i in range(5):
        if i==b: continue
        d=sub(wj[i],wj[b])
        if i in S:
          if feas(eqs,st,[d]) and any(feas(eqs,st+[d],[]) for _ in [0]): print('eq?',S,j,i); bad+=1
          if feas(eqs,st+[tuple(-x for x in d)]): print('eq-',S,j,i); bad+=1
        else:
          if feas(eqs,st,[tuple(-x for x in d)]): print('strict fails',S,j,i); bad+=1
    if 0 in S or 1 in S:
      if feas(eqs,st,[(1,-1,0,0)]): print('F',S); bad+=1
    if 1 in S or 2 in S:
      if feas(eqs,st+[(0,-1,1,0)]): print('Z',S); bad+=1
print('bad',bad)
