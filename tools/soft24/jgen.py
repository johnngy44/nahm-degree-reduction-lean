import numpy as np, itertools
from scipy.optimize import linprog
def verts(j): return [(2*j,0,0,j+1),(j-1,j+1,j+1,0),(0,2*j,2,0),(0,2*j+2,0,0),(0,2*j,0,1)]
def inJ(e,V):
    # max sum(e-p) s.t. p = sum lam v, p <= e, lam >= 0, sum lam = 1
    Vm=np.array(V,float).T  # 4x5
    c=Vm.sum(axis=0)        # minimize sum p  -> maximize sum(e-p)
    r=linprog(c,A_ub=Vm,b_ub=np.array(e,float),A_eq=np.ones((1,5)),b_eq=[1],bounds=[(0,None)]*5,method='highs')
    if r.status!=0: return False
    return sum(e)-r.fun>1e-9
def inConv(e,V):
    Vm=np.array(V,float).T
    r=linprog(np.zeros(5),A_eq=np.vstack([Vm,np.ones((1,5))]),b_eq=list(e)+[1],bounds=[(0,None)]*5,method='highs')
    return r.status==0
def gens(j):
    V=verts(j); M=[max(v[i] for v in V)+1 for i in range(4)]
    pts=[e for e in itertools.product(*[range(m+1) for m in M]) if inJ(e,V)]
    S=set(pts)
    mins=[e for e in pts if not any(tuple(e[k]-(k==i) for k in range(4)) in S for i in range(4) if e[i]>0)]
    B=[e for e in itertools.product(*[range(m+1) for m in M]) if inConv(e,V) and not inJ(e,V)]
    return mins,B
if __name__=='__main__':
    for j in (2,3,4):
        g,B=gens(j); print(j,len(g),sorted(g)); print('  boundary',len(B),sorted(B))
