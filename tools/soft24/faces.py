import pickle, itertools
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as Fr
from jgen import verts, gens
from certs2 import exact_cert
import sympy as sp
NAMES='ABCDE'
def face_sets(j):
    V=verts(j); out=[]
    for k in range(1,6):
        for S in itertools.combinations(range(5),k):
            # exists w>0 (k,m,s,kappa >= 1 after scaling) with w.v = c for v in S and >= c+1 else
            A_eq=[];b_eq=[];A_ub=[];b_ub=[]
            for i,v in enumerate(V):
                row=list(v)+[-1]
                if i in S: A_eq.append(row); b_eq.append(0)
                else: A_ub.append([-x for x in row]); b_ub.append(-1)
            r=linprog(np.zeros(5),A_ub=A_ub or None,b_ub=b_ub or None,A_eq=A_eq,b_eq=b_eq,bounds=[(1,None)]*4+[(None,None)],method='highs')
            if r.status==0: out.append(''.join(NAMES[i] for i in S))
    return out
for j in (2,3,4): print(j,face_sets(j))
