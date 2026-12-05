from fractions import Fraction as Fr
from itertools import combinations
from jgen import gens, verts
import numpy as np
from scipy.optimize import linprog
def gen_cert(g,V):
    # find integers q, n_v >= 0, sum n_v = q, q g >= sum n_v v, strict somewhere; minimal support then q
    for k in range(1,6):
        for S in combinations(range(5),k):
            for q in range(1,25):
                def rec(i,left,acc):
                    if i==len(S)-1:
                        yield acc+[left]; return
                    for x in range(1,left-(len(S)-1-i)+1):
                        yield from rec(i+1,left-x,acc+[x])
                if q<len(S): continue
                for ns in rec(0,q,[]):
                    comb=[sum(n*V[v][c] for n,v in zip(ns,S)) for c in range(4)]
                    if all(q*g[c]>=comb[c] for c in range(4)) and any(q*g[c]>comb[c] for c in range(4)):
                        return (q,list(zip(S,ns)))
    return None
def exact_cert(e,V):
    for k in range(1,6):
        for S in combinations(range(5),k):
            for q in range(1,25):
                def rec(i,left,acc):
                    if i==len(S)-1:
                        yield acc+[left]; return
                    for x in range(1,left-(len(S)-1-i)+1):
                        yield from rec(i+1,left-x,acc+[x])
                if q<len(S): continue
                for ns in rec(0,q,[]):
                    comb=[sum(n*V[v][c] for n,v in zip(ns,S)) for c in range(4)]
                    if all(q*e[c]==comb[c] for c in range(4)):
                        return (q,list(zip(S,ns)))
    return None
if __name__=='__main__':
    for j in (2,3,4):
        V=verts(j); G,B=gens(j)
        gc=[gen_cert(g,V) for g in G]; bc=[exact_cert(e,V) for e in B]
        print(j,'gen certs',all(c for c in gc),max(c[0] for c in gc),'supports',sorted(set(len(c[1]) for c in gc)))
        print('  bdry certs',all(c for c in bc),max(c[0] for c in bc),'supports',sorted(set(len(c[1]) for c in bc)))
        for e,c in zip(B,bc): print('   ',e,c)
