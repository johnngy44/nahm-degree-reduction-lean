import pickle
from fractions import Fraction as Fr
from facepolys import facepoly
from nullst import find_cert
R7=(-1,1,1,-1,1,0,0); S7=(-2,2,0,-1,3,1,1); T7=(0,1,-1,0,1,0,1); Q7=(0,0,-2,1,1,1,1)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def add(*vs): return tuple(sum(x) for x in zip(*vs))
def scal(k,v): return tuple(k*x for x in v)
# face: (base letter, basis directions)
FACE={'A':('A',[]),'B':('B',[]),'C':('C',[]),'D':('D',[]),'E':('E',[]),
      'AB':('A',[R7]),'AE':('A',[S7]),'BC':('B',[sub(S7,R7)]),'CD':('C',[T7]),'CE':('C',[Q7]),
      'DE':('D',[sub(Q7,scal(2,T7))]),'CDE':('C',[T7,Q7]),'ABCE':('A',[R7,S7])}
def coords(dd,basis):
    # solve dd = sum c_i basis_i over integers (small search)
    import itertools
    rng=range(-12,13)
    for cs in itertools.product(rng,repeat=len(basis)):
        if add(*( [scal(c,b) for c,b in zip(cs,basis)] or [(0,)*7] ))==dd: return cs
    return None
OUT={}
for S,(base,basis) in FACE.items():
    Ns=[]
    for j in (2,3,4):
        recs,E0,diffs=facepoly(base+S.replace(base,''),j)
        N={}
        for (c,E),dd in zip(recs,diffs):
            cs=coords(dd,basis); assert cs is not None,(S,j,dd)
            assert all(x>=0 for x in cs),(S,j,cs)
            N[cs]=N.get(cs,0)+c
        Ns.append(N)
    res=find_cert(Ns,len(basis))
    OUT[S]=(base,basis,Ns,res)
    print(S,base,'cert',None if res is None else (res[0],[{k:v for k,v in A.items()} for A in res[1]]))
pickle.dump(OUT,open('facecert.pkl','wb'))
