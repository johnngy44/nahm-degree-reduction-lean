import pickle, itertools
from fractions import Fraction as Fr
from jgen import verts, gens
from certs2 import exact_cert
from load import load
import sympy as sp
from flint import fmpq_mpoly_ctx, fmpq, Ordering
names=['a','bp','d','h','hi','D','Z','V','p']
ctx=fmpq_mpoly_ctx.get(names,Ordering.lex)
a,bp,d,h,hi,D,Z,V,p=ctx.gens()
class R_(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
G=load('G24.pkl')
NAMES='ABCDE'
FACES=['A','B','C','D','E','AB','AE','BC','CD','CE','DE','CDE','ABCE']
def mono_form(gd):
    g=ctx.from_dict({tuple(int(x) for x in m):fmpq(int(c[0]),int(c[1])) for m,c in gd.items()})
    c,fs=g.factor(); ea=eb=ec=0
    for f,e in fs:
        if f==h: ea+=e
        elif f==h+1: eb+=e
        elif f==V: ec+=e
        else: raise Exception(('bad factor',f))
    return Fr(int(c.p),int(c.q)),(ea,eb,ec)
DATA={}
for j in (2,3,4):
    Vt=verts(j); DATA[j]={}
    for r,gd in G[j].items():
        c,(ea,eb,ec)=mono_form(gd)
        cert=exact_cert(r,Vt)
        sup=''.join(NAMES[i] for i,_ in cert[1])
        DATA[j][r]=(c,r+(ea,eb,ec),sup,cert)
pickle.dump(DATA,open('B24.pkl','wb'))
def facepoly(S,j):
    recs=[(c,E) for r,(c,E,sup,cert) in DATA[j].items() if set(sup)<=set(S)]
    Vt=verts(j)
    v0=Vt[NAMES.index(S[0])]
    E0=[E for r,(c,E,sup,cert) in DATA[j].items() if r==v0][0]
    diffs=[tuple(x-y for x,y in zip(E,E0)) for c,E in recs]
    return recs,E0,diffs
if __name__=='__main__':
    for S in FACES:
        for j in (2,3,4):
            recs,E0,diffs=facepoly(S,j)
            print(S,j,'base',E0,[(str(c),dd) for (c,E),dd in zip(recs,diffs)])
