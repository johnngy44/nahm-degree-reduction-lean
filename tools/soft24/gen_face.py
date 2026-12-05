import pickle
from fractions import Fraction as Fr
from jgen import verts
class R_(pickle.Unpickler):
    def find_class(self,m,n):
        if m=='fractions' and n=='Fraction':
            import fractions; return fractions.Fraction
        raise pickle.UnpicklingError((m,n))
B=R_(open('B24.pkl','rb')).load()
FC=R_(open('facecert.pkl','rb')).load()
NAMES='ABCDE'
FACES=['A','B','C','D','E','AB','AE','BC','CD','CE','DE','CDE','ABCE']
R7=(-1,1,1,-1,1,0,0); S7=(-2,2,0,-1,3,1,1); T7=(0,1,-1,0,1,0,1); Q7=(0,0,-2,1,1,1,1)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scal(k,v): return tuple(k*x for x in v)
Z7=(0,)*7
RAT={'A':('A',Z7,Z7),'B':('B',Z7,Z7),'C':('C',Z7,Z7),'D':('D',Z7,Z7),'E':('E',Z7,Z7),
     'AB':('A',R7,Z7),'AE':('A',S7,Z7),'BC':('B',sub(S7,R7),Z7),'CD':('C',T7,Z7),'CE':('C',Q7,Z7),
     'DE':('D',sub(Q7,scal(2,T7)),Z7),'CDE':('C',T7,Q7),'ABCE':('A',R7,S7)}
def vtx(j): return [(2*j,0,0,j+1),(j-1,j+1,j+1,0),(0,2*j,2,0),(0,2*j+2,0,0),(0,2*j,0,1)]
def E7of(j,r): c,E,sup,cert=B[j][r]; return E
out={}
for fi,S in enumerate(FACES):
    base,r1,r2=RAT[S]; bi=NAMES.index(base)
    ent={}
    for j in (2,3,4):
        E0=E7of(j,vtx(j)[bi])
        recs=[]
        for r,(c,E,sup,cert) in sorted(B[j].items()):
            if set(sup)<=set(S):
                dd=sub(E,E0)
                found=None
                for c1 in range(0,12):
                    for c2 in range(0,12):
                        if tuple(c1*x+c2*y for x,y in zip(r1,r2))==dd: found=(c1,c2); break
                    if found: break
                assert found is not None,(S,j,r,dd)
                recs.append((r,c,found))
        # witnesses: vertices k in S with vtx = E0[:4] + m r_i[:4]
        wit=[]
        for rr in (r1,r2):
            if rr==Z7: wit.append((bi,0)); continue
            w=None
            for k in [NAMES.index(x) for x in S]:
                for m in range(1,10):
                    if tuple(E0[q]+m*rr[q] for q in range(4))==vtx(j)[k]: w=(k,m); break
                if w: break
            assert w,(S,j,rr)
            wit.append(w)
        ent[j]=(E0,recs,wit)
    out[S]=(bi,r1,r2,ent)
# certificates
cert={}
for S in FACES:
    base,basis,Ns,res=FC[S]
    alpha,As=res
    nv=len(basis)
    # verify our N (from facecert) equals recomputed N from recs
    for jj,j in enumerate((2,3,4)):
        N={}
        for r,c,(c1,c2) in out[S][3][j][1]:
            key=(c1,c2)[:nv] if nv else ()
            N[key]=N.get(key,0)+c
        N={k:v for k,v in N.items() if v!=0}
        Nf={k:v for k,v in Ns[jj].items() if v!=0}
        assert N==Nf,(S,j,N,Nf)
    # E = (sum A_j N_j - y^alpha)/7 as dict over 2 vars
    def pad(k): return tuple(list(k)+[0]*(2-len(k)))
    tot={}
    for jj,A in enumerate(As):
        for ea,ca in A.items():
            for en,cn in Ns[jj].items():
                k=pad(tuple(x+y for x,y in zip(pad(ea),pad(en))))
                tot[k]=tot.get(k,0)+Fr(ca)*cn
    k=pad(alpha); tot[k]=tot.get(k,0)-1
    E={k:v/7 for k,v in tot.items() if v!=0}
    for v in E.values(): assert v.denominator%7!=0,(S,v)
    cert[S]=(pad(alpha),[(j,{pad(k):v for k,v in A.items()}) for j,A in zip((2,3,4),As) if A],E)
pickle.dump((out,cert),open('face_data.pkl','wb'))
for S in FACES: print(S, out[S][0], 'used j', [j for j,_ in cert[S][1]], 'alpha', cert[S][0], 'E terms', len(cert[S][2]), 'wit', {j:out[S][3][j][2] for j in (2,3,4)})
