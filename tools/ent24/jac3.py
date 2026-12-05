# Uniqueness at the 108 points via exact divided differences of the reduced forms R'_j (mirror of the planned Lean defs).
import sys, pickle, collections
sys.path.insert(0,'/home/claude/part24')
from mirror import *
E=lambda i,k=1: tuple(k if j==i else 0 for j in range(NV))
def dq(i,c,N):
    # N - N[x_i := x_c] = (x_i - x_c) * dq   (exact, here mod 7 coefficients are small integers anyway)
    r={}
    for m,co in N.items():
        e=m[i]
        for j in range(e):
            mm=list(m); mm[i]=j; mm[c]=m[c]+(e-1-j); mm=tuple(mm)
            r[mm]=(r.get(mm,0)+co)
    return {k:v for k,v in r.items() if v}
# exact integer versions of Rr (coefficients as in the Lean literals 0..6)
def ex_sub(a,b):
    r=dict(a)
    for m,c in b.items(): r[m]=r.get(m,0)-c
    return {k:v for k,v in r.items() if v}
def ex_mul(a,b):
    r={}
    for m1,c1 in a.items():
        for m2,c2 in b.items():
            m=tuple(x+y for x,y in zip(m1,m2)); r[m]=r.get(m,0)+c1*c2
    return {k:v for k,v in r.items() if v}
def ex_add(a,b): return ex_sub(a,{m:-c for m,c in b.items()})
def ex_subst_var(i,c,N):
    r={}
    for m,co in N.items():
        mm=list(m); mm[c]+=mm[i]; mm[i]=0; mm=tuple(mm); r[mm]=r.get(mm,0)+co
    return {k:v for k,v in r.items() if v}
Q3={};Q6={}
for j in (2,3,4):
    R=dict(Rr[j]); assert all(m[4]==0 and m[5]==0 and m[9]==0 and m[8]==0 for m in R)
    RS=ex_subst_var(3,4,R); RSS=ex_subst_var(6,5,RS)
    Q3[j]=dq(3,4,R); Q6[j]=dq(6,5,RS)
    lhs=ex_sub(R,RSS)
    rhs=ex_add(ex_mul(ex_sub({E(3):1},{E(4):1}),Q3[j]),ex_mul(ex_sub({E(6):1},{E(5):1}),Q6[j]))
    print('j',j,'R terms',len(R),'Q3',len(Q3[j]),'Q6',len(Q6[j]),'identity exact:',ex_sub(lhs,rhs)=={},
          'RSS free of x3,x6:',all(m[3]==0 and m[6]==0 for m in RSS))
outs=pickle.load(open('/home/claude/part24/outs.pkl','rb'))
def at(P,al,be,ga,s0,x0,u):
    v=0
    for m,c in P.items():
        v+=c*pow(al,m[0],p)*pow(be,m[1],p)*pow(ga,m[2],p)*pow(s0,m[3]+m[4],p)*pow(x0,m[5]+m[6],p)*pow(u,m[7],p)
    return v%p
cnt=collections.Counter(); jac={}
for (al,be,ga,u),o in sorted(outs.items()):
    if o[0]!=2: continue
    x0,T0,S0=o[1:]; s0=(S0*pow(T0,-1,p))%p
    c={j:(at(Q3[j],al,be,ga,s0,x0,u),at(Q6[j],al,be,ga,s0,x0,u)) for j in (2,3,4)}
    d24=(c[2][0]*c[4][1]-c[4][0]*c[2][1])%p; d34=(c[3][0]*c[4][1]-c[4][0]*c[3][1])%p; d23=(c[2][0]*c[3][1]-c[3][0]*c[2][1])%p
    pick=2 if d24 else (3 if d34 else 0)
    cnt[(d23!=0,d24!=0,d34!=0)]+=1; jac[(al,be,ga,u)]=(pick,s0)
    assert all(at(Rr[j],al,be,ga,s0,x0,u)==0 for j in (2,3,4))
print(dict(cnt),'picks',collections.Counter(v[0] for v in jac.values()))
pickle.dump(jac,open('jac.pkl','wb'))
