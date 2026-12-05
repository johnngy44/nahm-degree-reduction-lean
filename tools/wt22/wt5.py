# Run from this directory: python3 -I wt5.py 4.   Further structural checks on the normal forms: (V1) every monomial of N(E_j) contains D;
# (V2) k = 1: the weight-9 shift-free part of E_4, sum_l 6^{9-2l} H^{4-l} A_l, reduced, is 0 mod 7 after dropping Q-terms;
# (V3) shallow structure of G_2, G_3.
import sys,time,pickle
HERE1=__import__('os').path.dirname(__import__('os').path.abspath(__file__))
exec(open(__import__('os').path.join(HERE1,'wt4.py')).read().split("\nif __name__=='__main__':")[0])
L2=h2*(b2*U2-h2*V2); T2=Q2/6
H2=lift(b*X*(1+X)*dq*h)/24; W2=H2*D2
def nf(p):
    n0,n1=normal(p); return n0+n1*Y02          # as one polynomial with Y0-degree <= 1
J=int(sys.argv[1]); N={}; E={}
for j in range(1,J+1):
    N[j]=nf(lift(psi(j,False))); E[j]=N[j]-nf(C(j,L2,T2,W2))
    print('j',j,'V1 every E monomial contains D:',all(m[6]>0 for m in E[j].to_dict()),
          ' min weight',min(wt(m) for m in E[j].to_dict()),flush=True)
pickle.dump({j:{tuple(int(e) for e in m):(int(c.p),int(c.q)) for m,c in N[j].to_dict().items()} for j in N},open('nf.pkl','wb'))
if J>=4:
    # weight-9 shift-free part of E_4: monomials Q^{9-2l} D^l (no U, V)
    A={}
    for m,c in E[4].to_dict().items():
        if m[7]==0 and m[8]==0 and wt(m)==9:
            l=int(m[6]); mm=list(m); mm[5]=0; mm[6]=0
            A.setdefault(l,{})[tuple(mm)]=c
    print('weight-9 shift-free groups l:',{l:len(dct) for l,dct in A.items()})
    tot=0*one2
    for l,dct in A.items():
        tot+=fmpq(6)**(9-2*l)*H2**(4-l)*ctx2.from_dict(dct)
    r=nf(tot)
    r0={m:c for m,c in r.to_dict().items() if m[5]==0}
    print('V2: reduced sum terms',len(r),'Q-free terms',len(r0),'min v7 of Q-free coefficients',min([v7(c) for c in r0.values()]+[99]),
          'min v7 overall',min([v7(c) for c in r.to_dict().values()]+[99]))
