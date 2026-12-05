# Generic rho_3, rho_4 after the linear elimination, and their factorization over F_7.
import sys, pickle
from flint import fmpz_mod_mpoly_ctx, Ordering
p=7
ctx=fmpz_mod_mpoly_ctx.get(['X','al','be','ga','u'],p,Ordering.lex)
X,al,be,ga,u=ctx.gens()
red=pickle.load(open('/home/claude/part23/Rred.pkl','rb'))
A=X**2+(2*u+2)*X+u
b=(4*be+3*u*ga)*X+3*al+4*u*be
B=(X+1)*b
L=al-2*be*X+ga*X**2
De=A*L-B*X
def rho(j):
    r=ctx.from_dict({})
    for (eX,a1,a2,a3,a4,eU),c in red[j][1].items():
        # A1 = al*T, A2 = be*T, A3 = ga*T, A4 = S ; (S,T) = (-B, A)
        r+= c*X**eX*u**eU*al**a1*be**a2*ga**a3*(A**(a1+a2+a3))*((-B)**a4)
    return r
out={}
for j in (2,3,4):
    r=rho(j)
    print('j',j,'rho zero?',r==0,'terms',len(r),'degX',r.degrees()[0] if r!=0 else None)
    if r!=0:
        q=r; m=0
        while True:
            qq,rr=divmod(q,De)
            if rr!=0: break
            q=qq; m+=1
        e1=0
        while True:
            qq,rr=divmod(q,X+1)
            if rr!=0: break
            q=qq; e1+=1
        e0=0
        while True:
            qq,rr=divmod(q,X)
            if rr!=0: break
            q=qq; e0+=1
        print('   Delta^%d * (X+1)^%d * X^%d * cofactor with %d terms, degX %d, total deg %d'%(m,e1,e0,len(q),q.degrees()[0],q.total_degree()))
        out[j]=q
        try:
            f=q.factor()
            print('   factor: const',f[0],[(len(g),g.degrees()[0],e) for g,e in f[1]])
            for g,e in f[1]:
                if len(g)<=14: print('     ',g,'^',e)
        except Exception as ex: print('   factor failed',repr(ex)[:80])
print('Delta =',De)
