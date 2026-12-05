# On the 32 curve fibres of the leading census, E_0 is modulo 7 a nonzero constant times the curve of its
# family (X + Y + 1, XY - 1, XY + X + Y). Lean: Norm22Data.curveChk_ok.
# Run from tools/cen22 (it uses census.py, deriv.py and Qtop.pkl there): python3 -I ../norm22/curvechk.py
# Result of 20 November 2026: {('sum', True): 13, ('dual', True): 11, ('prod', True): 8}.
import os
exec(open('census.py').read().split("if __name__=='__main__':")[0])
curves=[[0,2,5,1,1,0],[0,2,6,1,4,3],[0,3,0,1,1,0],[0,4,2,1,1,0],[0,4,4,1,2,3],[0,5,0,1,1,3],[2,3,5,1,1,0],[2,4,0,1,1,0],
 [2,4,5,1,5,4],[2,6,4,1,1,0],[3,1,3,1,1,2],[3,2,5,1,5,6],[3,3,6,1,3,6],[3,4,6,1,1,0],[3,5,5,1,3,2],[3,6,3,1,1,0],
 [4,2,4,1,1,6],[4,4,0,1,4,6],[4,5,4,1,1,1],[4,6,2,1,1,0],[5,1,5,1,1,0],[5,2,0,1,1,0],[5,2,3,1,3,5],[5,3,2,1,1,0],
 [5,4,2,1,3,1],[5,4,6,1,2,5],[5,5,3,1,5,1],[5,6,5,1,1,5],[6,2,0,1,2,5],[6,3,3,1,5,3],[6,4,3,1,1,0],[6,4,5,1,4,3]]
def fam(c):
    a,b,d,u,v,r=c; out=[]
    if (d-(1+2*b-a))%p==0 and v==1 and r==0: out.append('sum')
    if a%p and (b-(1+a*v))%p==0 and (d-a*v*v)%p==0 and (2*a*r-1)%p==0: out.append('prod')
    if (a-1)%p and (b-(v*(a-1)-1))%p==0 and (d-(1+v*v*(a-1)))%p==0 and (2*(a-1)*r-1)%p==0: out.append('dual')
    return out
XY=mul(Xv,Yv)
cur={'sum':add(add(Xv,Yv),one),'prod':sub(XY,one),'dual':add(XY,add(Xv,Yv))}
res=collections.Counter()
for c in curves:
    a,b,d,u,v,rho=c
    S0,U0,steps,out=build(a,b,d,u,v,rho)
    E0=S0[0]; (name,)=fam(c)
    ms=[m for m in range(1,7) if not sub(E0,smul(m,cur[name]))]
    res[(name,tuple(ms)!=())]+=1
    if not ms: print(c,name,E0)
print(dict(res))
