# Remove the soft factor (X - U) from R_j generically; then per-pair analysis of the reduced system.
import sys, pickle
sys.path.insert(0,'/home/claude/part23')
from flint import fmpz_mod_mpoly_ctx, Ordering
p=7
ctx=fmpz_mod_mpoly_ctx.get(['X','A1','A2','A3','A4','U'],p,Ordering.lex)
X,A1,A2,A3,A4,U=ctx.gens()
out=pickle.load(open('/home/claude/part23/Rgen.pkl','rb'))
red={}
for j in [1,2,3,4]:
    R=ctx.from_dict(out[j][1])
    m=0
    while True:
        q,r=divmod(R,X-U)
        if r!=0: break
        R=q; m+=1
    red[j]=(m,{k:int(v) for k,v in R.to_dict().items()})
    print('j',j,'multiplicity of (X-U):',m,'reduced terms',len(R),'degX',R.degrees()[0],'degU',R.degrees()[5])
pickle.dump(red,open('/home/claude/part23/Rred.pkl','wb'))
R2=ctx.from_dict(red[2][1])
print('R2 reduced =',R2)
