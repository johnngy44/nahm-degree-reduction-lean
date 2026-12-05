import pickle, sys
from trunc import soft, ctx
from flint import fmpq_mpoly_ctx
out={}
for j in (2,3,4):
    acc,B=soft(j)
    out[j]={m:(int(c.p),int(c.q)) for m,c in acc.to_dict().items()}
pickle.dump(out,open('T24.pkl','wb'))
