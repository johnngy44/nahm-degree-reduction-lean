# Emit the literals R_j[l] of TData.lean from tform.pkl (made by tgen.py).
# Slot layout of a literal term: [0, v, 0, e, i, f, u, 0] = exponents of (-, W, -, H, h, tau, B, -),
# so that  H^{a_j} Psi_j = sum_l D^l * eval(R_j[l]) + (principal or special part).
import pickle, flint, sys
from fractions import Fraction as Fr
from collections import defaultdict
class P(pickle.Unpickler):
    def find_class(self,m,n):
        if (m,n)==('flint.types.fmpz','fmpz'): return flint.fmpz
        raise pickle.UnpicklingError('refused')
T=P(open(sys.argv[1],'rb')).load()
out=[]
def lit(name,doc,terms):
    terms=sorted(terms,reverse=True)
    parts=[' '.join(map(str,m))+f' {c.numerator} {c.denominator}' for m,c in terms]
    lines=[];cur=''
    for p in parts:
        s=p+';'
        if len(cur)+len(s)>96: lines.append(cur); cur=''
        cur+=s
    lines.append(cur.rstrip(';'))
    body='\\\n    '.join(lines)
    return f'/-- {doc} -/\ndef {name} : QPoly := ofString 8\n  "{body}"\n'
summary={}
for j in (1,2,3):
    a,G=T[j]
    byl=defaultdict(list)
    for m,c in G.items():
        i,l,u,v,e,f=(int(x) for x in m)
        byl[l].append(((0,v,0,e,i,f,u,0),Fr(*c)))
    L=max(byl)
    names=[]
    for l in range(L+1):
        nm=f'R{j}_{l}'; names.append(nm)
        out.append(lit(nm,f'The coefficient of `D^{l}` in the remainder of `H^{a} Ψ{j}` ({len(byl[l])} terms).',byl[l]))
    out.append(f'/-- The remainder of `H^{a} Ψ{j}`, by powers of `D`. -/\ndef R{j} : List QPoly := [{", ".join(names)}]\n')
    summary[j]=(a,[len(byl[l]) for l in range(L+1)])
open(sys.argv[2],'w').write('\n'.join(out))
print(summary)
