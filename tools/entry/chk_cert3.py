# usage: python3 chk_cert3.py <repo>/NahmDR/Graph7.lean
# The order of Graph7.coveredList is not a certificate for the moves S, J, T1 alone (four residues fail);
# the closure under S, J, T1 is nevertheless the same set of 194 residues.
import os,re,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from graph_sjt import *
src=open(sys.argv[1],encoding='utf-8').read()
i=src.index('def coveredList'); j=src.index(']',i)
lst=[tuple(map(int,t)) for t in re.findall(r'\((\d), (\d), (\d)\)',src[i:j])]
print(len(lst), len(set(lst)))
seen=set(); bad=[]
for v in lst:
    ok = regular(v) or S(v) in seen or J(v) in seen or (v[0]!=0 and T(v) in seen)
    if not ok: bad.append(v)
    seen.add(v)
print('bad with SJT-only in given order:',len(bad),bad[:10])
# new order
s2,order,step=closure(sjt)
cov=[v for v in order if not regular(v)]
print(len(order),len(cov))
