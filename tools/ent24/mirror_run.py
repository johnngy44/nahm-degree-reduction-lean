import sys, collections, pickle
sys.path.insert(0,'/home/claude/part24')
from mirror import *
assert sorted(dirs57())==sorted(dirs())
def litS(s):
    # Singular string in X,S,T -> dict
    import re
    out={}
    s=s.replace('-','+-').replace(' ','')
    for term in s.split('+'):
        if not term: continue
        m=re.fullmatch(r'(-?\d*)((?:[XST]\d*)*)',term); assert m,term
        c=m.group(1); c=-1 if c=='-' else (1 if c=='' else int(c))
        mon=[0]*NV
        for v,e in re.findall(r'([XST])(\d*)',m.group(2)):
            mon[{'X':6,'S':3,'T':4}[v]]+=int(e) if e else 1
        out[tuple(mon)]=(out.get(tuple(mon),0)+c)%p
    return {k:v for k,v in out.items() if v}
g49=open('g49.txt').read().split('\n')
for i,k in enumerate([(1,1,1,1),(1,3,2,5),(1,5,4,3)]):
    FLAT[k]=sStep([litS(g49[3*i]),{},litS(g49[3*i+1]),{},litS(g49[3*i+2])],1,[],linVar(3,0),1)
pickle.dump({k:[v[1][0],v[1][2],v[1][4]] for k,v in FLAT.items()},open('flatcert.pkl','wb'))
bad=[]; cnt=collections.Counter(); outs={}
for (al,be,ga) in dirs57():
    for u in range(7):
        o=pairOut(al,be,ga,u); outs[(al,be,ga,u)]=o
        cnt[(mainB(al,be,ga,u)[1],degB(al,be,ga,u)[1],o[0])]+=1
        if not prOK(al,be,ga,u): bad.append((al,be,ga,u,o))
print('bad',bad); print(dict(cnt))
pickle.dump(outs,open('outs.pkl','wb'))
print('points',sum(1 for o in outs.values() if o[0]==2),'flat',sum(1 for o in outs.values() if o[0]==1),'empty',sum(1 for o in outs.values() if o[0]==0))
