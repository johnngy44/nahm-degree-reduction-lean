import sys, pickle
sys.path.insert(0,'/home/claude/part24')
def lit(name,doc,P):
    items=sorted(P.items())
    if not items: return '/-- %s -/\ndef %s : QPoly := []\n'%(doc,name)
    ts=['(%s, %d)'%(str(list(m)),c) for m,c in items]
    lines=[]; cur='  '
    for i,t in enumerate(ts):
        piece=t+(', ' if i<len(ts)-1 else ']')
        if len(cur)+len(piece)>100: lines.append(cur.rstrip()); cur='  '
        cur+=piece
    lines.append(cur.rstrip())
    return '/-- %s -/\ndef %s : QPoly := [\n%s\n'%(doc,name,'\n'.join(lines))
G=pickle.load(open('shG.pkl','rb'))
out=[]
for j,g in zip((2,3,4),G):
    out.append(lit('shG%d'%j,'The cofactor of `c_%d` in the shallow identity (%d terms).'%(j,len(g)),g))
fc=pickle.load(open('flatcert.pkl','rb'))
names={(1,1,1,1):'fc1',(1,5,4,3):'fc3',(1,3,2,5):'fc5'}
for k in [(1,1,1,1),(1,5,4,3),(1,3,2,5)]:
    a,b,c=fc[k]
    out.append(lit(names[k]+'a','The cofactor of `A` for the flat pair `%s` (%d terms).'%(str(k),len(a)),a))
    out.append(lit(names[k]+'b','The cofactor of `R′₃` for the flat pair `%s`.'%str(k),b))
    out.append(lit(names[k]+'c','The cofactor of the determinant relation for the flat pair `%s`.'%str(k),c))
open('lits.txt','w').write('\n'.join(out))
print(len(out), sum(len(x) for x in out))
