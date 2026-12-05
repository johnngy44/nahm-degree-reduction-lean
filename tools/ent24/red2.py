import sys, pickle, subprocess, re, collections, json
sys.path.insert(0,'/home/claude/part23')
from entry import dirs
p=7
red=pickle.load(open('/home/claude/part23/Rred.pkl','rb'))
def spec(j,al,be,ga,u):
    # reduced R_j at A1=al*T, A2=be*T, A3=ga*T, A4=S, U=u  -> string in X,S,T
    d={}
    for (eX,a1,a2,a3,a4,eU),c in red[j][1].items():
        c=c*pow(al,a1,p)*pow(be,a2,p)*pow(ga,a3,p)*pow(u,eU,p)%p
        if c:
            k=(eX,a4,a1+a2+a3); d[k]=(d.get(k,0)+c)%p
    t=['%d*X^%d*S^%d*T^%d'%(c,k[0],k[1],k[2]) for k,c in d.items() if c]
    return '+'.join(t) if t else '0'
L=['LIB "primdec.lib"; LIB "elim.lib"; option(noredefine);','ring r=7,(X,S,T),dp;','ideal J; ideal J2; list pr; int i;']
for (al,be,ga) in dirs():
    for u in range(p):
        L.append('"PAIR %d %d %d %d";'%(al,be,ga,u))
        L.append('J=%s,%s,%s,S*X+T*(%d-%d*X+%d*X^2)-X;'%(spec(2,al,be,ga,u),spec(3,al,be,ga,u),spec(4,al,be,ga,u),al,(2*be)%p,ga))
        L.append('J=std(sat(J,X*(X+1)));')
        L.append('"DIM "+string(dim(J));')
        L.append('if(dim(J)>=0){ pr=minAssGTZ(J); for(i=1;i<=size(pr);i++){ "  C "+string(dim(std(pr[i])))+" "+string(vdim(std(pr[i])))+" : "+string(std(pr[i])); } }')
L.append('quit;')
open('red.sing','w').write('\n'.join(L)+'\n')
subprocess.run('timeout 3000 Singular -q < red.sing > red.out 2>&1',shell=True)
blocks=open('red.out').read().split('PAIR ')[1:]
rows=[]
for b in blocks:
    ls=b.strip().split('\n'); k=tuple(map(int,ls[0].split()))
    dim=None; comps=[]
    for l in ls[1:]:
        if l.startswith('DIM'): dim=int(l.split()[1])
        m=re.match(r'\s*C (-?\d+) (-?\d+) : (.*)',l)
        if m: comps.append((int(m.group(1)),int(m.group(2)),m.group(3)))
    rows.append({'k':k,'dim':dim,'comps':comps})
json.dump(rows,open('red_rows.json','w'))
print('pairs',len(rows),'errors',open('red.out').read().count('error'))
print('dim distribution',collections.Counter(r['dim'] for r in rows))
cur=[r for r in rows if r['dim']==1]
print('curve pairs:',[(r['k'],[c[2] for c in r['comps'] if c[0]==1]) for r in cur])
pts=[(r['k'],c) for r in rows for c in r['comps'] if c[0]==0]
print('isolated closed points total',len(pts),'degree distribution',collections.Counter(c[1] for _,c in pts))
print('number of isolated points per pair distribution',collections.Counter(sum(1 for c in r['comps'] if c[0]==0) for r in rows))
# classify isolated points: soft (X=u), S=0, T=0
def cls(k,g):
    gens=[x.strip() for x in g.split(',')]
    soft=('X-%d'%k[3] in gens) or ('X+%d'%((7-k[3])%7) in gens) or (k[3]==0 and 'X' in gens)
    return ('soft' if soft else 'nonsoft', 'S=0' if 'S' in gens else 'S!=0', 'T=0' if 'T' in gens else 'T!=0')
print('classes',collections.Counter(cls(k,c[2]) for k,c in pts if c[1]==1))
print('sample',[ (k,c[2]) for k,c in pts][:12])
