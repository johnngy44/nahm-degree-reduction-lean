import re,collections,json
blocks=open('entry.out').read().split('PAIR ')[1:]
stat=collections.Counter(); t0=collections.Counter()
rows=[]
for b in blocks:
    lines=b.strip().split('\n')
    al,be,ga,u=map(int,lines[0].split())
    d={'k':(al,be,ga,u),'pts':[],'comp':[]}
    for l in lines[1:]:
        if l.startswith('T0GCD'): d['t0']=l[6:]
        elif l.startswith('DIM'): d['dim']=int(l.split()[1]); d['vdim']=int(l.split()[3])
        elif l.startswith('S0'):
            m=re.match(r'S0 DIM (-?\d+) VDIM (-?\d+) GEN (.*)',l); d['s0dim']=int(m.group(1)); d['s0v']=int(m.group(2)); d['s0gen']=m.group(3)
        elif l.startswith('S1'): d['s1dim']=int(l.split()[2]); d['s1v']=int(l.split()[4])
        elif 'S1+N' in l: m=re.search(r'DIM (-?\d+) VDIM (-?\d+)',l); d['ndim']=int(m.group(1)); d['nv']=int(m.group(2))
        elif l.strip().startswith('PT'): m=re.match(r'\s*PT vdim (\d+) : (.*)',l); d['pts'].append((int(m.group(1)),m.group(2)))
        elif l.strip().startswith('COMP'): d['comp'].append(l.strip())
    rows.append(d)
json.dump(rows,open('rows.json','w'))
print('T0 gcd distribution by u:')
byu={}
for d in rows: byu.setdefault(d['k'][3],collections.Counter())[d['t0']]+=1
for u in sorted(byu): print('  u',u,dict(byu[u]))
print('(dim J, s0dim, s1dim):',collections.Counter((d['dim'],d['s0dim'],d['s1dim']) for d in rows))
cur=[d for d in rows if d['dim']==1]
print('curve pairs',len(cur))
for d in cur: print('  ',d['k'],'s0',d['s0dim'],d['s0gen'][:50],'| s1',d['s1dim'],d['s1v'],d['comp'][:3])
fin=[d for d in rows if d['s1dim']==0]
print('pairs with finite s!=0 points:',len(fin),'total vdim',sum(d['s1v'] for d in fin),'radical count',sum(sum(v for v,_ in d['pts']) for d in fin))
print('deg distribution of s!=0 closed points:',collections.Counter(v for d in fin for v,_ in d['pts']))
print('pairs where some s!=0 point satisfies N:',[(d['k'],d['ndim'],d['nv']) for d in fin if d['ndim']>=0][:30])
print('s0 finite: vdim distribution',collections.Counter(d['s0v'] for d in rows if d['s0dim']==0),' empty:',sum(1 for d in rows if d['s0dim']==-1))
