# Generates NahmDR/Graph7b.lean: the S,J,T-only certificate for the 194 covered residues,
# and checks the data against Graph7.coveredList and Cen23.M23 (read as text).
import itertools, re, sys
p=7
def inv(x): return pow(x,5,p)
def det(v): a,b,d=v; return (a*d-b*b)%p
def S(v): a,b,d=v; return (d,b,a)
def J(v): a,b,d=v; return ((1-a)%p,(-b)%p,(1-d)%p)
def T(v):
    a,b,d=v; ia=inv(a); return ((1-ia)%p,(-b*ia)%p,(det(v)*ia)%p)
def c3(v): a,b,d=v; return d*(d-1)%p
def c2(v): a,b,d=v; return b*(b+2*d-1)%p
def c1(v): a,b,d=v; return b*(2*a-1+b)%p
def c0(v): a,b,d=v; return a*(a-1)%p
def disc(v):
    C3,C2,C1,C0=c3(v),c2(v),c1(v),c0(v)
    return (C2*C2*C1*C1+18*C3*C2*C1*C0-4*C3*C1**3-4*C2**3*C0-27*C3*C3*C0*C0)%p
def regular(v):
    a,b,d=v; D=det(v)
    return (b*(a-1)*(d-1)*(D-a)*(D-d)*(D-a-d+1)*disc(v))%p!=0
allV=list(itertools.product(range(7),repeat=3))
reg=[v for v in allV if regular(v)]
seen=set(reg); order=list(reg)
changed=True
while changed:
    changed=False
    for v in allV:
        if v in seen: continue
        if S(v) in seen or J(v) in seen or (v[0]!=0 and T(v) in seen):
            seen.add(v); order.append(v); changed=True
assert len(order)==194 and len(reg)==100
# certificate check in order
s=set()
for v in order:
    assert regular(v) or S(v) in s or J(v) in s or (v[0]!=0 and T(v) in s), v
    s.add(v)
# compare with Graph7.coveredList
src=open(sys.argv[1]).read()
i=src.index('def coveredList'); j=src.index('def certOK')
cov=[tuple(map(int,m)) for m in re.findall(r'\((\d), (\d), (\d)\)', src[i:j])]
assert len(cov)==194 and set(cov)==set(order), (len(cov), len(set(cov)^set(order)))
# compare with M23
src23=open(sys.argv[2]).read()
i=src23.index('def M23'); j=src23.index('def inM')
M23=[tuple(map(int,m)) for m in re.findall(r'\((\d), (\d), (\d)\)', src23[i:j])]
unc=[v for v in allV if v not in seen]
zc=[v for v in unc if v[1]!=0 and c3(v)==0 and c2(v)==0 and c1(v)==0 and c0(v)==0]
assert zc==[(0,1,0),(1,6,1)], zc
assert set(M23)==set(unc)-set(zc) and len(M23)==147
def fmt(lst):
    out=[]; line='  '
    for k,v in enumerate(lst):
        t='(%d, %d, %d)'%v + (', ' if k<len(lst)-1 else ']')
        if len(line)+len(t)>98:
            out.append(line.rstrip()); line='  '
        line+=t
    out.append(line.rstrip())
    return '\n'.join(out)
def fmt2(lst):
    out=[]; line='  ['
    for k,v in enumerate(lst):
        t='(%d, %d, %d)'%v + (', ' if k<len(lst)-1 else ']')
        if len(line)+len(t)>98:
            out.append(line.rstrip()); line='  '
        line+=t
    out.append(line.rstrip())
    return '\n'.join(out)
body=open(sys.argv[3]).read().replace(':= @@CERT3@@', ':=\n'+fmt2(order))
open(sys.argv[4],'w').write(body)
print('ok', len(order))
