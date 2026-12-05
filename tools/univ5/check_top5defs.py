# Mirror of the reader in Top5Defs.lean (RState / readInts / termOf / polyOf): parse the tables in the
# generated Lean file and compare with univ5all.pkl.
import pickle,sys,re
from fractions import Fraction as F
class R(pickle.Unpickler):
    def find_class(self,m,n): raise pickle.UnpicklingError((m,n))
P=R(open(sys.argv[1],'rb')).load()
txt=open(sys.argv[2],encoding='utf-8').read()
def readInts(s):
    neg=False; n=0; has=False; ints=[]; lines=[]
    def flush():
        nonlocal neg,n,has,ints
        if has: ints.append(-n if neg else n)
        neg=False; n=0; has=False
    for ch in s:
        if ch in '0123456789': n=10*n+(ord(ch)-48); has=True
        elif ch=='-': neg=True
        elif ch=='\n':
            flush(); lines.append(ints); ints=[]
        else: flush()
    flush(); lines.append(ints)
    return lines
def polyOf(s):
    out={}
    for ints in readInts(s):
        if len(ints)<2: continue
        num,den=ints[0],ints[1]; l=ints[2:]
        pairs=[(l[i],l[i+1]) for i in range(0,len(l)-1,2)]
        mon=tuple(next((e for v,e in pairs if v==i),0) for i in range(30))
        assert mon not in out
        out[mon]=F(num,den)
    return out
ok=True
for j in range(1,6):
    for nm,i in (('topS',j+1),('subS',j)):
        m=re.search(r'def %s%d : String := "(.*?)"'%(nm,j),txt,re.S)
        got=polyOf(m.group(1))
        want={mm:F(p,q) for mm,(p,q) in P[j].items() if mm[6]+mm[7]==i}
        print(nm,j,len(got),got==want); ok&=(got==want)
print('ALL',ok)
