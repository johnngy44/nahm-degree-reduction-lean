import pickle
from fractions import Fraction as Fr
from jgen import gens, verts
from certs2 import gen_cert, exact_cert
class R_(pickle.Unpickler):
    def find_class(self,m,n):
        if m=='fractions' and n=='Fraction':
            import fractions; return fractions.Fraction
        raise pickle.UnpicklingError((m,n))
B=R_(open('B24.pkl','rb')).load()
def tup(t): return '(%s)' % ', '.join(str(x) for x in t)
def frs(c):
    s=('%d'%c.numerator) if c.denominator==1 else ('%d / %d'%(c.numerator,c.denominator))
    return '('+s+')' if c<0 else s
gl=[];bl=[]
for j in (2,3,4):
    V=verts(j); G,_=gens(j)
    rows=[]
    for g in sorted(G):
        q,lst=gen_cert(g,V)
        rows.append('(%s, %d, [%s])' % (tup(g), q, ', '.join('(%d, %d)'%(i,n) for i,n in lst)))
    gl.append('  | %d => [\n      %s]' % (j, ',\n      '.join(rows)))
    rows=[]
    for r,(c,E,sup,cert) in sorted(B[j].items()):
        q,lst=cert
        rows.append('(%s, %s, (%d, %d, %d), %d, [%s])' % (frs(c), tup(r), E[4],E[5],E[6], q, ', '.join('(%d, %d)'%(i,n) for i,n in lst)))
    bl.append('  | %d => [\n      %s]' % (j, ',\n      '.join(rows)))
open('gencert.txt','w').write('\n'.join(gl)); open('bdfull.txt','w').write('\n'.join(bl))
print('\n'.join(gl)[:400]); print('\n'.join(bl)[:400])
