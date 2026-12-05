import pickle
from fractions import Fraction as Fr
class R_(pickle.Unpickler):
    def find_class(self,m,n):
        if m=='fractions' and n=='Fraction':
            import fractions; return fractions.Fraction
        raise pickle.UnpicklingError((m,n))
out,cert=R_(open('face_data.pkl','rb')).load()
FACES=['A','B','C','D','E','AB','AE','BC','CD','CE','DE','CDE','ABCE']
NAMES='ABCDE'
def v7(t): return '⟨%s⟩' % ', '.join(str(x) for x in t)
def frs(c):
    c=Fr(c)
    s=('%d'%c.numerator) if c.denominator==1 else ('%d / %d'%(c.numerator,c.denominator))
    return '('+s+')' if c<0 else s
def qp(d):
    # QPoly literal over 2 variables, sorted decreasing lex
    items=sorted(((k,v) for k,v in d.items() if v!=0), key=lambda kv: kv[0], reverse=True)
    return '[' + ', '.join('([%d, %d], %s)' % (k[0],k[1],frs(v)) for k,v in items) + ']'
L={}
L['faceV']='\n'.join('  | %d => [%s]' % (fi, ', '.join(str(NAMES.index(x)) for x in S)) for fi,S in enumerate(FACES))
L['faceB']='\n'.join('  | %d => %d' % (fi, out[S][0]) for fi,S in enumerate(FACES))
L['faceR1']='\n'.join('  | %d => %s' % (fi, v7(out[S][1])) for fi,S in enumerate(FACES))
L['faceR2']='\n'.join('  | %d => %s' % (fi, v7(out[S][2])) for fi,S in enumerate(FACES))
rows=[];wrows=[];crows=[]
for fi,S in enumerate(FACES):
    for j in (2,3,4):
        E0,recs,wit=out[S][3][j]
        rows.append('  | %d, %d => %s' % (fi,j,v7(E0)))
        wrows.append('  | %d, %d => ((%d, %d), (%d, %d))' % (fi,j,wit[0][0],wit[0][1],wit[1][0],wit[1][1]))
        crows.append('  | %d, %d => [%s]' % (fi,j,', '.join('(%d, %d)'%c for r,cc,c in recs)))
L['faceE0']='\n'.join(rows); L['faceWit']='\n'.join(wrows); L['faceCo']='\n'.join(crows)
arows=[];alrows=[];erows=[]
for fi,S in enumerate(FACES):
    al,As,E=cert[S]
    arows.append('  | %d => [%s]' % (fi, ', '.join('(%d, %s)' % (j, qp(A)) for j,A in As)))
    alrows.append('  | %d => [%d, %d]' % (fi, al[0], al[1]))
    erows.append('  | %d => %s' % (fi, qp(E)))
L['certA']='\n'.join(arows); L['certAl']='\n'.join(alrows); L['certE']='\n'.join(erows)
pickle.dump(L,open('face_lean.pkl','wb'))
for k,v in L.items(): print(k, v[:200].replace('\n',' | '))
