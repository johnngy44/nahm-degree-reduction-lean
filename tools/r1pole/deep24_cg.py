"""Check the congruence certificates of NahmDR/Deep24.lean (cubic_deep): the Cg terms have the
stated expressions as left sides, and the right sides are 0 and -3z(1+z).
Run from the repository root: python3 tools/r1pole/deep24_cg.py"""
import ast
class Cg:
    def __init__(s,x,y): s.x=x; s.y=y
    def add(s,o): return Cg(('+',s.x,o.x),('+',s.y,o.y))
    def sub(s,o): return Cg(('-',s.x,o.x),('-',s.y,o.y))
    def mul(s,o): return Cg(('*',s.x,o.x),('*',s.y,o.y))
    def pow(s,n): return Cg(('^',s.x,n),('^',s.y,n))
cT=Cg('t',0); cE=Cg('e',0); cZ=Cg('z','z'); c1=Cg(1,1); c2=Cg(2,2); c3=Cg(3,3)
cA=Cg('a',0); cB=Cg('b',1); cH=Cg('h','z')
def tree(node):
    if isinstance(node,ast.Expression): return tree(node.body)
    if isinstance(node,ast.BinOp):
        op={ast.Add:'+',ast.Sub:'-',ast.Mult:'*',ast.Pow:'^'}[type(node.op)]
        return (op,tree(node.left),tree(node.right))
    if isinstance(node,ast.Name): return node.id
    if isinstance(node,ast.Constant): return node.value
    raise Exception(ast.dump(node))
def parse(s): return tree(ast.parse(s.replace('^','**').replace('ε','e'),mode='eval'))
import sys
src=open(sys.argv[1] if len(sys.argv)>1 else 'NahmDR/Deep24.lean').read()
t1 = (((((cT.sub(c1)).mul(cH.pow(3))).sub(((cB.pow(2)).mul(cZ.add(c2))).mul(cH.pow(2)))).add(((cB.pow(3)).mul((c2.mul((cZ.pow(2)).add(cE))).add(cZ))).mul(cH))).sub(((cB.pow(3)).mul((cZ.pow(2)).add(cE))).mul(cA.sub(c1))))
E1 = "(t - 1) * h ^ 3 - b ^ 2 * (z + 2) * h ^ 2 + b ^ 3 * (2 * (z ^ 2 + ε) + z) * h - b ^ 3 * (z ^ 2 + ε) * (a - 1)"
print(t1.x == parse(E1))
t2 = ((((c3.mul(cT.sub(c1))).mul(cH.pow(2))).sub((c2.mul((cB.pow(2)).mul(cZ.add(c2)))).mul(cH))).add((cB.pow(3)).mul((c2.mul((cZ.pow(2)).add(cE))).add(cZ))))
E2 = "3 * (t - 1) * h ^ 2 - 2 * (b ^ 2 * (z + 2)) * h + b ^ 3 * (2 * (z ^ 2 + ε) + z)"
print(t2.x == parse(E2))
# Check the Lean text of the terms equals what I evaluated: transform Lean term text into python call syntax
import re
def lean_to_py(s):
    s=re.sub(r'\.(add|sub|mul) ', r'.\1(', s)   # method with argument following
    return s
# extract Lean terms
m1=re.search(r"Cg\.lt_of_eq\n(.*?) \(by ring\)", src, re.S).group(1)
m2=re.search(r"Cg\.unit_of_eq\n(.*?) \(by ring\) nu", src, re.S).group(1)
def conv(term):
    # tokenise: replace 'X.op Y' where Y is an atom or parenthesised group by X.op(Y)
    term=' '.join(term.split())
    # recursive descent parser for lean application syntax
    toks=re.findall(r'\(|\)|\.|[A-Za-z0-9_]+',term)
    pos=0
    def atom():
        nonlocal pos
        if toks[pos]=='(':
            pos+=1; v=expr(); assert toks[pos]==')'; pos+=1
        else:
            v=toks[pos]; pos+=1
            v={'cT':cT,'cE':cE,'cZ':cZ,'c1':c1,'c2':c2,'c3':c3,'cA':cA,'cB':cB,'cH':cH}.get(v, int(v) if v.isdigit() else v)
        # postfix .op arg
        while pos<len(toks) and toks[pos]=='.':
            op=toks[pos+1]; pos+=2
            arg=atom_noapp()
            v=getattr(v,op)(arg)
        return v
    def atom_noapp():
        nonlocal pos
        if toks[pos]=='(':
            pos+=1; v=expr(); assert toks[pos]==')'; pos+=1; return v
        v=toks[pos]; pos+=1
        return {'cT':cT,'cE':cE,'cZ':cZ,'c1':c1,'c2':c2,'c3':c3,'cA':cA,'cB':cB,'cH':cH}.get(v, int(v) if v.isdigit() else v)
    def expr(): return atom()
    v=expr(); assert pos==len(toks),(pos,len(toks))
    return v
v1=conv(m1); v2=conv(m2)
print(v1.x==parse(E1), v2.x==parse(E2))
# statement texts in file
print(E1.replace(' ','') in src.replace('\n','').replace(' ',''), E2.replace(' ','') in src.replace('\n','').replace(' ',''))
def ev(tr):
    from sympy import symbols
    z=symbols('z')
    if isinstance(tr,tuple):
        a,b=ev(tr[1]),ev(tr[2])
        return {'+':a+b,'-':a-b,'*':a*b,'^':a**b}[tr[0]]
    return z if tr=='z' else tr
from sympy import expand,symbols
z=symbols('z')
print(expand(ev(v1.y)), expand(ev(v2.y)+3*z*(1+z)))
