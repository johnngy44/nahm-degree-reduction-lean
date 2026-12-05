"""Write NahmDR/FamilyTQ.lean (the literals Q2lit, Q3lit, Q4lit) from famT_Q.json.

The literals use Lean string gaps (backslash-newline), split at term boundaries so that the
whitespace removed by a gap never separates two digits. A round trip re-reads the written file.
"""
import os, re, json
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, '..', '..', 'NahmDR', 'FamilyTQ.lean')
X, h, B, C = sp.symbols('X h B C')
d = json.load(open(os.path.join(HERE, 'famT_Q.json')))

def terms(J):
    P = sp.Poly(sp.sympify(d[str(J)]), X, h, B, C)
    out = []
    for (a, b, c, e), co in P.terms():
        q = sp.Rational(co)
        assert q.q % 7 != 0
        out.append(f"0 0 {a} {b} {c} {e} {q.p} {q.q}")
    return out

def lean_def(J, ts):
    lines, cur = [], ""
    for t in ts:
        piece = t + ";"
        if len(cur) + len(piece) > 92:
            lines.append(cur)
            cur = ""
        cur += piece
    lines.append(cur.rstrip(";"))
    body = "\\\n    ".join(lines)
    return (f"/-- `Q_{J}` of family T ({len(ts)} terms), in the variables `z₁ z₂ X h B C`. -/\n"
            f"def Q{J}lit : QPoly := ofString 6\n  \"{body}\"\n")

T = {J: terms(J) for J in (2, 3, 4)}
src = open(OUT).read()
start = src.index("/-- `Q_2` of family T")
end = src.index("/-- `[Ψ₀, …, Ψ₄]` of family T")
new = src[:start] + "\n".join(lean_def(J, T[J]) for J in (2, 3, 4)) + "\n" + src[end:]
open(OUT, 'w').write(new)
for J in (2, 3, 4):
    m = re.search(r'def Q%dlit : QPoly := ofString 6\n  "(.*?)"\n' % J, new, re.S)
    assert re.sub(r'\\\n\s*', '', m.group(1)).split(';') == T[J], J
print('wrote', OUT, {J: len(T[J]) for J in T})
