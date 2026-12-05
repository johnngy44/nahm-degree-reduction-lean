"""The words of moves of `NahmDR/DU76Defs.lean` and a mirror of its transport check `transOK`.

Usage: python3 -I trans76.py PATH/TO/NahmDR

The moves S, J, T1 act on (a, b, d, B, C, r) mod 7 exactly as `Sec16.mvS`, `mvJ`, `mvT` of
`Thm163Res.lean` (T1 needs a != 0). The 76 residues of `Mats76.mats76` fall into five orbits; a
breadth-first search gives, for each residue, a word to the representative of its orbit in `reps5`.
The excluded fibres are the 428 curve fibres of `Thm163Res.fibWords` and the 32 fibres of
`DU76Defs.five32`; the check is that every other fibre goes to a fibre of a representative that is
not excluded (Lean checks this again with `native_decide`). Prints the lines of `words76`."""
import re, sys
from collections import deque
P = sys.argv[1].rstrip('/\\') + '/'
inv = lambda x: pow(x % 7, 5, 7)
def mvS(v): a, b, d, B, C, r = v; return (d, b, a, C, B, r)
def mvJ(v): a, b, d, B, C, r = v; return ((1 - a) % 7, (-b) % 7, (1 - d) % 7, (4 - B) % 7, (4 - C) % 7, (6 - r) % 7)
def mvT(v):
    a, b, d, B, C, r = v
    if a % 7 == 0:
        return None
    ia = inv(a)
    return ((a - 1) * ia % 7, (-b) * ia % 7, (a * d - b * b) * ia % 7, (4 - B * ia) % 7,
            (C - b * B * ia) % 7, (r - 4 * B * B * ia + 5) % 7)
MV = {'S': mvS, 'J': mvJ, 'T': mvT}
def apply(w, v):
    for c in w:
        v = MV[c](v)
        if v is None:
            return None
    return v
t = open(P + 'Thm163Res.lean', encoding='utf-8').read()
blk = t[t.index('def fibWords'):t.index('def fibs428')]
curves = {tuple(int(x) for x in m[:6]) for m in re.findall(r'\(\((\d+), (\d+), (\d+), (\d+), (\d+), (\d+)\), "', blk)}
s = open(P + 'DU76Defs.lean', encoding='utf-8').read()
blk = s[s.index('def five32'):s.index('def exFib')]
five = {tuple(int(x) for x in m) for m in re.findall(r'\((\d+), (\d+), (\d+), (\d+), (\d+), (\d+)\)', blk)}
m = open(P + 'Mats76.lean', encoding='utf-8').read()
res76 = [tuple(int(x) for x in g) for g in re.findall(r'⟨(\d+), (\d+), (\d+), \[', m)]
reps = [(0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 1), (0, 6, 0)]
assert len(curves) == 428 and len(five) == 32 and len(res76) == 76
ex = lambda v: v in curves or v in five
words = {}
for v in res76:
    seen = {v: ''}
    dq = deque([v])
    while dq and not any(u in reps for u in seen):
        u = dq.popleft()
        for c in 'SJT':
            w = MV[c](u + (0, 0, 0))
            if w is not None and w[:3] not in seen:
                seen[w[:3]] = seen[u] + c
                dq.append(w[:3])
    words[v] = next(seen[u] for u in seen if u in reps)
bad = 0
for v in res76:
    for n in range(343):
        f = v + (n // 49, n // 7 % 7, n % 7)
        if ex(f):
            continue
        g = apply(words[v], f)
        if g is None or g[:3] not in reps or ex(g):
            bad += 1
print('orbit words: max length', max(map(len, words.values())), '; bad transports', bad, file=sys.stderr)
print(',\n'.join('    ((%d, %d, %d), "%s")' % (v + (words[v],)) for v in sorted(words)))
