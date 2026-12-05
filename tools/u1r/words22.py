"""Row U1.repeated.int: words of the moves S, J, T1 (Sec16.mvS, mvJ, mvT on (a, b, d, B, C, r)
modulo 7) from the 22 residues of rep22.py to the representatives (1, 3, 5) and (4, 6, 4), by
breadth-first search, and the check of Rep14Defs.transOK22 on all 22 * 343 fibres.
Expected: bad 0, maximal length 6 (the words of Rep14Defs.words22)."""
import importlib.util as u, sys
from collections import deque
import os
sp = u.spec_from_file_location('r22', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rep22.py'))
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    r22 = u.module_from_spec(sp); sp.loader.exec_module(r22)
inv = lambda x: pow(x % 7, 5, 7)
def mvS(v): a, b, d, B, C, r = v; return (d, b, a, C, B, r)
def mvJ(v): a, b, d, B, C, r = v; return ((1 - a) % 7, (-b) % 7, (1 - d) % 7, (4 - B) % 7, (4 - C) % 7, (6 - r) % 7)
def mvT(v):
    a, b, d, B, C, r = v
    if a % 7 == 0: return None
    ia = inv(a)
    return ((a - 1) * ia % 7, (-b) * ia % 7, (a * d - b * b) * ia % 7, (4 - B * ia) % 7,
            (C - b * B * ia) % 7, (r - 4 * B * B * ia + 5) % 7)
MV = {'S': mvS, 'J': mvJ, 'T': mvT}
def apply(w, v):
    for c in w:
        v = MV[c](v)
        if v is None: return None
    return v
reps = [(1, 3, 5), (4, 6, 4)]
words = {}
for v in r22.rep22:
    seen = {v: ''}; dq = deque([v])
    while dq and not any(x in reps for x in seen):
        x = dq.popleft()
        for c in 'SJT':
            w = MV[c](x + (0, 0, 0))
            if w is not None and w[:3] not in seen:
                seen[w[:3]] = seen[x] + c; dq.append(w[:3])
    tgt = [x for x in seen if x in reps]
    assert tgt, v
    words[v] = (seen[tgt[0]], tgt[0])
bad = 0
for v in r22.rep22:
    for n in range(343):
        f = v + (n // 49, n // 7 % 7, n % 7)
        g = apply(words[v][0], f)
        if g is None or g[:3] not in reps: bad += 1
    print(v, words[v], 'cap', r22.capZ(*v))
print('bad', bad, 'maxlen', max(len(w[0]) for w in words.values()))
