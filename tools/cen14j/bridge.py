"""Mirror of `Cen14N.bridge_ok`: every flag and kill of `Cen14J.mats` is an entry of
`Cen14N.nonEnts`, `Cen14.ratEnts` (lift H = (7 - m0) % 7) or `Cen14Q.qEnts` (the same factor).

Run: python3 bridge.py PATH/TO/NahmDR   (reads the Lean sources as text)
"""
import re, sys
U = sys.argv[1].rstrip('/') + '/'
L = U
def block(path, start):
    s = open(path).read()
    i = s.index(start)
    j = s.index(']\n', i)  # end of list
    return s[i:j]
rat = block(U + 'Cen14.lean', 'def ratEnts : List Ent :=')
rat = [tuple(map(int, t)) for t in re.findall(r'⟨(\d+), (\d+), (\d+), (\d+), (\d+), (\d+)⟩', rat)]
q = block(U + 'Cen14Q.lean', 'def qEnts : List EntQ :=')
q = [tuple(map(int, t)) for t in re.findall(r'⟨(\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+)⟩', q)]
print('ratEnts', len(rat), 'qEnts', len(q))
s = open(L + 'Cen14JDefs.lean').read()
i = s.index('def mats : List CMat := [')
mats_src = s[i:s.index('end NahmDR.Cen14J')]
mats = []
for line in mats_src.split('\n'):
    m = re.match(r'\s*⟨(\d+), (\d+), (\d+), \[(.*)\]⟩,?\s*$', line)
    if not m: continue
    a, b, d = map(int, m.group(1, 2, 3))
    ents = []
    for em in re.finditer(r'⟨\[([\d, ]*)\], \[([^\]]*)\], (true|false)⟩', m.group(4)):
        mm = [int(t) for t in em.group(1).split(',') if t.strip()]
        kills = [tuple(map(int, t)) for t in re.findall(r'\((\d+), (\d+)\)', em.group(2))]
        ents.append((mm, kills, em.group(3) == 'true'))
    mats.append((a, b, d, ents))
print('mats', len(mats))
rs, qs = set(rat), set(q)
used_r, used_q = set(), set()
bad = 0
nonE = []
for a, b, d, ents in mats:
    for mm, kills, ne in ents:
        if ne:
            if len(mm) != 1: bad += 1; print('nonE not rational', a, b, d, mm)
            nonE.append((a, b, d, mm[0]))
        for (B, C) in kills:
            if len(mm) == 1:
                e = (a, b, d, B, C, (7 - mm[0]) % 7)
                if e in rs: used_r.add(e)
                else: bad += 1; print('missing rat', e)
            elif len(mm) == 2:
                e = (a, b, d, B, C, mm[0], mm[1])
                if e in qs: used_q.add(e)
                else: bad += 1; print('missing q', e)
            else:
                bad += 1; print('kill at cubic', a, b, d, mm)
print('bad', bad, 'used rat', len(used_r), 'of', len(rs), 'used q', len(used_q), 'of', len(qs))
print('nonE', len(nonE), nonE)
# H values of ratEnts vs centres
print('rat H range', sorted(set(e[5] for e in rat)))
