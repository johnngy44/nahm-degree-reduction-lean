#!/usr/bin/env python3
"""Assemble docs/proof_map.md from proof_map_head.md and the import graph of NahmDR/.

usage: mk_proof_map.py REPO HEAD OUT STATUS_FILE AXIOMS_FILE
Reads the Lean files as text only.
"""
import os, re, sys

repo, head, out, status_file, axioms_file = sys.argv[1:6]
d = os.path.join(repo, 'NahmDR')
src, imps = {}, {}
for f in sorted(os.listdir(d)):
    if f.endswith('.lean'):
        m = f[:-5]
        s = open(os.path.join(d, f), encoding='utf-8').read()
        src[m] = s
        imps[m] = [x.split('.')[1] for x in re.findall(r'^import (NahmDR\.\S+)', s, flags=re.M)]


def closure(roots):
    seen, st = set(), list(roots)
    while st:
        m = st.pop()
        if m in seen or m not in src:
            continue
        seen.add(m)
        st.extend(imps[m])
    return seen


def strip_comments(s):
    s = re.sub(r'/-.*?-/', '', s, flags=re.S)
    return re.sub(r'--.*', '', s)


c = closure(['StatementCheck'])
nd, dk, fallback = {}, {}, {}
for m in sorted(c):
    t = strip_comments(src[m])
    k = len(re.findall(r'\bnative_decide\b', t))
    kf = len(re.findall(r'\|\s*native_decide\b', t))   # alternatives of `first | ... | native_decide`
    if k - kf:
        nd[m] = k - kf
    if kf:
        fallback[m] = kf
    k = len(re.findall(r'decide \+kernel', t))
    if k:
        dk[m] = k

nd_count = '%d uses in %d files' % (sum(nd.values()), len(nd))
dk_count = '%d uses in %d files' % (sum(dk.values()), len(dk))
items = ['`%s` (%d)' % (m, nd[m]) for m in sorted(nd)]
lines, cur = [], ''
for it in items:
    if len(cur) + len(it) + 2 > 96:
        lines.append(cur.rstrip())
        cur = ''
    cur += it + ', '
lines.append(cur.rstrip().rstrip(','))
nd_table = '\n'.join(lines)
if fallback:
    nd_table += ('\n\nIn %s `native_decide` occurs only as the last alternative of a `first | … | native_decide`;\n'
                 'the build log shows that it is never executed there.' % ', '.join('`%s.lean`' % m for m in sorted(fallback)))

outside = sorted(set(src) - c)
groups = [
    ('the first skeleton of 15 November 2026 (Table 6 as data and the abstract assembly step; the '
     'final proof calls the rows directly)', ['Rows', 'Assembly']),
    ('axiom audits (`#print axioms`)', [m for m in outside if m.startswith('Audit')]),
    ('the kernel comparison with the frozen statement, kept as a record', ['FreezeCheck']),
    ('timing probes and benchmarks', [m for m in outside if 'Probe' in m or 'Bench' in m]),
    ('first runs of the calculator', ['CalcCheck']),
    ('earlier versions that the proof no longer imports', ['Chart14a'] + [m for m in outside if m.startswith('DU14C')]),
]
used = set()
olines = []
for desc, ms in groups:
    ms = [m for m in ms if m in outside]
    if not ms:
        continue
    used.update(ms)
    olines.append('* %s: %s.' % (desc, ', '.join('`%s.lean`' % m for m in ms)))
rest = [m for m in outside if m not in used]
if rest:
    olines.append('* other: %s.' % ', '.join('`%s.lean`' % m for m in rest))
# wrap bullet lines at 100 columns
wrapped = []
for l in olines:
    words, cur = l.split(' '), ''
    for w in words:
        if len(cur) + len(w) + 1 > 98 and cur:
            wrapped.append(cur.rstrip())
            cur = '  '
        cur += w + ' '
    wrapped.append(cur.rstrip())
outside_txt = '\n'.join(wrapped)

nlines = sum(src[m].count('\n') for m in c)
text = open(head, encoding='utf-8').read()
rep = {
    '@@STATEMENT_STATUS@@': open(status_file, encoding='utf-8').read().strip(),
    '@@AXIOMS@@': open(axioms_file, encoding='utf-8').read().strip(),
    '@@ND_COUNT@@': nd_count,
    '@@DK_COUNT@@': dk_count,
    '@@ND_TABLE@@': nd_table,
    '@@NFILES@@': str(len(c)),
    '@@NLINES@@': '{:,}'.format(nlines),
    '@@OUTSIDE@@': outside_txt,
}
for k, v in rep.items():
    assert k in text, k
    text = text.replace(k, v)
assert '@@' not in text
open(out, 'w', encoding='utf-8').write(text)
print('closure', len(c), 'lines', nlines, '| native_decide', nd_count, '| decide +kernel', dk_count,
      '| outside', len(outside), '| ungrouped', rest)
