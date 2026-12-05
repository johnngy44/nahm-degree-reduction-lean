"""Python mirror of BP.parsePoly on the strings of T1Lit5.lean; compares with univ5all.pkl Psi_5."""
import os, sys, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import safe_load as safe
from fractions import Fraction
D = safe.load(sys.argv[2] if len(sys.argv) > 2 else 'univ5all.pkl')
src = open(sys.argv[1]).read()
defs = re.findall(r'def psi5Str(\d+) : String := String.join \[\n(.*?)\]\n', src, re.S)
tot = {}; nparts = 0
for idx, body in defs:
    nparts += 1
    pieces = re.findall(r'^  "([^"]*)"', body, re.M)
    s = ''.join(pieces)
    for term in [t for t in s.split(';') if t != '']:
        parts = term.split(':'); assert len(parts) == 2
        m = [0] * 30
        for p in parts[0].split('.'):
            q = p.split('^')
            if len(q) == 2: m[int(q[0])] = int(q[1])
        cs = parts[1].split('/')
        c = Fraction(int(cs[0]), int(cs[1])) if len(cs) == 2 else Fraction(int(cs[0]))
        key = tuple(m); assert key not in tot; tot[key] = c
ref = {m: Fraction(p, q) for m, (p, q) in D[5].items()}
print('parts', nparts, 'terms', len(tot), 'equal to Psi5', tot == ref)
