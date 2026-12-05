"""The centres of the 76 uncovered simple residues (`NahmDR/Mats76.lean`).

Usage: python3 -I ents76.py PATH/TO/NahmDR

For each residue (a, b, d) mod 7 with b != 0 that is not in `Graph7.coveredList`, q-bar is factored
over F_7; a monic factor is admissible when it is prime to the coordinate factor
h (h - a)(h - a + 1)(b^2 - d h)(b^2 + (1 - d) h). The residues with a repeated admissible factor
(the repeated stratum) are skipped; for the 76 others the script checks the location divisibility
of `Loc14.locOK` (q-bar divides the product of the admissible factors times the coordinate factor)
and prints the lines of `mats76`. Needs python-flint."""
import itertools, re, sys
from collections import Counter
import flint
src = open(sys.argv[1].rstrip('/\\') + '/Graph7.lean', encoding='utf-8').read()
blk = src[src.index('def coveredList'):]
blk = blk[:blk.index(']')]
cov = {tuple(int(v) for v in m.groups()) for m in re.finditer(r'\((\d+), (\d+), (\d+)\)', blk)}
def qbar(a, b, d):
    return flint.nmod_poly([(-b**3 * a * (a - 1)) % 7, (b**3 * (2*a - 1 + b)) % 7,
                            (-b * b * (b + 2*d - 1)) % 7, (d * (d - 1)) % 7], 7)
def coord(a, b, d):
    h = flint.nmod_poly([0, 1], 7)
    return (h * (h - a) * (h - a + 1) * flint.nmod_poly([b * b % 7, (-d) % 7], 7)
            * flint.nmod_poly([b * b % 7, (1 - d) % 7], 7))
out = []
for (a, b, d) in itertools.product(range(7), repeat=3):
    if (a, b, d) in cov or b == 0:
        continue
    q = qbar(a, b, d)
    if q.degree() < 0:
        continue
    _, facs = q.factor()
    co = coord(a, b, d)
    adm = [([int(x) for x in phi.coeffs()][:-1], mult) for phi, mult in facs if phi.gcd(co).degree() == 0]
    if any(mult > 1 for _, mult in adm):
        continue
    prod = flint.nmod_poly([1], 7)
    for c, _ in adm:
        prod = prod * flint.nmod_poly(c + [1], 7)
    assert (prod * co) % q == 0, (a, b, d)
    out.append(((a, b, d), [c for c, _ in adm]))
print('uncovered simple residues', len(out), file=sys.stderr)
print('centre degrees', Counter(len(c) for _, cs in out for c in cs), file=sys.stderr)
lines = []
for (a, b, d), cs in out:
    ents = ', '.join('⟨[%s], [], false⟩' % ', '.join(map(str, c)) for c in cs)
    lines.append('  ⟨%d, %d, %d, [%s]⟩' % (a, b, d, ents))
print(',\n'.join(lines))
