exec(open('depth1.py').read().split("EXC8 = ")[0])
import itertools
def classify(cls, depth_max=4):
    """Digit tree: returns list of (node, status). node = residues mod 7^(d+1)."""
    stack = [((cls[0], cls[1], cls[2]), 0)]
    stats = {'resolved': 0, 'open': []}
    while stack:
        (h0, B0, C0), d = stack.pop()
        rs = [reduce_content(Q[J], h0, B0, C0, d) for J in (2, 3, 4)]
        polys = [p for k, p in rs if k is not None and k <= d]
        b = bound(polys)
        if b is not None and b <= 4:
            stats['resolved'] += 1; continue
        if d == depth_max:
            stats['open'].append(((h0, B0, C0), d, b)); continue
        m = 7 ** (d + 1)
        for u in itertools.product(range(7), repeat=3):
            stack.append(((h0 + m*u[0], B0 + m*u[1], C0 + m*u[2]), d + 1))
    return stats
for cls in [(1,1,6)]:
    s = classify(cls, depth_max=2)
    print(cls, 'resolved nodes', s['resolved'], 'open', len(s['open']), s['open'][:5])
