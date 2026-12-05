"""FP24Fld.lean: the handwritten parts (fld_head, fld_tail_a/b/c) around three blocks of
Ent24Rank.lean (the rational data, the identities in K, the units at an embedding)."""
import sys
repo, out, d = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(repo + "/NahmDR/Ent24Rank.lean", encoding="utf-8").read()
rat = s[s.index("  -- the rational data\n"):s.index("  -- the facts at a deep embedding\n")]
kb = s[s.index("  have h1x : (1 : K) - x ≠ 0"):s.index("  have fact :")]
unit = s[s.index("    -- units at the embedding\n"):s.index("    -- `σ ≠ 0` and `‖σ‖ < ‖t′‖`\n")]
rd = lambda f: open(d + "/" + f, encoding="utf-8").read()
open(out, "w", encoding="utf-8").write(rd("fld_head.lean") + rd("fld_tail_a.lean") + rat + kb +
    rd("fld_tail_b.lean") + unit + rd("fld_tail_c.lean"))
