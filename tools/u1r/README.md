# tools/u1r

Python checks for row `U1.repeated.int` (Section 14 of arXiv:2611.12868): the 22 uncovered
residues of the repeated-root stratum.

* `rep22.py`: the 22 residues (`Rep14Defs.rep22`), read from `NahmDR/Graph7.lean`, and a mirror
  of the centre checks of `Cap23Defs` (`capChk`, `critZ`, `critX`, `critY`, `capZ`). Expected: all
  22 pass `capChk`, cap four at the 16 residues of multiplicity two and five at the six of
  multiplicity three.
* `words22.py`: the words of moves `S, J, T₁` from the 22 residues to the representatives
  `(1, 3, 5)` and `(4, 6, 4)` (`Rep14Defs.words22`) and the check `transOK22` on the
  `22 · 343` fibres. Expected: `bad 0`, maximal length six.
* `pole22.py`: `Rep14Defs.poleOK22`. Expected: `True`.
* `chk4.py [leaves_rep.json]`: the verdict `Rep14Defs.leavesOK` (and `Elim14.leafOK`) on the
  leaves of `Elim14.solve` and `DU14.refine4` at the 686 fibres of the two representatives,
  stored in `leaves_rep.json` (computed by a separate python mirror of `Elim14` and `DU14`, not
  part of this repository). Expected: 621 fibres with no leaf linear in `Y`, 46 with a rational
  point, 3 with the quadratic point of `Mix14.mixEnts` on the leaves of `solve`, and 16 with no
  leaf linear in `Y` on the leaves of `refine4`; `failed 0`.

Lean evaluates all of this itself with `native_decide` (`Rep14.rep_ok1`, `Rep14.rep_ok2`,
`Rep14.transOK22_ok`, `Rep14.poleOK22_ok`, `Rep14.rep22_cover`); nothing here is assumed.
Run with `python3 -I`; `rep22.py` expects to sit in `tools/u1r` of the repository.
