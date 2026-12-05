# tools/u1s

Python checks for row `U1.simple.int` (Section 14 of arXiv:2611.12868): the 76 uncovered residues
of the simple-root stratum.

* `ents76.py PATH/TO/NahmDR`: the centres of the 76 residues (`NahmDR/Mats76.lean`): `q̄` factored
  over `F₇`, the admissible factors, the location divisibility of `Loc14.locOK`; prints the lines
  of `mats76`. Needs python-flint.
* `trans76.py PATH/TO/NahmDR`: the words of moves `S, J, T₁` (`Sec16.mvS`, `mvJ`, `mvT`) from the
  76 residues to the five representatives of `U1S.reps5` and a mirror of the transport check
  `U1S.transOK` (the 428 curve fibres and the 32 five-point fibres excluded); prints the lines of
  `wordOf`.

Lean checks all of this again with `native_decide` (`U1S.mats76_cover`, `U1S.transOK_ok`); nothing
here is assumed.
