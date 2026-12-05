# Family T, integral chart (tools)

Not part of the proof: these scripts produce and cross-check the inputs of
`NahmDR/FamilyTQ.lean` and `NahmDR/FamilyTInt.lean`.

* `famT_Q.py` computes `Q₂, Q₃, Q₄` (`Ψⱼ / ((1 + X + h)ʲ X (1 + X))`) with the Python mirror of
  the calculator in `../family_one/count.py` and writes `famT_Q.json` (about five minutes).
* `gen_lean.py` writes the literals `Q2lit, Q3lit, Q4lit` into `NahmDR/FamilyTQ.lean` from
  `famT_Q.json` and re-reads them.
* `table_port.py` is a literal Python port of the `𝔽₇` checker (`FPoly.lean`, `Residue7.redQ`,
  `FamilyTInt.famTPs`); it predicts the classes that `famT_table` accepts. Expected output:
  `rejected 11` with exactly the classes of `famTExc`.

The Lean checks do not trust any of this: `famT_Q_check` recomputes `Ψ₂, Ψ₃, Ψ₄` with the
verified calculator, and `famT_table` checks a gcd certificate for every class.
