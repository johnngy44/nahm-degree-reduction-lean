# Data for `NahmDR/FamilyOne.lean`

Generated from an independent symbolic computation; a mistake here can only make a Lean check fail.

* `count.py` — a Python mirror of the calculator in `NahmDR/Calc.lean` (same algorithm, exact rationals).
* `gen_fam1.py` — `Ψ₁` of families T and H, the polynomials `F_T`, `F_H` (Section 7.1), and the
  quotient `W` for the substitution `Y = X/(1 - X)`; writes `fam1.pkl`.
* `famH1.py`, `famHcert.py` — the coefficients of `F_H` and their Gröbner basis (contains `τ - 1`).
* `lift.py FH_coeffs.pkl "tau-1" FH_cert.pkl` — multipliers `g_i` with `∑ g_i c_i = τ - 1`
  (degree 3), by exact linear algebra.
* `gen_lean_fam1.py` — writes the data part of `NahmDR/FamilyOne.lean`.

Run in this order: `famHcert.py`, `lift.py …`, `gen_fam1.py`, `gen_lean_fam1.py`
(the last overwrites the Lean file; the hand-written proofs were added afterwards).
