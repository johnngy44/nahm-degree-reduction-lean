# tools/univ5

The scripts behind `NahmDR/Univ5Defs.lean`, `Univ5Data.lean`, `Univ5Calc.lean` (the universal
calculator through order five; rows `U0.spole` and `R1.pole` need `λ₅`) and `NahmDR/Top5Defs.lean`
(the two leading shift parts of `Ψ₁, …, Ψ₅`).

* `univ5_psi.py` (python-flint): the universal `Ψ₅` in the 28 variables `𝔇`, `s₁₁ s₁₂ s₂₂`, `B C`,
  `p_k = P_k(X)`, `q_k = P_k(Y)` (`k ≤ 10`). It has 72,822 terms and shift degree at most six.
  Writes `univ5.pkl`.
* `univ5_test.py`: compares `univ5.pkl` with the Python mirror of `Coefficients.lean`
  (`tools/lean_mirror.py`) at random rational points, and prints the largest power of 7 in the
  denominators by shift degree: 1 in degree 0 and 0 in degrees 1 to 6, as in the table of
  Section 22.5 of the paper.

* `univ5_all.py` (python-flint): the same calculation for `Ψ₁, …, Ψ₅`; writes `univ5all.pkl` and
  prints the profile by shift degree. In `Ψⱼ` the part of shift degree `i` has `𝔇ⁱ` in every term;
  the parts of shift degree `j + 1` have 3, 8, 29, 88, 247 terms and those of degree `j` have
  8, 36, 138, 445, 1258.
* `gen_top5defs.py`: writes `NahmDR/Top5Defs.lean` from `univ5all.pkl`: these two parts of each
  `Ψⱼ` as text tables (one term per line: `num den v₁ e₁ v₂ e₂ …`), with the reader and the check
  functions. The tables are not trusted; `Top5Data.lean` compares them with the output of the Lean
  calculator.
* `check_top5defs.py`: a Python mirror of the reader; it parses the tables in the generated Lean
  file and compares them with `univ5all.pkl`.

Run with `python3 -I` from this folder: `univ5_psi.py`, then `univ5_test.py`; `univ5_all.py`, then
`gen_top5defs.py univ5all.pkl ../../NahmDR/Top5Defs.lean`, then
`check_top5defs.py univ5all.pkl ../../NahmDR/Top5Defs.lean`.
