# tools/con23

Python prototype (python-flint) of the conic check of Section 23.6 of the paper (Lemma 23.6).
Not part of the proof; `NahmDR/Con23Defs.lean` and `NahmDR/Con23Data.lean` do the computation in
Lean.

Coordinates as in `../wt22`: `b, h, hi = 1/h, X, Y0, D, U, V` with `a = h - X`, `d = b^2/h - Y0`,
`Y = Y0 + D/h`, `U = DB`, `V = DC`.

* `conic.py 3`: for `j = 1, 2, 3` the error `E_j = h^{3j} Psi_j(U/D, V/D) - C_j(L, T, HD)` of the
  weighted identity, after `V = hi (bU - S)` (`S = bU - hV = D s / tau`). Every monomial contains
  `D` and has degree in `U` at most its degree in `D` (this is `Q_{n,l} in (D, s)^l`, (23.14),
  (23.15)), except, for `j = 1`, the single term `h^2 D U^2 / 2` (the exact formula (23.13)).
  Output: `j 1 ... bad 1` (that term), `j 2 ... bad 0`, `j 3 ... bad 0`.

Reads `../univ5/univ5all.pkl` (run `../univ5/univ5_all.py` first).
