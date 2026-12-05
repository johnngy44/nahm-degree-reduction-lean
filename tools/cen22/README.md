# tools/cen22

Prototype of the leading census of Lemma 22.3 (Section 22.4 of the paper), in Python.

* `qtop.py` (python-flint): the leading forms `Q_{j,j+1} = top_j / D^{j+1}` (`j <= 5`) as polynomials
  in `X, Y, a, b, d, u, v`, from `../univ5/univ5all.pkl`. Writes `Qtop.pkl`.
* `deriv.py`: a mirror of the derivation checker of `NahmDR/Deriv7.lean` over `F_7[X, Y]` (small
  steps and unit steps), with the univariate helpers used to find derivations.
* `census.py`: for each of the 5600 fibres (100 regular matrix residues, 8 shift directions, 7 values
  of `rho`) it builds a derivation from `E0 = Q_{1,2} - rho D`, `Q_{2,3}`, `Q_{3,4}` and the units
  `X, 1 + X, Y, 1 + Y, D`, and checks it with the mirror checker. Result: 5300 fibres have no
  determinant-unit residue point, 268 have exactly one (a rational point), and 32 are curve fibres,
  as in the table of Section 22.4. No derivation has a cofactor with more than 48 terms.

Three shapes of fibre occur. Write `E0 = A(X) Y + B(X)`:
* `gcd(A, B) = 1` (4900 fibres): `A` is a unit at every point; eliminate `Y`, take the gcd of the two
  resultants in `X`, and remove the factors of `X, 1 + X, A, B, A - B, A D`.
* `A = 0` (100 fibres) and `E0 = c (X - x1)(Y - y1)` (600 fibres): all empty, by the analysis of the
  line `X = x1` (and `Y = y1`).

Run with `python3 -I` from this folder: `qtop.py`, then `census.py`.
