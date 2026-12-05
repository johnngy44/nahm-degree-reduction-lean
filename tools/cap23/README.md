# tools/cap23

Python mirror (plain integers modulo 7) of the checks of `NahmDR/Cap23Defs.lean` (Section 23.9,
"Determinant support and local lengths"). Not part of the proof; `NahmDR/Cap23Data.lean` runs the
same checks in Lean.

For every row `(a, b, d)` of `M23` with `b != 0`:

* `q_A(h) = d(d-1)h^3 - b^2(b+2d-1)h^2 + b^3(2a-1+b)h - b^3 a(a-1)` splits over `F_7` (Vieta,
  by degree), and every root is excluded (`h = 0, a, a-1`, `b^2 = dh`, `b^2 + (1-d)h = 0`) or equal
  to the single critical root;
* at the critical point `X = h - a`, `Y = b^2/h - d` the first `n >= 1` with
  `P_n = n! b^n G_n != 0` is at most five: `3` (60 rows), `4` (16 rows), `5` (6 rows), and five
  exactly at `(2,2,6), (2,5,6), (4,1,4), (4,6,4), (6,2,2), (6,5,2)`.

`python3 -I caps.py` prints `capAll bad: []`, `sixChk bad: []` and the counts.
