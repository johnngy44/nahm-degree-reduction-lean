# tools/wt22

Python prototype (python-flint) of the weighted forms of Section 22.2 of the paper, at a place
with `v(D) > 0`. Not part of the proof; `NahmDR/Wt22Defs.lean` does the same computation in Lean.

Coordinates: `b, h, X, Y0, D, U, V` with `a = h - X`, `d = b^2/h - Y0`, `Y = Y0 + D/h`,
`U = DB`, `V = DC`; then `q = h^3 Y0(1 + Y0) - b^3 X(1 + X)`.

* `wt3.py 4`: `E_j = h^{3j} Psi_j(U/D, V/D) - C_j(L, T, HD)` for `j = 1, ..., 4`. For shift degree
  `i` and `D`-power `l` with `k = 2j - i - 2l >= 0` the coefficient is divisible by `q^{k+1}`, and
  the quotient is integral at 7 (the 26 + 21 identities of the paper; 1, 4, 9, 15 of them are
  nonzero).
* `wt4.py 4`: the normal form modulo `Y0^2 + Y0 = (Q + b^3 X(1 + X))/h^3` with a variable `Q` for
  `q`. The normal forms of `h^{3j} Psi_j` have `55 + 9`, `767 + 231`, `5661 + 2341`,
  `27074 + 13471` terms; every term of the normal form of `E_j` has weight at least `2j + 1`
  (`Q, U, V`: one, `D`: two) and contains `Q` or `D`.
* `wt5.py 4`: every term of `E_j` contains `D`; the check for `k = 1` in Section 22.3 (the
  shift-free part of weight nine of `E_4`).

All three read `../univ5/univ5all.pkl` (run `../univ5/univ5_all.py` first).
