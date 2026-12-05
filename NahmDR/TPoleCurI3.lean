import NahmDR.TPoleCurDefs

/-!
# Theorem 11.16: the isolated point `(B, C) = (-1/2, 1)`

One `native_decide` (`Sec16.famAllZ`): the point `(B, C, r) = (-1/2, 1, 1/12)` at the matrix
`diag(1, 0)` is an exact coefficient locus along `X + Y + 1 = 0`, and with `ω = 0` each of the
400 normalized directions of `(d, B + 1/2, C - 1, 12 r - 1)` has a checked derivation ending
with `1` or with `T - t₀`.
-/

namespace NahmDR.TPoleCur

theorem famAllZ_TI3 : Sec16.famAllZ true (famTI (-1 / 2) 1) fibsTI = true := by native_decide

end NahmDR.TPoleCur
