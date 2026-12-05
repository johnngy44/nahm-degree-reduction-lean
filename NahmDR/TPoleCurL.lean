import NahmDR.TPoleCurDefs

/-!
# Theorem 11.16: the line family is exact, and its census with `ω = 0`

One `native_decide` (`Sec16.famAllZ`): the line family `famTL` is an exact coefficient locus
along `X + Y + 1 = 0`, and at each of its seven fibres, with the normal coordinate `ω = 0`
(Lemma 11.15 (b)), each of the 400 normalized directions of `(d, C - B - 1/2, b, 12 r - 1)` has a
checked derivation ending with `1` (no point) or with `T - t₀` (one rational point).
-/

namespace NahmDR.TPoleCur

theorem famAllZ_TL : Sec16.famAllZ true famTL fibsTL = true := by native_decide

end NahmDR.TPoleCur
