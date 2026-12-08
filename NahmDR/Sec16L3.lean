import NahmDR.Sec16Defs

/-!
# Theorem 16.3: the third exact locus, and the census of Section 16.5

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.1 and
16.5. One `native_decide`:

* the third locus `a = d = t`, `b = -t`, `B = 1 - s`, `C = s`, `8(t - 1) r = t + 4s(s - 1)` is an
  exact coefficient locus along `XY + X + Y = 0`: after the first-order expansion in the
  transverse and normal coordinates and the division by the scale (`Norm22.postG`), nothing of
  order `0` is left (`famChk famL3`);
* at the fibre `(t, s) ≡ (0, 4)` of the representative `p₀ = (0, 0, 0, 4, 4, 1)`, with the
  normal coordinate `ω = 0` (Lemma 16.2), each of the 400 normalized directions of
  `(e, f, s, z) = (a + b, d - a, B + C - 1, 8(a - 1)(r - r*))` has a checked derivation ending
  with `1` (no point) or with `T - t₀` (one rational point). This is the four-variable linear
  system of Section 16.5.
-/

namespace NahmDR.Sec16

/-- **The third locus is exact, and the census of Section 16.5.** -/
theorem famAllZ_L3 : famAllZ true famL3 fibs165 = true := by native_decide

end NahmDR.Sec16
