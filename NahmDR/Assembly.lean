import NahmDR.Rows

/-!
# The assembly of Section 25, in abstract form

The proof of Theorem 2.2 (Section 25) has two parts. The entry argument (Sections 19 and 25) sends
every admissible datum to one of the twenty-nine rows by field-preserving transformations, and each
row bounds `[K : ℚ]` by its cap. Since every cap is at most four, the theorem follows.

`assembly` proves that last step for any notion of datum, entry map and row membership. The
project's main work is to construct `entry` and prove `hentry` and the twenty-nine instances of
`hcap` (BLUEPRINT.md), then instantiate this lemma to prove `degree_reduction`.

STATUS: not yet compiled; the proof is one line.
-/

namespace NahmDR

/-- If every datum enters some row, and each row bounds the degree by its cap, then the degree is
at most four. -/
theorem assembly {Datum : Type*} (deg : Datum → ℕ) (entry : Datum → Row)
    (inRow : Row → Datum → Prop) (hentry : ∀ D, inRow (entry D) D)
    (hcap : ∀ r D, inRow r D → deg D ≤ r.cap) (D : Datum) : deg D ≤ 4 :=
  (hcap _ D (hentry D)).trans (cap_le_four _)

end NahmDR
