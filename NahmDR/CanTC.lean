import NahmDR.DUZDefs
import NahmDR.Cen23Defs

/-!
# Row E1b.u.tpole: the census at the inverse residue `(1, 0, 0)` (Section 11.23)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 11.2(iii): the
inverse chart of the canonical matrix with a pole of `τ` has the matrix residue `diag(1, 0)`.
Every fibre `(1, 0, 0, J, K, R)` outside the curve fibres of Theorem 16.3 passes the
determinant-unit census on the equations stripped of their factors `D` (`DUZ.matOKz`: at most two
points on the leaves of `Elim14.solve`); none of them is a five-point fibre; `(1, 0, 0)` lies in the set `M` of
Section 23.7 (Lemma 23.8 for a transformed shift pole).
-/

namespace NahmDR.CanT

theorem matz100 :
    DUZ.matOKz ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) = true := by
  native_decide

/-- No fibre `(1, 0, 0, J, K, R)` is a five-point fibre. -/
def no5OK : Bool :=
  (List.range 7).all fun J => (List.range 7).all fun K => (List.range 7).all fun R =>
    !decide ((((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (J : ZMod 7),
      (K : ZMod 7), (R : ZMod 7)) ∈ U1S.five32)

theorem no5OK_ok : no5OK = true := by native_decide

theorem no5 {J K R : ℕ} (hJ : J < 7) (hK : K < 7) (hR : R < 7) :
    (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (J : ZMod 7), (K : ZMod 7),
      (R : ZMod 7)) ∉ U1S.five32 := by
  have h1 := List.all_eq_true.mp no5OK_ok J (List.mem_range.mpr hJ)
  have h2 := List.all_eq_true.mp h1 K (List.mem_range.mpr hK)
  have h3 := List.all_eq_true.mp h2 R (List.mem_range.mpr hR)
  simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using h3

theorem inM100 : Cen23.inM 1 0 0 = true := by native_decide

end NahmDR.CanT
