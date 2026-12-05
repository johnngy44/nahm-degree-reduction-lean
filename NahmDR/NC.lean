import NahmDR.NDefs

/-!
# The census of row `E1b.n.int`: the compiled checks

`matOKn (1, 0, d)` for the seven residues `d` of `τ` (the census of `DUZ` with the curve
fibres and the two cubic fibres excluded), and the checks at the two cubic fibres: the single
cubic leaf (`cubOK`), the characters `Y³⁸`, `(1 + Y)³⁸` at `X = 3` and `X = 5` (`certOK38`),
and the leaves `(X − 3, G)`, `(X − 5, G)` with bound three.
-/

namespace NahmDR.NInt

open FPoly BPoly Elim14 DU14 DUZ

theorem matn0 : matOKn ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) = true := by
  native_decide

theorem matn1 : matOKn ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((1 : ℕ) : ZMod 7) = true := by
  native_decide

theorem matn2 : matOKn ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((2 : ℕ) : ZMod 7) = true := by
  native_decide

theorem matn3 : matOKn ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((3 : ℕ) : ZMod 7) = true := by
  native_decide

theorem matn4 : matOKn ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((4 : ℕ) : ZMod 7) = true := by
  native_decide

theorem matn5 : matOKn ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((5 : ℕ) : ZMod 7) = true := by
  native_decide

theorem matn6 : matOKn ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((6 : ℕ) : ZMod 7) = true := by
  native_decide

/-- **The census at every `(1, 0, d)`.** -/
theorem matn_all {d : ℕ} (hd : d < 7) :
    matOKn ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((d : ℕ) : ZMod 7) = true := by
  interval_cases d
  · exact matn0
  · exact matn1
  · exact matn2
  · exact matn3
  · exact matn4
  · exact matn5
  · exact matn6

/-! ## The cubic fibres -/

theorem cubA : cubOK 1 0 3 1 3 6 GA = true := by native_decide

theorem cubB : cubOK 1 0 5 1 1 6 GB = true := by native_decide

theorem certA3 : certOK38 (bspec GA 3) 2 4 = true := by native_decide

theorem certA5 : certOK38 (bspec GA 5) 1 1 = true := by native_decide

theorem certB3 : certOK38 (bspec GB 3) 1 1 = true := by native_decide

theorem certB5 : certOK38 (bspec GB 5) 4 2 = true := by native_decide

theorem leafA3 : leafOK ([4, 1], GA) = true ∧ leafB ([4, 1], GA) ≤ 3 := by
  constructor
  · native_decide
  · native_decide

theorem leafA5 : leafOK ([2, 1], GA) = true ∧ leafB ([2, 1], GA) ≤ 3 := by
  constructor
  · native_decide
  · native_decide

theorem leafB3 : leafOK ([4, 1], GB) = true ∧ leafB ([4, 1], GB) ≤ 3 := by
  constructor
  · native_decide
  · native_decide

theorem leafB5 : leafOK ([2, 1], GB) = true ∧ leafB ([2, 1], GB) ≤ 3 := by
  constructor
  · native_decide
  · native_decide

/-! ## No five-point fibre at `(1, 0, d)` -/

/-- No fibre `(1, 0, d, J, K, R)` is a five-point fibre. -/
def no5nOK : Bool :=
  (List.range 7).all fun d => (List.range 7).all fun J => (List.range 7).all fun K =>
    (List.range 7).all fun R =>
      !decide ((((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (d : ZMod 7), (J : ZMod 7),
        (K : ZMod 7), (R : ZMod 7)) ∈ U1S.five32)

theorem no5nOK_ok : no5nOK = true := by native_decide

theorem no5n {d J K R : ℕ} (hd : d < 7) (hJ : J < 7) (hK : K < 7) (hR : R < 7) :
    (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (d : ZMod 7), (J : ZMod 7), (K : ZMod 7),
      (R : ZMod 7)) ∉ U1S.five32 := by
  have h1 := List.all_eq_true.mp no5nOK_ok d (List.mem_range.mpr hd)
  have h2 := List.all_eq_true.mp h1 J (List.mem_range.mpr hJ)
  have h3 := List.all_eq_true.mp h2 K (List.mem_range.mpr hK)
  have h4 := List.all_eq_true.mp h3 R (List.mem_range.mpr hR)
  simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using h4

end NahmDR.NInt
