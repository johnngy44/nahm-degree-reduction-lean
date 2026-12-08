import NahmDR.Flat24P

/-!
# The flat fibres: the first-order system at a conic place

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 15.14 and
Proposition 15.16. Fix a flat fibre (family `f`, residue `c̄`), its exact locus `p*`
(`aS, bS, lBs, lCs, lR`, with the `t` and, for families `1, 3`, the `C` of the datum) and a
datum `p = p* + w η` (`w ≠ 0` small, `η` integral with residues `e ≠ 0`). At a conic place with
`h̄ ∉ {0, −1}` and `δ ≡ g = gOf f t h`:

* along the data line, `Fⱼ(h, δ; p) = Fⱼ(h, δ; p*) + w λⱼ + O(w²)` (`expand2`, `line_red`);
* along the `δ`-line through `g`, `Fⱼ(h, δ; p*) = (δ − g) νⱼ + O((δ − g)²)`, because
  `Fⱼ(h, g; p*) = 0` on the exact locus (`Fv_locus`);
* if `‖δ − g‖ > ‖w‖`, the `νⱼ` reduce to `0` for all `j`, against the census (`fib_nu`); otherwise
  `z = (δ − g)/w` is integral and `z̄ ν̄ⱼ + λ̄ⱼ = 0`, so `h̄` is a root of `gpF` (`fib_root`).

`flat_root` is the result.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Top5 NahmDR.Deriv7 NahmDR.Cen22 NahmDR.Cusp24 NahmDR.Res22 NahmDR.FPoly

namespace NahmDR.Con24

namespace Flat

/-! ## Constants -/

theorem norm_two' : ‖(2 : C7)‖ = 1 := by
  have h := C7.norm_natCast_eq_one (N := 2) (by norm_num)
  simpa using h

theorem norm_half : ‖(2⁻¹ : C7)‖ = 1 := by rw [norm_inv, norm_two', inv_one]

theorem norm_24inv : ‖(24⁻¹ : C7)‖ = 1 := by
  have h := C7.norm_natCast_eq_one (N := 24) (by norm_num)
  rw [norm_inv]
  simp only [Nat.cast_ofNat] at h
  rw [h, inv_one]

theorem resC_half : resC (2⁻¹ : C7) = φ7 (4 : ℕ) := by
  refine resC_nat ?_
  have h2 : (2 : C7) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  have e : (2⁻¹ : C7) - ((4 : ℕ) : C7) = -(7 * 2⁻¹) := by
    push_cast
    linear_combination 4 * h2
  rw [e, norm_neg, norm_mul, C7.norm_seven, norm_half, mul_one]
  norm_num

theorem resC_small_mul {t x : C7} (ht : ‖t‖ < 1) (hx : ‖x‖ ≤ 1) : resC (t * x) = 0 :=
  resC_eq_zero (lt_of_le_of_lt (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hx)
    ht)

/-! ## The exact loci in the normalised chart -/

/-- `α*`. -/
def aS (f : ℕ) : C7 := if f ≤ 2 then 0 else 1

/-- `β*`. -/
def bS (f : ℕ) : C7 := if f ≤ 2 then 0 else -1

/-- `δ = g(h)` on the curve `Γ = 0`: `g = h` (families `1, 2`), `g = (h − t + 1)²/(h − t)`
(families `3, 4`). -/
def gOf (f : ℕ) (t h : C7) : C7 := if f ≤ 2 then h else (h - t + 1) ^ 2 * (h - t)⁻¹

theorem nhs {t h : C7} (ht : ‖t‖ < 1) (hh : ‖h‖ = 1) : ‖h - t‖ = 1 := by
  rw [← hh]
  refine UCensus.norm_eq_of_sub_lt ?_
  rw [show h - t - h = -t by ring, norm_neg, hh]
  exact ht

theorem nhs1 {t h : C7} (ht : ‖t‖ < 1) (hh1 : ‖h + 1‖ = 1) : ‖h - t + 1‖ = 1 := by
  rw [← hh1]
  refine UCensus.norm_eq_of_sub_lt ?_
  rw [show h - t + 1 - (h + 1) = -t by ring, norm_neg, hh1]
  exact ht

theorem norm_gOf {f : ℕ} {t h : C7} (ht : ‖t‖ < 1) (hh : ‖h‖ = 1) (hh1 : ‖h + 1‖ = 1) :
    ‖gOf f t h‖ = 1 := by
  unfold gOf
  split_ifs
  · exact hh
  · rw [norm_mul, norm_pow, norm_inv, nhs1 ht hh1, nhs ht hh]
    norm_num

/-- **`Fⱼ` vanishes on the exact locus** at `δ = g` (Proposition 15.13). -/
theorem Fv_locus {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {j : ℕ} (hj : j ∈ [1, 2, 3, 4])
    {t h C : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hh : ‖h‖ = 1) (hh1 : ‖h + 1‖ = 1) :
    Fv j t h (gOf f t h) (aS f) (bS f) (lBs f C) (lCs f t C) (lR f t C) = 0 := by
  have h0 : h ≠ 0 := by
    intro e
    rw [e, norm_zero] at hh
    exact zero_ne_one hh
  have hhi : h * h⁻¹ = 1 := mul_inv_cancel₀ h0
  have hu0 : h - t ≠ 0 := by
    intro e
    have := nhs ht hh
    rw [e, norm_zero] at this
    exact zero_ne_one this
  have hui : (h - t) * (h - t)⁻¹ = 1 := mul_inv_cancel₀ hu0
  have hg0 : gOf f t h ≠ 0 := by
    intro e
    have := norm_gOf (f := f) ht hh hh1
    rw [e, norm_zero] at this
    exact zero_ne_one this
  -- the point of the locus
  have hA : t * aS f = lA f t := by
    unfold aS lA
    split_ifs <;> ring
  have hB : 1 + t * bS f = lB f t := by
    unfold bS lB
    split_ifs <;> ring
  obtain ⟨X, hX⟩ : ∃ X : C7, X = h - t * aS f := ⟨_, rfl⟩
  have hX0 : X ≠ 0 := by
    rw [hX]
    unfold aS
    split_ifs
    · rw [mul_zero, sub_zero]
      exact h0
    · rw [mul_one]
      exact hu0
  have hY : ((1 + t * bS f) ^ 2 + t * gOf f t h) * h⁻¹ - t = X⁻¹ := by
    rw [hX]
    unfold aS bS gOf
    split_ifs
    · simp only [mul_zero, sub_zero, add_zero, one_pow]
      linear_combination t * hhi
    · rw [mul_one]
      linear_combination ((h - t)⁻¹ * (h * t - t ^ 2 + 1)) * hhi +
        (-h⁻¹ * t ^ 2 + 2 * h⁻¹ * t - h⁻¹ + t) * hui
  have hD : hessDet (lA f t) (lB f t) t X X⁻¹ = t * gOf f t h := by
    rw [← hA, ← hB, ← hY, hX]
    exact hess_norm t h (gOf f t h) (aS f) (bS f) h0
  have hD0 : hessDet (lA f t) (lB f t) t X X⁻¹ ≠ 0 := by
    rw [hD]
    exact mul_ne_zero ht0 hg0
  have L := locus hf hj t C X hX0 hD0
  have eF : Fv j t h (gOf f t h) (aS f) (bS f) (lBs f C) (lCs f t C) (lR f t C) =
      h ^ (3 * j) * Psi (lA f t) (lB f t) t (lBs f C) (lCs f t C) X X⁻¹ j * (t ^ (2 * j))⁻¹ -
        if j = 1 then lR f t C * (h ^ 3 * gOf f t h ^ 3) else 0 := by
    rw [Fv, ← hX, hY, hA, hB]
  rw [eF]
  by_cases hj1 : j = 1
  · subst hj1
    rw [if_pos rfl] at L ⊢
    rw [hD] at L
    have ht2 : t ^ 2 * (t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ ht0)
    obtain ⟨P, hP⟩ : ∃ P : C7, P = Psi (lA f t) (lB f t) t (lBs f C) (lCs f t C) X X⁻¹ 1 :=
      ⟨_, rfl⟩
    rw [← hP] at L ⊢
    have hP' : P = lR f t C * t ^ 2 * gOf f t h ^ 3 := by
      have e : t * P = t * (lR f t C * t ^ 2 * gOf f t h ^ 3) := by
        linear_combination L
      exact mul_left_cancel₀ ht0 e
    rw [hP']
    linear_combination (lR f t C * h ^ 3 * gOf f t h ^ 3) * ht2
  · rw [if_neg hj1] at L ⊢
    rw [L, mul_zero, zero_mul, sub_zero]

/-! ## The residues of the exact loci -/

theorem bnorm_zero : ‖(0 : C7)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one

theorem bnorm_one : ‖(1 : C7)‖ ≤ 1 := le_of_eq norm_one

theorem bnorm_m1 : ‖(-1 : C7)‖ ≤ 1 := by rw [norm_neg]; exact bnorm_one

theorem bnorm_mh : ‖-(2⁻¹ : C7)‖ ≤ 1 := by rw [norm_neg]; exact le_of_eq norm_half

theorem bres_neg {x : C7} (hx : ‖x‖ ≤ 1) : resC (-x) = -resC x := by
  have e : resC (-x) + resC x = 0 := by
    rw [← resC_add (by rw [norm_neg]; exact hx) hx, neg_add_cancel, resC_zero]
  linear_combination e

theorem bres_m1 : resC (-1 : C7) = φ7 6 := by
  rw [bres_neg bnorm_one, resC_one, show (6 : ZMod 7) = -1 by decide, map_neg, map_one]

theorem bres_two : resC (2 : C7) = φ7 2 := by
  have e := resC_nat (x := (2 : C7)) (n := 2) (by rw [Nat.cast_ofNat, sub_self, norm_zero]; norm_num)
  rwa [Nat.cast_ofNat] at e

theorem bres_mh : resC (-(2⁻¹) : C7) = φ7 3 := by
  rw [bres_neg (le_of_eq norm_half : ‖(2⁻¹ : C7)‖ ≤ 1), resC_half, ← map_neg φ7]
  congr 1 <;> decide

theorem bres_zero : resC (0 : C7) = φ7 0 := resC_zero.trans (map_zero φ7).symm

theorem bres_one : resC (1 : C7) = φ7 1 := resC_one.trans (map_one φ7).symm

theorem bres_R {t x : C7} (ht : ‖t‖ < 1) (hx : ‖x‖ ≤ 1) : ‖t * 24⁻¹ + x ^ 2 * 2⁻¹‖ ≤ 1 ∧
    resC (t * 24⁻¹ + x ^ 2 * 2⁻¹) = resC x * resC x * φ7 (4 : ℕ) := by
  have ih : ‖(2⁻¹ : C7)‖ ≤ 1 := le_of_eq norm_half
  have i24 : ‖(24⁻¹ : C7)‖ ≤ 1 := le_of_eq norm_24inv
  have ix2 : ‖x ^ 2‖ ≤ 1 := by rw [sq]; exact nle_mul hx hx
  have i3 : ‖x ^ 2 * 2⁻¹‖ ≤ 1 := nle_mul ix2 ih
  refine ⟨Excl7.ultra_add_le (nle_mul ht.le i24) i3, ?_⟩
  rw [resC_add (nle_mul ht.le i24) i3, resC_small_mul ht i24, zero_add, resC_mul ix2 ih, sq,
    resC_mul hx hx, resC_half]

/-- The data of the four families, as definitional equations. -/
theorem bdat1 (t C : C7) : aS 1 = 0 ∧ bS 1 = 0 ∧ lBs 1 C = 1 ∧ lCs 1 t C = C ∧
    lR 1 t C = t * 24⁻¹ + C ^ 2 * 2⁻¹ := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem bdat2 (t C : C7) : aS 2 = 0 ∧ bS 2 = 0 ∧ lBs 2 C = 2 ∧ lCs 2 t C = t - 2⁻¹ ∧
    lR 2 t C = t * 24⁻¹ + (t - 2⁻¹) ^ 2 * 2⁻¹ := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem bdat3 (t C : C7) : aS 3 = 1 ∧ bS 3 = -1 ∧ lBs 3 C = -C ∧ lCs 3 t C = C ∧
    lR 3 t C = t * 24⁻¹ + C ^ 2 * 2⁻¹ := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem bdat4 (t C : C7) : aS 4 = 1 ∧ bS 4 = -1 ∧ lBs 4 C = -(2⁻¹) ∧ lCs 4 t C = -(2⁻¹) ∧
    lR 4 t C = t * 24⁻¹ + (-(2⁻¹)) ^ 2 * 2⁻¹ := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem bgd1 (c : ZMod 7) : (famBase 1 c).getD 0 0 = 0 ∧ (famBase 1 c).getD 1 0 = 0 ∧
    (famBase 1 c).getD 2 0 = 1 ∧ (famBase 1 c).getD 3 0 = 1 ∧ (famBase 1 c).getD 4 0 = c ∧
    (famBase 1 c).getD 5 0 = 4 * c * c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bgd2 (c : ZMod 7) : (famBase 2 c).getD 0 0 = 0 ∧ (famBase 2 c).getD 1 0 = 0 ∧
    (famBase 2 c).getD 2 0 = 1 ∧ (famBase 2 c).getD 3 0 = 2 ∧ (famBase 2 c).getD 4 0 = 3 ∧
    (famBase 2 c).getD 5 0 = 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bgd3 (c : ZMod 7) : (famBase 3 c).getD 0 0 = 1 ∧ (famBase 3 c).getD 1 0 = 6 ∧
    (famBase 3 c).getD 2 0 = 1 ∧ (famBase 3 c).getD 3 0 = -c ∧ (famBase 3 c).getD 4 0 = c ∧
    (famBase 3 c).getD 5 0 = 4 * c * c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bgd4 (c : ZMod 7) : (famBase 4 c).getD 0 0 = 1 ∧ (famBase 4 c).getD 1 0 = 6 ∧
    (famBase 4 c).getD 2 0 = 1 ∧ (famBase 4 c).getD 3 0 = 3 ∧ (famBase 4 c).getD 4 0 = 3 ∧
    (famBase 4 c).getD 5 0 = 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem base_res1 {c : ℕ} {t C : C7} (ht : ‖t‖ < 1) (iC : ‖C‖ ≤ 1)
    (hC : resC C = φ7 (c : ZMod 7)) :
    ‖aS 1‖ ≤ 1 ∧ ‖bS 1‖ ≤ 1 ∧ ‖lBs 1 C‖ ≤ 1 ∧ ‖lCs 1 t C‖ ≤ 1 ∧ ‖lR 1 t C‖ ≤ 1 ∧
      resC (aS 1) = φ7 ((famBase 1 (c : ZMod 7)).getD 0 0) ∧
      resC (bS 1) = φ7 ((famBase 1 (c : ZMod 7)).getD 1 0) ∧
      φ7 ((famBase 1 (c : ZMod 7)).getD 2 0) = 1 ∧
      resC (lBs 1 C) = φ7 ((famBase 1 (c : ZMod 7)).getD 3 0) ∧
      resC (lCs 1 t C) = φ7 ((famBase 1 (c : ZMod 7)).getD 4 0) ∧
      resC (lR 1 t C) = φ7 ((famBase 1 (c : ZMod 7)).getD 5 0) := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := bdat1 t C
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := bgd1 (c : ZMod 7)
  rw [d1, d2, d3, d4, d5, g0, g1, g2, g3, g4, g5]
  have hR := bres_R ht iC
  refine ⟨bnorm_zero, bnorm_zero, bnorm_one, iC, hR.1, bres_zero, bres_zero, map_one φ7, bres_one,
    hC, ?_⟩
  rw [hR.2, hC, ← map_mul φ7, ← map_mul φ7]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 1000000 in
theorem base_res2 {c : ℕ} {t C : C7} (ht : ‖t‖ < 1) :
    ‖aS 2‖ ≤ 1 ∧ ‖bS 2‖ ≤ 1 ∧ ‖lBs 2 C‖ ≤ 1 ∧ ‖lCs 2 t C‖ ≤ 1 ∧ ‖lR 2 t C‖ ≤ 1 ∧
      resC (aS 2) = φ7 ((famBase 2 (c : ZMod 7)).getD 0 0) ∧
      resC (bS 2) = φ7 ((famBase 2 (c : ZMod 7)).getD 1 0) ∧
      φ7 ((famBase 2 (c : ZMod 7)).getD 2 0) = 1 ∧
      resC (lBs 2 C) = φ7 ((famBase 2 (c : ZMod 7)).getD 3 0) ∧
      resC (lCs 2 t C) = φ7 ((famBase 2 (c : ZMod 7)).getD 4 0) ∧
      resC (lR 2 t C) = φ7 ((famBase 2 (c : ZMod 7)).getD 5 0) := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := bdat2 t C
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := bgd2 (c : ZMod 7)
  rw [d1, d2, d3, d4, d5, g0, g1, g2, g3, g4, g5]
  have i3 : ‖t - 2⁻¹‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact Excl7.ultra_add_le ht.le bnorm_mh
  have hR := bres_R ht i3
  have r3 : resC (t - 2⁻¹) = φ7 3 := by
    rw [sub_eq_add_neg, resC_add ht.le bnorm_mh, resC_eq_zero ht, zero_add, bres_mh]
  refine ⟨bnorm_zero, bnorm_zero, le_of_eq norm_two', i3, hR.1, bres_zero, bres_zero, map_one φ7,
    bres_two, r3, ?_⟩
  rw [hR.2, r3, ← map_mul φ7, ← map_mul φ7]
  congr 1 <;> decide

set_option maxHeartbeats 1000000 in
theorem base_res3 {c : ℕ} {t C : C7} (ht : ‖t‖ < 1) (iC : ‖C‖ ≤ 1)
    (hC : resC C = φ7 (c : ZMod 7)) :
    ‖aS 3‖ ≤ 1 ∧ ‖bS 3‖ ≤ 1 ∧ ‖lBs 3 C‖ ≤ 1 ∧ ‖lCs 3 t C‖ ≤ 1 ∧ ‖lR 3 t C‖ ≤ 1 ∧
      resC (aS 3) = φ7 ((famBase 3 (c : ZMod 7)).getD 0 0) ∧
      resC (bS 3) = φ7 ((famBase 3 (c : ZMod 7)).getD 1 0) ∧
      φ7 ((famBase 3 (c : ZMod 7)).getD 2 0) = 1 ∧
      resC (lBs 3 C) = φ7 ((famBase 3 (c : ZMod 7)).getD 3 0) ∧
      resC (lCs 3 t C) = φ7 ((famBase 3 (c : ZMod 7)).getD 4 0) ∧
      resC (lR 3 t C) = φ7 ((famBase 3 (c : ZMod 7)).getD 5 0) := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := bdat3 t C
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := bgd3 (c : ZMod 7)
  rw [d1, d2, d3, d4, d5, g0, g1, g2, g3, g4, g5]
  have hR := bres_R ht iC
  refine ⟨bnorm_one, bnorm_m1, by rw [norm_neg]; exact iC, iC, hR.1, bres_one, bres_m1,
    map_one φ7, ?_, hC, ?_⟩
  · rw [bres_neg iC, hC, map_neg]
  · rw [hR.2, hC, ← map_mul φ7, ← map_mul φ7]
    congr 1
    push_cast
    ring

set_option maxHeartbeats 1000000 in
theorem base_res4 {c : ℕ} {t C : C7} (ht : ‖t‖ < 1) :
    ‖aS 4‖ ≤ 1 ∧ ‖bS 4‖ ≤ 1 ∧ ‖lBs 4 C‖ ≤ 1 ∧ ‖lCs 4 t C‖ ≤ 1 ∧ ‖lR 4 t C‖ ≤ 1 ∧
      resC (aS 4) = φ7 ((famBase 4 (c : ZMod 7)).getD 0 0) ∧
      resC (bS 4) = φ7 ((famBase 4 (c : ZMod 7)).getD 1 0) ∧
      φ7 ((famBase 4 (c : ZMod 7)).getD 2 0) = 1 ∧
      resC (lBs 4 C) = φ7 ((famBase 4 (c : ZMod 7)).getD 3 0) ∧
      resC (lCs 4 t C) = φ7 ((famBase 4 (c : ZMod 7)).getD 4 0) ∧
      resC (lR 4 t C) = φ7 ((famBase 4 (c : ZMod 7)).getD 5 0) := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := bdat4 t C
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := bgd4 (c : ZMod 7)
  rw [d1, d2, d3, d4, d5, g0, g1, g2, g3, g4, g5]
  have hR := bres_R ht bnorm_mh
  refine ⟨bnorm_one, bnorm_m1, bnorm_mh, bnorm_mh, hR.1, bres_one, bres_m1, map_one φ7, bres_mh,
    bres_mh, ?_⟩
  rw [hR.2, bres_mh, ← map_mul φ7, ← map_mul φ7]
  congr 1 <;> decide

/-- The residues of `p*` are the base point `famBase f c̄` of the census. -/
theorem base_res {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ℕ} {t C : C7}
    (ht : ‖t‖ < 1) (iC : ‖C‖ ≤ 1) (cC : (f = 1 ∨ f = 3) → ‖C - (c : C7)‖ < 1) :
    ‖aS f‖ ≤ 1 ∧ ‖bS f‖ ≤ 1 ∧ ‖lBs f C‖ ≤ 1 ∧ ‖lCs f t C‖ ≤ 1 ∧ ‖lR f t C‖ ≤ 1 ∧
      resC (aS f) = φ7 ((famBase f (c : ZMod 7)).getD 0 0) ∧
      resC (bS f) = φ7 ((famBase f (c : ZMod 7)).getD 1 0) ∧
      φ7 ((famBase f (c : ZMod 7)).getD 2 0) = 1 ∧
      resC (lBs f C) = φ7 ((famBase f (c : ZMod 7)).getD 3 0) ∧
      resC (lCs f t C) = φ7 ((famBase f (c : ZMod 7)).getD 4 0) ∧
      resC (lR f t C) = φ7 ((famBase f (c : ZMod 7)).getD 5 0) := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact base_res1 ht iC (resC_nat (cC (Or.inl rfl)))
  · exact base_res2 ht
  · exact base_res3 ht iC (resC_nat (cC (Or.inr rfl)))
  · exact base_res4 ht

/-! ## The first-order system -/

/-- One equation `u (a + u r) + w (b + w q) = 0` of the first-order system. -/
theorem fo_step {u w a b r q : C7} (hu1 : ‖u‖ < 1) (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1)
    (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (ir : ‖r‖ ≤ 1) (iq : ‖q‖ ≤ 1)
    (e : u * (a + u * r) + w * (b + w * q) = 0) :
    (‖w‖ < ‖u‖ → resC a = 0) ∧
      (‖u‖ ≤ ‖w‖ → ‖u * w⁻¹‖ ≤ 1 ∧ resC (u * w⁻¹) * resC a + resC b = 0) := by
  have nw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hur : ‖u * r‖ < 1 := by
    rw [mul_comm]
    exact nlt_mul ir hu1
  have hwq : ‖w * q‖ < 1 := by
    rw [mul_comm]
    exact nlt_mul iq hw1
  refine ⟨fun hlt => ?_, fun hle => ?_⟩
  · have h1 : ‖u * (a + u * r)‖ = ‖w * (b + w * q)‖ := by
      rw [eq_neg_of_add_eq_zero_left e, norm_neg]
    have h2 : ‖w * (b + w * q)‖ ≤ ‖w‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Excl7.ultra_add_le ib hwq.le)
    have h3 : ‖a + u * r‖ < 1 := by
      have h4 : ‖u‖ * ‖a + u * r‖ < ‖u‖ * 1 := by
        rw [mul_one, ← norm_mul, h1]
        exact lt_of_le_of_lt h2 hlt
      exact lt_of_mul_lt_mul_left h4 (norm_nonneg _)
    have e2 : a = (a + u * r) + -(u * r) := by ring
    have h5 : ‖a‖ < 1 := by
      rw [e2]
      exact ultra_add_lt h3 (by rw [norm_neg]; exact hur)
    exact resC_eq_zero h5
  · have iz : ‖u * w⁻¹‖ ≤ 1 := by
      rw [norm_mul, norm_inv, mul_inv_le_iff₀ nw, one_mul]
      exact hle
    refine ⟨iz, ?_⟩
    have hwi : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
    have e2 : u * w⁻¹ * a + b = -(u * w⁻¹ * (u * r) + w * q) := by
      linear_combination w⁻¹ * e - (b + w * q) * hwi
    have hs : ‖u * w⁻¹ * a + b‖ < 1 := by
      rw [e2, norm_neg]
      exact ultra_add_lt (nlt_mul iz hur) hwq
    have h0 := resC_eq_zero hs
    rw [resC_add (nle_mul iz ia) ib, resC_mul iz ia] at h0
    exact h0

/-- **The value of one equation near the curve**: `Fⱼ(h, δ; p* + w η) = u (a + u r) + w (b + w q)`
with `u = δ − g`, `a, b, r, q` integral, `ā = ∂_δ H̄ⱼ` (the `δ`-line literal) and `b̄ = λ̄ⱼ(η̄)`
(the data-line literal) at `(h̄, ḡ)`. -/
theorem fo_val {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ℕ} {j : ℕ}
    (hj : j ∈ [1, 2, 3, 4]) {s : String} (hc : chk2With j (hP j) s = true)
    (hv : Norm22.varsOK vP (hP j) = true) {t h δ C w η0 η1 η3 η4 η5 : C7}
    {e0 e1 e3 e4 e5 : ℕ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hh : ‖h‖ = 1) (hh1 : ‖h + 1‖ = 1)
    (iδ : ‖δ‖ ≤ 1) (hδ0 : δ ≠ 0) (hδg : ‖δ - gOf f t h‖ < 1) (iC : ‖C‖ ≤ 1)
    (cC : (f = 1 ∨ f = 3) → ‖C - (c : C7)‖ < 1) (hw1 : ‖w‖ < 1)
    (c0 : ‖η0 - (e0 : C7)‖ < 1) (c1 : ‖η1 - (e1 : C7)‖ < 1) (c3 : ‖η3 - (e3 : C7)‖ < 1)
    (c4 : ‖η4 - (e4 : C7)‖ < 1) (c5 : ‖η5 - (e5 : C7)‖ < 1) :
    ∃ a b r q : C7, ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖r‖ ≤ 1 ∧ ‖q‖ ≤ 1 ∧
      Fv j t h δ (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w) (lCs f t C + η4 * w)
        (lR f t C + η5 * w) =
        (δ - gOf f t h) * (a + (δ - gOf f t h) * r) + w * (b + w * q) ∧
      resC a = (toD (litP2 (famBase f (c : ZMod 7)) (resC h) (resC (gOf f t h)) (parseN2 s))).2 ∧
      resC b = (toD (litP1 (famBase f (c : ZMod 7)) (resC h) (resC (gOf f t h))
        (φ7 (e0 : ZMod 7)) (φ7 (e1 : ZMod 7)) (φ7 (e3 : ZMod 7)) (φ7 (e4 : ZMod 7))
        (φ7 (e5 : ZMod 7)) (parseN2 s))).2 := by
  have h0 : h ≠ 0 := by
    intro e
    rw [e, norm_zero] at hh
    exact zero_ne_one hh
  obtain ⟨g, hg⟩ : ∃ g : C7, g = gOf f t h := ⟨_, rfl⟩
  rw [← hg] at hδg ⊢
  have ig : ‖g‖ = 1 := by rw [hg]; exact norm_gOf ht hh hh1
  have g0 : g ≠ 0 := by
    intro e
    rw [e, norm_zero] at ig
    exact zero_ne_one ig
  obtain ⟨iaS, ibS, iBs, iCs, iR, raS, rbS, r2, rBs, rCs, rR⟩ := base_res hf (c := c) ht iC cC
  have i0 : ‖(0 : C7)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
  have i1 : ‖(1 : C7)‖ ≤ 1 := le_of_eq norm_one
  have iu : ‖δ - g‖ ≤ 1 := hδg.le
  -- the data line
  have hφ := line_red hj hc hv ht0 ht hh (dl := (δ, 0)) (al := (aS f, η0)) (bl := (bS f, η1))
    (Bl := (lBs f C, η3)) (Cl := (lCs f t C, η4)) (rl := (lR f t C, η5)) ⟨iδ, i0⟩
    ⟨iaS, int_of_cong c0⟩ ⟨ibS, int_of_cong c1⟩ ⟨iBs, int_of_cong c3⟩ ⟨iCs, int_of_cong c4⟩
    ⟨iR, int_of_cong c5⟩ ∅ (fun x _ _ => by simpa using hδ0)
  obtain ⟨hfφ, hredφ⟩ := hφ
  -- the δ-line through g
  have hψ := line_red hj hc hv ht0 ht hh (dl := (g, 1)) (al := (aS f, 0)) (bl := (bS f, 0))
    (Bl := (lBs f C, 0)) (Cl := (lCs f t C, 0)) (rl := (lR f t C, 0)) ⟨ig.le, i1⟩
    ⟨iaS, i0⟩ ⟨ibS, i0⟩ ⟨iBs, i0⟩ ⟨iCs, i0⟩ ⟨iR, i0⟩ {-g} (fun x _ hx h0' => hx (by
      have h1 : g + 1 * x = 0 := h0'
      rw [Finset.mem_singleton]
      linear_combination h1))
  obtain ⟨hfψ, hredψ⟩ := hψ
  -- values
  have eφw : (lineP j t h (δ, 0) (aS f, η0) (bS f, η1) (lBs f C, η3) (lCs f t C, η4)
      (lR f t C, η5)).eval w = Fv j t h δ (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
        (lCs f t C + η4 * w) (lR f t C + η5 * w) := by
    have e := eval_lineP hj ht0 h0 (δ, 0) (aS f, η0) (bS f, η1) (lBs f C, η3) (lCs f t C, η4)
      (lR f t C, η5) (s := w) (by simpa using hδ0)
    simp only [zero_mul, add_zero] at e
    exact e
  have eφ0 : (lineP j t h (δ, 0) (aS f, η0) (bS f, η1) (lBs f C, η3) (lCs f t C, η4)
      (lR f t C, η5)).coeff 0 = Fv j t h δ (aS f) (bS f) (lBs f C) (lCs f t C) (lR f t C) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have e := eval_lineP hj ht0 h0 (δ, 0) (aS f, η0) (bS f, η1) (lBs f C, η3) (lCs f t C, η4)
      (lR f t C, η5) (s := 0) (by simpa using hδ0)
    simp only [mul_zero, add_zero] at e
    exact e
  have eψu : (lineP j t h (g, 1) (aS f, 0) (bS f, 0) (lBs f C, 0) (lCs f t C, 0)
      (lR f t C, 0)).eval (δ - g) = Fv j t h δ (aS f) (bS f) (lBs f C) (lCs f t C) (lR f t C) := by
    have hd : g + 1 * (δ - g) = δ := by ring
    have e := eval_lineP hj ht0 h0 (g, 1) (aS f, 0) (bS f, 0) (lBs f C, 0) (lCs f t C, 0)
      (lR f t C, 0) (s := δ - g) (by show g + 1 * (δ - g) ≠ 0; rw [hd]; exact hδ0)
    simp only [zero_mul, add_zero] at e
    rw [e, hd]
  have eψ0 : (lineP j t h (g, 1) (aS f, 0) (bS f, 0) (lBs f C, 0) (lCs f t C, 0)
      (lR f t C, 0)).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have e := eval_lineP hj ht0 h0 (g, 1) (aS f, 0) (bS f, 0) (lBs f C, 0) (lCs f t C, 0)
      (lR f t C, 0) (s := 0) (by simpa using g0)
    simp only [mul_zero, add_zero] at e
    rw [e, hg]
    exact Fv_locus hf hj ht0 ht hh hh1
  -- the expansions
  obtain ⟨rφ, irφ, xφ⟩ := expand2 hfφ hw1.le
  obtain ⟨rψ, irψ, xψ⟩ := expand2 hfψ iu
  refine ⟨_, _, rψ, rφ, hfψ 1, hfφ 1, irψ, irφ, ?_, ?_, ?_⟩
  · rw [eφw, eφ0, ← eψu] at xφ
    rw [eψ0] at xψ
    linear_combination xφ + xψ
  · rw [resC_coeff hfψ, hredψ]
    unfold litL litP2 rlin kdir
    simp only [resC_one, resC_zero, raS, rbS, rBs, rCs, rR, r2]
    rfl
  · have hrδ : resC δ = resC g := resC_cong iδ ig.le hδg
    rw [resC_coeff hfφ, hredφ]
    unfold litL litP1 rlin kdir
    simp only [resC_zero, raS, rbS, rBs, rCs, rR, r2, hrδ, resC_nat c0, resC_nat c1,
      resC_nat c3, resC_nat c4, resC_nat c5]
    rfl

/-- The two line literals of one equation, at a zero. -/
theorem fo_line {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ℕ} {j : ℕ}
    (hj : j ∈ [1, 2, 3, 4]) {s : String} (hc : chk2With j (hP j) s = true)
    (hv : Norm22.varsOK vP (hP j) = true) {t h δ C w η0 η1 η3 η4 η5 : C7}
    {e0 e1 e3 e4 e5 : ℕ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (hh : ‖h‖ = 1) (hh1 : ‖h + 1‖ = 1)
    (iδ : ‖δ‖ ≤ 1) (hδ0 : δ ≠ 0) (hδg : ‖δ - gOf f t h‖ < 1) (iC : ‖C‖ ≤ 1)
    (cC : (f = 1 ∨ f = 3) → ‖C - (c : C7)‖ < 1) (hw1 : ‖w‖ < 1)
    (c0 : ‖η0 - (e0 : C7)‖ < 1) (c1 : ‖η1 - (e1 : C7)‖ < 1) (c3 : ‖η3 - (e3 : C7)‖ < 1)
    (c4 : ‖η4 - (e4 : C7)‖ < 1) (c5 : ‖η5 - (e5 : C7)‖ < 1)
    (hF : Fv j t h δ (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w) (lCs f t C + η4 * w)
      (lR f t C + η5 * w) = 0) :
    ∃ a b r q : C7, ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖r‖ ≤ 1 ∧ ‖q‖ ≤ 1 ∧
      (δ - gOf f t h) * (a + (δ - gOf f t h) * r) + w * (b + w * q) = 0 ∧
      resC a = (toD (litP2 (famBase f (c : ZMod 7)) (resC h) (resC (gOf f t h)) (parseN2 s))).2 ∧
      resC b = (toD (litP1 (famBase f (c : ZMod 7)) (resC h) (resC (gOf f t h))
        (φ7 (e0 : ZMod 7)) (φ7 (e1 : ZMod 7)) (φ7 (e3 : ZMod 7)) (φ7 (e4 : ZMod 7))
        (φ7 (e5 : ZMod 7)) (parseN2 s))).2 := by
  obtain ⟨a, b, r, q, ia, ib, ir, iq, e, ra, rb⟩ :=
    fo_val hf (c := c) hj hc hv ht0 ht hh hh1 iδ hδ0 hδg iC cC hw1 c0 c1 c3 c4 c5
  exact ⟨a, b, r, q, ia, ib, ir, iq, by rw [← e]; exact hF, ra, rb⟩

/-- The residues of `g`: `ḡ = h̄` (type `A`), `h̄ ḡ = (h̄ + 1)²` (type `B`). -/
theorem res_g {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {t h : C7} (ht : ‖t‖ < 1)
    (hh : ‖h‖ = 1) (hh1 : ‖h + 1‖ = 1) :
    (famA f = true → resC (gOf f t h) = resC h) ∧
      (famA f = false → resC h * resC (gOf f t h) = (resC h + 1) ^ 2) := by
  refine ⟨fun hA => ?_, fun hB => ?_⟩
  · have hf2 : f ≤ 2 := by
      rcases hf with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact absurd hA (by decide)
      · exact absurd hA (by decide)
    unfold gOf
    rw [if_pos hf2]
  · have hf2 : ¬ f ≤ 2 := by
      rcases hf with rfl | rfl | rfl | rfl
      · exact absurd hB (by decide)
      · exact absurd hB (by decide)
      · norm_num
      · norm_num
    unfold gOf
    rw [if_neg hf2]
    have hu0 : h - t ≠ 0 := by
      intro e
      have := nhs ht hh
      rw [e, norm_zero] at this
      exact zero_ne_one this
    have hui : (h - t) * (h - t)⁻¹ = 1 := mul_inv_cancel₀ hu0
    have ig : ‖(h - t + 1) ^ 2 * (h - t)⁻¹‖ = 1 := by
      rw [norm_mul, norm_pow, norm_inv, nhs1 ht hh1, nhs ht hh]
      norm_num
    have i2 : ‖(2 : C7)‖ ≤ 1 := le_of_eq norm_two'
    have ib : ‖2 * h - t + 2‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact Excl7.ultra_add_le (Excl7.ultra_add_le (nle_mul i2 hh.le)
        (by rw [norm_neg]; exact ht.le)) i2
    have e : h * ((h - t + 1) ^ 2 * (h - t)⁻¹) - (h + 1) ^ 2 =
        t * ((h - t + 1) ^ 2 * (h - t)⁻¹ - (2 * h - t + 2)) := by
      linear_combination (h - t + 1) ^ 2 * hui
    have hsm : ‖h * ((h - t + 1) ^ 2 * (h - t)⁻¹) - (h + 1) ^ 2‖ < 1 := by
      rw [e]
      refine lt_of_le_of_lt ?_ ht
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [sub_eq_add_neg]
      exact Excl7.ultra_add_le ig.le (by rw [norm_neg]; exact ib)
    have ih1 : ‖h + 1‖ ≤ 1 := hh1.le
    have isq : ‖(h + 1) ^ 2‖ ≤ 1 := by rw [sq]; exact nle_mul ih1 ih1
    rw [← resC_mul hh.le ig.le, resC_cong (nle_mul hh.le ig.le) isq hsm, sq, sq,
      resC_mul ih1 ih1, resC_add hh.le (le_of_eq norm_one), resC_one]

/-- **The first-order system at a conic place** (Lemma 15.14): `‖δ − g‖ ≤ ‖w‖`, and with
`z = (δ − g)/w` the four equations `z̄ ν̄ⱼ + λ̄ⱼ = 0` hold at `(h̄, ḡ)`. -/
theorem flat_sys {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ℕ}
    (hfib : flatFib f (c : ZMod 7) = true)
    (k1 : chk2With 1 (hP 1) sH1 = true) (k2 : chk2With 2 (hP 2) sH2 = true)
    (k3 : chk2With 3 (hP 3) sH3 = true) (k4 : chk2With 4 (hP 4) sH4 = true)
    (v1 : Norm22.varsOK vP (hP 1) = true) (v2 : Norm22.varsOK vP (hP 2) = true)
    (v3 : Norm22.varsOK vP (hP 3) = true) (v4 : Norm22.varsOK vP (hP 4) = true)
    {t h δ C w η0 η1 η3 η4 η5 : C7} {e0 e1 e3 e4 e5 : ℕ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    (hh : ‖h‖ = 1) (hh1 : ‖h + 1‖ = 1) (iδ : ‖δ‖ ≤ 1) (hδ0 : δ ≠ 0)
    (hδg : ‖δ - gOf f t h‖ < 1) (iC : ‖C‖ ≤ 1) (cC : (f = 1 ∨ f = 3) → ‖C - (c : C7)‖ < 1)
    (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1)
    (c0 : ‖η0 - (e0 : C7)‖ < 1) (c1 : ‖η1 - (e1 : C7)‖ < 1) (c3 : ‖η3 - (e3 : C7)‖ < 1)
    (c4 : ‖η4 - (e4 : C7)‖ < 1) (c5 : ‖η5 - (e5 : C7)‖ < 1)
    (hF : ∀ j ∈ [1, 2, 3, 4], Fv j t h δ (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
      (lCs f t C + η4 * w) (lR f t C + η5 * w) = 0) :
    ‖δ - gOf f t h‖ ≤ ‖w‖ ∧ ∀ M ∈ litH,
      resC ((δ - gOf f t h) * w⁻¹) *
          (toD (litP2 (famBase f (c : ZMod 7)) (resC h) (resC (gOf f t h)) M)).2 +
        (toD (litP1 (famBase f (c : ZMod 7)) (resC h) (resC (gOf f t h))
          (φ7 (e0 : ZMod 7)) (φ7 (e1 : ZMod 7)) (φ7 (e3 : ZMod 7)) (φ7 (e4 : ZMod 7))
          (φ7 (e5 : ZMod 7)) M)).2 = 0 := by
  have L := fun {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) {s : String} (hc : chk2With j (hP j) s = true)
      (hv : Norm22.varsOK vP (hP j) = true) =>
    fo_line hf (c := c) hj hc hv ht0 ht hh hh1 iδ hδ0 hδg iC cC hw1 c0 c1 c3 c4 c5 (hF j hj)
  obtain ⟨a1, b1, r1, q1, ia1, ib1, ir1, iq1, E1, ra1, rb1⟩ := L (by simp) k1 v1
  obtain ⟨a2, b2, r2, q2, ia2, ib2, ir2, iq2, E2, ra2, rb2⟩ := L (by simp) k2 v2
  obtain ⟨a3, b3, r3, q3, ia3, ib3, ir3, iq3, E3, ra3, rb3⟩ := L (by simp) k3 v3
  obtain ⟨a4, b4, r4, q4, ia4, ib4, ir4, iq4, E4, ra4, rb4⟩ := L (by simp) k4 v4
  have S1 := fo_step hδg hw0 hw1 ia1 ib1 ir1 iq1 E1
  have S2 := fo_step hδg hw0 hw1 ia2 ib2 ir2 iq2 E2
  have S3 := fo_step hδg hw0 hw1 ia3 ib3 ir3 iq3 E3
  have S4 := fo_step hδg hw0 hw1 ia4 ib4 ir4 iq4 E4
  have hξ : resC h ≠ 0 := resC_ne_zero hh
  have hξ1 : resC h + 1 ≠ 0 := by
    rw [← resC_one, ← resC_add hh.le (le_of_eq norm_one)]
    exact resC_ne_zero hh1
  obtain ⟨hgA, hgB⟩ := res_g hf ht hh hh1
  by_cases hle : ‖δ - gOf f t h‖ ≤ ‖w‖
  · refine ⟨hle, ?_⟩
    obtain ⟨-, z1⟩ := S1.2 hle
    obtain ⟨-, z2⟩ := S2.2 hle
    obtain ⟨-, z3⟩ := S3.2 hle
    obtain ⟨-, z4⟩ := S4.2 hle
    intro M hM
    simp only [litH_eq, List.mem_cons, List.mem_nil_iff, or_false] at hM
    rcases hM with hM | hM | hM | hM
    · rw [hM, ← ra1, ← rb1]
      exact z1
    · rw [hM, ← ra2, ← rb2]
      exact z2
    · rw [hM, ← ra3, ← rb3]
      exact z3
    · rw [hM, ← ra4, ← rb4]
      exact z4
  · exfalso
    have hlt : ‖w‖ < ‖δ - gOf f t h‖ := not_le.mp hle
    obtain ⟨M, hM, hne'⟩ := fib_nu hfib hξ hξ1 hgA hgB
    simp only [litH_eq, List.mem_cons, List.mem_nil_iff, or_false] at hM
    rcases hM with hM | hM | hM | hM
    · rw [hM] at hne'
      exact hne' (by rw [← ra1]; exact S1.1 hlt)
    · rw [hM] at hne'
      exact hne' (by rw [← ra2]; exact S2.1 hlt)
    · rw [hM] at hne'
      exact hne' (by rw [← ra3]; exact S3.1 hlt)
    · rw [hM] at hne'
      exact hne' (by rw [← ra4]; exact S4.1 hlt)

/-- **The flat-fibre root** (Lemma 15.14, Proposition 15.16): at a conic place over a datum
`p* + w η` of a flat fibre (`η̄ ≠ 0`), the residue of `h` is a root of `gpF`. -/
theorem flat_root {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ℕ}
    (hfib : flatFib f (c : ZMod 7) = true)
    (k1 : chk2With 1 (hP 1) sH1 = true) (k2 : chk2With 2 (hP 2) sH2 = true)
    (k3 : chk2With 3 (hP 3) sH3 = true) (k4 : chk2With 4 (hP 4) sH4 = true)
    (v1 : Norm22.varsOK vP (hP 1) = true) (v2 : Norm22.varsOK vP (hP 2) = true)
    (v3 : Norm22.varsOK vP (hP 3) = true) (v4 : Norm22.varsOK vP (hP 4) = true)
    {t h δ C w η0 η1 η3 η4 η5 : C7} {e0 e1 e3 e4 e5 : ℕ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    (hh : ‖h‖ = 1) (hh1 : ‖h + 1‖ = 1) (iδ : ‖δ‖ ≤ 1) (hδ0 : δ ≠ 0)
    (hδg : ‖δ - gOf f t h‖ < 1) (iC : ‖C‖ ≤ 1) (cC : (f = 1 ∨ f = 3) → ‖C - (c : C7)‖ < 1)
    (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1)
    (c0 : ‖η0 - (e0 : C7)‖ < 1) (c1 : ‖η1 - (e1 : C7)‖ < 1) (c3 : ‖η3 - (e3 : C7)‖ < 1)
    (c4 : ‖η4 - (e4 : C7)‖ < 1) (c5 : ‖η5 - (e5 : C7)‖ < 1)
    (he4 : (f = 1 ∨ f = 3) → (e4 : ZMod 7) = 0)
    (hne : (e0 : ZMod 7) ≠ 0 ∨ (e1 : ZMod 7) ≠ 0 ∨ (e3 : ZMod 7) ≠ 0 ∨ (e4 : ZMod 7) ≠ 0 ∨
      (e5 : ZMod 7) ≠ 0)
    (hF : ∀ j ∈ [1, 2, 3, 4], Fv j t h δ (aS f + η0 * w) (bS f + η1 * w) (lBs f C + η3 * w)
      (lCs f t C + η4 * w) (lR f t C + η5 * w) = 0) :
    (toPoly (gpF f (c : ZMod 7) (eOf f (e0 : ZMod 7) (e1 : ZMod 7) (e3 : ZMod 7) (e4 : ZMod 7)
      (e5 : ZMod 7)))).eval₂ φ7 (resC h) = 0 := by
  have hξ : resC h ≠ 0 := resC_ne_zero hh
  have hξ1 : resC h + 1 ≠ 0 := by
    rw [← resC_one, ← resC_add hh.le (le_of_eq norm_one)]
    exact resC_ne_zero hh1
  obtain ⟨hgA, hgB⟩ := res_g hf ht hh hh1
  obtain ⟨-, hsys⟩ := flat_sys hf hfib k1 k2 k3 k4 v1 v2 v3 v4 ht0 ht hh hh1 iδ hδ0 hδg iC cC
    hw0 hw1 c0 c1 c3 c4 c5 hF
  exact fib_root hf hfib hξ hξ1 hgA hgB (z := resC ((δ - gOf f t h) * w⁻¹)) he4 hne hsys

end Flat

end NahmDR.Con24
