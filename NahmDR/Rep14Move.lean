import NahmDR.Thm163Move
import NahmDR.Thm221

/-!
# Row U1.repeated.int: the moves `S`, `J`, `T₁` without determinant units

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 16 and
Proposition 19.1. `RFacts` is `Sec16.T163.KFacts` with the condition that the determinant is a
unit at every embedding replaced by the four global units `X, 1 + X, Y, 1 + Y`; on the
repeated-root stratum the determinant is not a unit at the places over the centre. The moves
(`rfacts_swap`, `rfacts_refl`, `rfacts_t1`, `rf_move`, `rf_word`) are those of
`Thm163Move.lean`; the letters move as `X ↦ Y` (`S`), `X ↦ -(1 + X)` (`J`) and
`X ↦ -(1 + X)/X` (`T₁`), so the global units move to global units.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.Kap14 NahmDR.Sec16 NahmDR.Sec16.T163

namespace NahmDR.Rep14

/-! ## Global units -/

section GU

variable {K : Type*} [Field K] [CharZero K]

theorem gu_neg {z : K} (h : Thm221.IsGlobalUnit z) : Thm221.IsGlobalUnit (-z) :=
  ⟨neg_ne_zero.mpr h.1, h.2.1.neg, by rw [inv_neg]; exact h.2.2.neg⟩

theorem gu_inv {z : K} (h : Thm221.IsGlobalUnit z) : Thm221.IsGlobalUnit z⁻¹ :=
  ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem gu_mul {z w : K} (h : Thm221.IsGlobalUnit z) (h' : Thm221.IsGlobalUnit w) :
    Thm221.IsGlobalUnit (z * w) :=
  ⟨mul_ne_zero h.1 h'.1, h.2.1.mul h'.2.1, by rw [mul_inv]; exact h.2.2.mul h'.2.2⟩

end GU

/-! ## The facts of a datum -/

/-- **The hypotheses of the repeated-root row** for rational parameters `(a, b, d, B, C, r)` with
residues `(va, vb, vd, vB, vC, vr)` modulo `7` and a point `(x, y)` of `K`: those of
`Sec16.T163.KFacts` without the determinant units, with the four global units
`X, 1 + X, Y, 1 + Y` (`X = x/(1 - x)`, `Y = y/(1 - y)`). -/
structure RFacts {K : Type*} [Field K] [CharZero K] (a b d B C r : ℚ) (x y : K)
    (va vb vd vB vC vr : ZMod 7) : Prop where
  nahm : ∃ (m : ℕ) (α β δ : ℤ), Nat.Coprime 7 m ∧ a * m = α ∧ b * m = β ∧ d * m = δ ∧
    (1 - x) ^ m = x ^ α * y ^ β ∧ (1 - y) ^ m = x ^ β * y ^ δ
  hgen : Algebra.adjoin ℚ {x, y} = ⊤
  hx0 : x ≠ 0
  hy0 : y ≠ 0
  hx1 : x ≠ 1
  hy1 : y ≠ 1
  hD0 : hessDet (a : K) (b : K) (d : K) (x / (1 - x)) (y / (1 - y)) ≠ 0
  hl1 : lam (a : K) (b : K) (d : K) (B : K) (C : K) (x / (1 - x)) (y / (1 - y)) 1 = (r : K)
  hl : ∀ j ∈ [2, 3, 4, 5],
    lam (a : K) (b : K) (d : K) (B : K) (C : K) (x / (1 - x)) (y / (1 - y)) j = 0
  gX : Thm221.IsGlobalUnit (x / (1 - x))
  gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x))
  gY : Thm221.IsGlobalUnit (y / (1 - y))
  gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y))
  ra : RK (φκ va) (a : C7)
  rb : RK (φκ vb) (b : C7)
  rd : RK (φκ vd) (d : C7)
  rB : RK (φκ vB) (B : C7)
  rC : RK (φκ vC) (C : C7)
  rr : RK (φκ vr) (r : C7)

/-- The facts at the residues of a tuple. -/
abbrev RF {K : Type*} [Field K] [CharZero K] (a b d B C r : ℚ) (x y : K) (v : R6) : Prop :=
  RFacts a b d B C r x y v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2

variable {K : Type*} [Field K] [CharZero K]

/-! ## `S` -/

/-- **`S`**: the coordinates exchanged. -/
theorem rfacts_swap {a b d B C r : ℚ} {x y : K} {va vb vd vB vC vr : ZMod 7}
    (F : RFacts a b d B C r x y va vb vd vB vC vr) :
    RFacts d b a C B r y x vd vb va vC vB vr where
  nahm := by
    obtain ⟨m, α, β, δ, hm, ha, hb, hd, E1, E2⟩ := F.nahm
    exact ⟨m, δ, β, α, hm, hd, hb, ha, E2.trans (mul_comm _ _), E1.trans (mul_comm _ _)⟩
  hgen := by
    rw [Set.pair_comm]
    exact F.hgen
  hx0 := F.hy0
  hy0 := F.hx0
  hx1 := F.hy1
  hy1 := F.hx1
  hD0 := by
    rw [Asm24.hessDet_swap]
    exact F.hD0
  hl1 := by
    rw [lam_swap]
    exact F.hl1
  hl := fun j hj => by
    rw [lam_swap]
    exact F.hl j hj
  gX := F.gY
  gX1 := F.gY1
  gY := F.gX
  gY1 := F.gX1
  ra := F.rd
  rb := F.rb
  rd := F.ra
  rB := F.rC
  rC := F.rB
  rr := F.rr

/-! ## `J` -/

/-- **`J`**: `x ↦ 1/x`, `y ↦ 1/y`; `(a, b, d) ↦ (1 - a, -b, 1 - d)`, `B ↦ 1/2 - B`,
`C ↦ 1/2 - C`, `r ↦ 1/6 - r` (Proposition 19.1), with the denominator `2m`. -/
theorem rfacts_refl [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : RFacts a b d B C r x y va vb vd vB vC vr) :
    RFacts (1 - a) (-b) (1 - d) (1 / 2 - B) (1 / 2 - C) (1 / 6 - r) x⁻¹ y⁻¹
      (1 - va) (-vb) (1 - vd) (4 - vB) (4 - vC) (6 - vr) := by
  have eX : x⁻¹ / (1 - x⁻¹) = -1 - x / (1 - x) := Asm24.refl_point F.hx0 F.hx1
  have eY : y⁻¹ / (1 - y⁻¹) = -1 - y / (1 - y) := Asm24.refl_point F.hy0 F.hy1
  have c1 : ((1 - a : ℚ) : K) = 1 - (a : K) := by rw [Rat.cast_sub, Rat.cast_one]
  have c2 : ((-b : ℚ) : K) = -(b : K) := Rat.cast_neg b
  have c3 : ((1 - d : ℚ) : K) = 1 - (d : K) := by rw [Rat.cast_sub, Rat.cast_one]
  have c4 : ((1 / 2 - B : ℚ) : K) = 1 / 2 - (B : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c5 : ((1 / 2 - C : ℚ) : K) = 1 / 2 - (C : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c6 : ((1 / 6 - r : ℚ) : K) = 1 / 6 - (r : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  refine ⟨?_, Asm24.adjoin_inv F.hgen, inv_ne_zero F.hx0, inv_ne_zero F.hy0,
    fun h => F.hx1 (inv_eq_one.mp h), fun h => F.hy1 (inv_eq_one.mp h), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the Nahm equations of `J`
    obtain ⟨m, α, β, δ, hm, ha, hb, hd, E1, E2⟩ := F.nahm
    refine ⟨2 * m, 2 * ((m : ℤ) - α), -(2 * β), 2 * ((m : ℤ) - δ),
      Nat.Coprime.mul_right (by decide) hm, ?_, ?_, ?_, Asm24.nahm_reflect F.hx0 F.hy0 E1, ?_⟩
    · push_cast
      linear_combination (-2 : ℚ) * ha
    · push_cast
      linear_combination (-2 : ℚ) * hb
    · push_cast
      linear_combination (-2 : ℚ) * hd
    · have E2s : (1 - y) ^ m = y ^ δ * x ^ β := by
        rw [mul_comm]
        exact E2
      exact (Asm24.nahm_reflect F.hy0 F.hx0 E2s).trans (mul_comm _ _)
  · -- `D ≠ 0`
    rw [eX, eY, c1, c2, c3, Asm24.hessDet_reflect]
    exact F.hD0
  · -- `λ₁`
    rw [eX, eY, c1, c2, c3, c4, c5, c6, lam_reflect_one, F.hl1]
  · -- `λ₂, …, λ₅`
    intro j hj
    have hj1 : j ≠ 1 := by
      intro h
      rw [h] at hj
      exact absurd hj (by decide)
    rw [eX, eY, c1, c2, c3, c4, c5, lam_reflect_ne_one hj1, F.hl j hj, mul_zero]
  · -- the global units: `X' = -(1 + X)`, `1 + X' = -X`
    rw [eX, show (-1 : K) - x / (1 - x) = -(1 + x / (1 - x)) by ring]
    exact gu_neg F.gX1
  · rw [eX, show (1 : K) + (-1 - x / (1 - x)) = -(x / (1 - x)) by ring]
    exact gu_neg F.gX
  · rw [eY, show (-1 : K) - y / (1 - y) = -(1 + y / (1 - y)) by ring]
    exact gu_neg F.gY1
  · rw [eY, show (1 : K) + (-1 - y / (1 - y)) = -(y / (1 - y)) by ring]
    exact gu_neg F.gY
  · rw [map_sub, map_one, Rat.cast_sub, Rat.cast_one]
    exact RK.one.sub F.ra
  · rw [map_neg, Rat.cast_neg]
    exact F.rb.neg
  · rw [map_sub, map_one, Rat.cast_sub, Rat.cast_one]
    exact RK.one.sub F.rd
  · rw [map_sub, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact rk_half.sub F.rB
  · rw [map_sub, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact rk_half.sub F.rC
  · rw [map_sub, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact rk_sixth.sub F.rr

/-! ## `T₁` -/

/-- **`T₁`** (for `a ≢ 0`): `x ↦ 1/(1 - x)`, `y ↦ y`; `a ↦ (a - 1)/a`, `b ↦ -b/a`,
`d ↦ (ad - b²)/a`, `B ↦ 1/2 - B/a`, `C ↦ C - bB/a`, `r ↦ r - B²/(2a) + 1/24`
(Proposition 19.1), with the denominator `2α²m`. -/
theorem rfacts_t1 [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : RFacts a b d B C r x y va vb vd vB vC vr) (hva : va ≠ 0) :
    RFacts ((a - 1) / a) (-b / a) ((a * d - b ^ 2) / a) (1 / 2 - B / a) (C - b * B / a)
      (r - B ^ 2 / (2 * a) + 1 / 24) (1 - x)⁻¹ y
      ((va - 1) * va⁻¹) (-vb * va⁻¹) ((va * vd - vb ^ 2) * va⁻¹) (4 - vB * va⁻¹)
      (vC - vb * vB * va⁻¹) (vr - 4 * vB ^ 2 * va⁻¹ + 5) := by
  -- `a` is a unit at `7`
  have haC : ‖(a : C7)‖ = 1 := rk_norm_one F.ra (φκ_ne_zero hva)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, norm_zero] at haC
    exact zero_ne_one haC
  have haK : (a : K) ≠ 0 := Rat.cast_ne_zero.mpr ha0
  have rai : RK (φκ va)⁻¹ (a : C7)⁻¹ := rk_inv F.ra haC
  -- the moved point
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr F.hx1.symm
  have hX0 : x / (1 - x) ≠ 0 := div_ne_zero F.hx0 h1x
  have hpJ : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h1x
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ F.hx0
  have e1x : 1 - (1 - x)⁻¹ = -(x * (1 - x)⁻¹) := by linear_combination -hpJ
  have hden : 1 - (1 - x)⁻¹ ≠ 0 := by
    rw [e1x]
    exact neg_ne_zero.mpr (mul_ne_zero F.hx0 (inv_ne_zero h1x))
  have eX : (1 - x)⁻¹ / (1 - (1 - x)⁻¹) = T1.tX (x / (1 - x)) := by
    have e2 : T1.tX (x / (1 - x)) = -x⁻¹ := by
      rw [T1.tX, inv_div, div_eq_mul_inv]
      linear_combination hxx
    rw [e2, div_eq_iff hden]
    linear_combination (-x⁻¹) * hpJ + (-(1 - x)⁻¹) * hxx
  -- the casts
  have c1 : (((a - 1) / a : ℚ) : K) = T1.ta (a : K) := by
    rw [T1.ta, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
  have c2 : ((-b / a : ℚ) : K) = T1.tb (a : K) (b : K) := by
    rw [T1.tb, Rat.cast_div, Rat.cast_neg]
  have c3 : (((a * d - b ^ 2) / a : ℚ) : K) = T1.td (a : K) (b : K) (d : K) := by
    rw [T1.td, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow]
  have c4 : ((1 / 2 - B / a : ℚ) : K) = T1.tB (a : K) (B : K) := by
    rw [T1.tB, Rat.cast_sub, Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c5 : ((C - b * B / a : ℚ) : K) = T1.tC (a : K) (b : K) (B : K) (C : K) := by
    rw [T1.tC, Rat.cast_sub, Rat.cast_div, Rat.cast_mul]
  have c6 : ((r - B ^ 2 / (2 * a) + 1 / 24 : ℚ) : K) =
      (r : K) - (B : K) ^ 2 / (2 * (a : K)) + 1 / 24 := by
    first
      | (push_cast; ring)
      | push_cast
  -- the global units: `X' = -1/x = -(1 + X)/X`, `1 + X' = -1/X`
  have hA : x / (1 - x) = x * (1 - x)⁻¹ := div_eq_mul_inv x (1 - x)
  have hAi : (x / (1 - x))⁻¹ = x⁻¹ * (1 - x) := by rw [hA, mul_inv, inv_inv]
  have h1A : 1 + x / (1 - x) = (1 - x)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [hA]
    linear_combination x * hpJ
  have eXm : (1 - x)⁻¹ / (1 - (1 - x)⁻¹) = -x⁻¹ := by
    rw [div_eq_iff hden]
    linear_combination (-x⁻¹) * hpJ + (-(1 - x)⁻¹) * hxx
  have exi : x⁻¹ = (1 + x / (1 - x)) * (x / (1 - x))⁻¹ := by
    rw [h1A, hAi, mul_comm x⁻¹, ← mul_assoc, inv_mul_cancel₀ h1x, one_mul]
  have e1X : (1 : K) + -x⁻¹ = -(x / (1 - x))⁻¹ := by
    rw [hAi]
    linear_combination (-1 : K) * hxx
  refine ⟨?_, adjoin_t1 F.hgen, inv_ne_zero h1x, F.hy0,
    fun h => F.hx0 (sub_eq_self.mp (inv_eq_one.mp h)), F.hy1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · -- the Nahm equations of `T₁`
    obtain ⟨m, α, β, δ, hm, ha, hb, hd, E1, E2⟩ := F.nahm
    have haC' : (a : C7) * m = α := by
      have h := congrArg (fun q : ℚ => (q : C7)) ha
      simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
      exact h
    have hα : ‖(α : C7)‖ = 1 := by
      rw [← haC', norm_mul, haC, NahmDR.Branch7.C7.norm_natCast_eq_one hm, one_mul]
    have n2 : ‖(2 : C7)‖ = 1 := by
      have h := NahmDR.Branch7.C7.norm_natCast_eq_one (N := 2) (by decide)
      rwa [Nat.cast_ofNat] at h
    have hm' : Nat.Coprime 7 (2 * (α * α).natAbs * m) := by
      apply coprime_of_norm16
      rw [cast_mT16C, norm_mul, norm_mul, norm_mul, hα, n2,
        NahmDR.Branch7.C7.norm_natCast_eq_one hm]
      norm_num
    have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
    obtain ⟨N1, N2⟩ := nahm_T h1x F.hy0 E1 E2
    refine ⟨2 * (α * α).natAbs * m, 2 * α * m * (α - m), -(2 * α * m * β),
      2 * α * (α * δ - β ^ 2), hm', ?_, ?_, ?_, N1, N2⟩
    · rw [cast_mT16Q]
      push_cast
      rw [← ha]
      linear_combination (2 * (a - 1) * a * (m : ℚ) ^ 3) * hai
    · rw [cast_mT16Q]
      push_cast
      rw [← ha, ← hb]
      linear_combination (-2 * a * b * (m : ℚ) ^ 3) * hai
    · rw [cast_mT16Q]
      push_cast
      rw [← ha, ← hb, ← hd]
      linear_combination (2 * a * (m : ℚ) ^ 3 * (a * d - b ^ 2)) * hai
  · -- `D ≠ 0`
    rw [eX, c1, c2, c3]
    exact T1.hessDet_T1_ne haK hX0 F.hD0
  · -- `λ₁`
    rw [eX, c1, c2, c3, c4, c5, T1.lam_T1_one haK hX0 F.hD0, F.hl1, c6]
  · -- `λ₂, …, λ₅`
    intro j hj
    have hj' : 2 ≤ j ∧ j ≤ 5 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      omega
    rw [eX, c1, c2, c3, c4, c5, T1.lam_T1 haK hX0 F.hD0 hj'.1 hj'.2, F.hl j hj]
  · -- the global units
    rw [eXm, exi]
    exact gu_neg (gu_mul F.gX1 (gu_inv F.gX))
  · rw [eXm, e1X]
    exact gu_neg (gu_inv F.gX)
  · exact F.gY
  · exact F.gY1
  · -- the residues
    have e : (((a - 1) / a : ℚ) : C7) = ((a : C7) - 1) * (a : C7)⁻¹ := by
      rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one, div_eq_mul_inv]
    rw [e, map_mul, map_sub, map_one, map_inv₀]
    exact (F.ra.sub RK.one).mul rai
  · have e : ((-b / a : ℚ) : C7) = -(b : C7) * (a : C7)⁻¹ := by
      rw [Rat.cast_div, Rat.cast_neg, div_eq_mul_inv]
    rw [e, map_mul, map_neg, map_inv₀]
    exact F.rb.neg.mul rai
  · have e : (((a * d - b ^ 2) / a : ℚ) : C7) =
        ((a : C7) * (d : C7) - (b : C7) ^ 2) * (a : C7)⁻¹ := by
      rw [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, div_eq_mul_inv]
    rw [e, map_mul, map_sub, map_mul, map_pow, map_inv₀]
    exact ((F.ra.mul F.rd).sub (F.rb.pow 2)).mul rai
  · have e : ((1 / 2 - B / a : ℚ) : C7) = 1 / 2 - (B : C7) * (a : C7)⁻¹ := by
      rw [Rat.cast_sub, Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        div_eq_mul_inv (B : C7)]
    rw [e, map_sub, map_mul, map_inv₀]
    exact rk_half.sub (F.rB.mul rai)
  · have e : ((C - b * B / a : ℚ) : C7) = (C : C7) - (b : C7) * (B : C7) * (a : C7)⁻¹ := by
      rw [Rat.cast_sub, Rat.cast_div, Rat.cast_mul, div_eq_mul_inv]
    rw [e, map_sub, map_mul, map_mul, map_inv₀]
    exact F.rC.sub ((F.rb.mul F.rB).mul rai)
  · have e : ((r - B ^ 2 / (2 * a) + 1 / 24 : ℚ) : C7) =
        (r : C7) - 1 / 2 * (B : C7) ^ 2 * (a : C7)⁻¹ + 1 / 24 := by
      push_cast
      ring
    rw [e, map_add, map_sub, map_mul, map_mul, map_pow, map_inv₀]
    exact (F.rr.sub ((rk_half.mul (F.rB.pow 2)).mul rai)).add rk_24th

/-! ## Words of moves -/

/-- **One move.** -/
theorem rf_move [FiniteDimensional ℚ K] {c : Char} {v v' : R6} (hv : mvOf c v = some v')
    {a b d B C r : ℚ} {x y : K} (F : RF a b d B C r x y v) :
    ∃ (a' b' d' B' C' r' : ℚ) (x' y' : K), RF a' b' d' B' C' r' x' y' v' := by
  by_cases hS : c = 'S'
  · rw [mvOf, if_pos hS, mvS, Option.some.injEq] at hv
    subst hv
    exact ⟨d, b, a, C, B, r, y, x, rfacts_swap F⟩
  by_cases hJ : c = 'J'
  · rw [mvOf, if_neg hS, if_pos hJ, mvJ, Option.some.injEq] at hv
    subst hv
    exact ⟨1 - a, -b, 1 - d, 1 / 2 - B, 1 / 2 - C, 1 / 6 - r, x⁻¹, y⁻¹, rfacts_refl F⟩
  by_cases hT : c = 'T'
  · rw [mvOf, if_neg hS, if_neg hJ, if_pos hT, mvT] at hv
    by_cases h0 : v.1 = 0
    · rw [if_pos h0] at hv
      cases hv
    · rw [if_neg h0, Option.some.injEq] at hv
      subst hv
      exact ⟨(a - 1) / a, -b / a, (a * d - b ^ 2) / a, 1 / 2 - B / a, C - b * B / a,
        r - B ^ 2 / (2 * a) + 1 / 24, (1 - x)⁻¹, y, rfacts_t1 F h0⟩
  · rw [mvOf, if_neg hS, if_neg hJ, if_neg hT] at hv
    cases hv

/-- **A word of moves.** -/
theorem rf_word [FiniteDimensional ℚ K] (w : List Char) :
    ∀ (v v' : R6), applyWordL w v = some v' →
      ∀ (a b d B C r : ℚ) (x y : K), RF a b d B C r x y v →
        ∃ (a' b' d' B' C' r' : ℚ) (x' y' : K), RF a' b' d' B' C' r' x' y' v' := by
  induction w with
  | nil =>
    intro v v' h a b d B C r x y F
    simp only [applyWordL, Option.some.injEq] at h
    subst h
    exact ⟨a, b, d, B, C, r, x, y, F⟩
  | cons c w ih =>
    intro v v' h a b d B C r x y F
    obtain ⟨u, hc, h2⟩ : ∃ u, mvOf c v = some u ∧ applyWordL w u = some v' := by
      cases hc : mvOf c v with
      | none => simp [applyWordL, hc] at h
      | some u => exact ⟨u, rfl, by simpa [applyWordL, hc] using h⟩
    obtain ⟨a1, b1, d1, B1, C1, r1, x1, y1, F1⟩ := rf_move hc F
    exact ih u v' h2 a1 b1 d1 B1 C1 r1 x1 y1 F1

end NahmDR.Rep14
