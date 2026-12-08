import NahmDR.CanI1
import NahmDR.CanU3

/-!
# Row E1b.u.int at the 22 covered canonical residues (Section 11)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 11.3(i) at
the canonical residues `(1, b, d)` that reach a regular residue. One move suffices: the
reflection `J` (18 residues) or `T₁` (4 residues, `(b, d) ≡ (2, 4), (3, 2), (4, 2), (5, 4)`)
gives a regular residue with `a = 0`, integral shifts, a scalar integral exactly when `r` is,
and a point of the same field whose four letters are local units. The local-unit row bound at a
regular residue (`Pole14.finrank_le_four_regL`) applies to the moved datum. The moves are those of
`CanU.ucount_J`, `CanU.ucount_T`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.Lemma223

namespace NahmDR.CanU

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- `1/2 - B` is integral with `B`. -/
theorem half_int {B : ℚ} (h : ‖(B : C7)‖ ≤ 1) : ‖((1 / 2 - B : ℚ) : C7)‖ ≤ 1 := by
  have nh : ‖((1 / 2 : ℚ) : C7)‖ = 1 := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, norm_div, norm_one, Val7.norm_two, div_one]
  rw [Rat.cast_sub, sub_eq_add_neg]
  exact FlatExtra.nle_add nh.le (by rw [norm_neg]; exact h)

set_option maxHeartbeats 2000000 in
/-- **The route `J`, integral shifts**: the reflection gives `(0, -b; -b, 1 - d)` at
`(1/x, 1/y)` with shifts `1/2 - B`, `1/2 - C` (integral) and scalar `1/6 - r`, at a regular
residue; the local-unit row bound `Pole14.finrank_le_four_regL` applies to it (same field). -/
theorem finrank_J {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m) (bq dq Bq Cq rq : ℚ)
    (hea : (1 : ℚ) * m = ea) (heb : bq * m = eb) (hed : dq * m = ed) {b0 d0 : ℕ}
    (cb : ‖(bq : C7) - (b0 : C7)‖ < 1) (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hJ : Cen22.regular ((0 : ℕ) : ZMod 7) (((7 - b0) % 7 : ℕ) : ZMod 7)
      (((8 - d0) % 7 : ℕ) : ZMod 7) = true)
    (hJb : (b0 + (7 - b0) % 7) % 7 = 0 % 7) (hJd : (d0 + (8 - d0) % 7) % 7 = 1 % 7)
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hDK : hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧
      ‖emb σ (1 - y)‖ = 1) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have hxi1 : x⁻¹ ≠ 1 := fun h => hx1 (inv_eq_one.mp h)
  have hyi1 : y⁻¹ ≠ 1 := fun h => hy1 (inv_eq_one.mp h)
  have eX : x⁻¹ / (1 - x⁻¹) = -1 - x / (1 - x) := Asm24.refl_point hx0 hx1
  have eY : y⁻¹ / (1 - y⁻¹) = -1 - y / (1 - y) := Asm24.refl_point hy0 hy1
  -- the reflected matrix and its Nahm equations, with the denominator `2m`
  have hm' : Nat.Coprime 7 (2 * m) := Nat.Coprime.mul_right (by decide) hm
  have hea' : (1 - 1 : ℚ) * ((2 * m : ℕ) : ℚ) = ((2 * ((m : ℤ) - ea) : ℤ) : ℚ) := by
    push_cast
    linear_combination (-2 : ℚ) * hea
  have heb' : (-bq) * ((2 * m : ℕ) : ℚ) = ((-(2 * eb) : ℤ) : ℚ) := by
    push_cast
    linear_combination (-2 : ℚ) * heb
  have hed' : (1 - dq) * ((2 * m : ℕ) : ℚ) = ((2 * ((m : ℤ) - ed) : ℤ) : ℚ) := by
    push_cast
    linear_combination (-2 : ℚ) * hed
  have E1' : (1 - x⁻¹) ^ (2 * m) = x⁻¹ ^ (2 * ((m : ℤ) - ea)) * y⁻¹ ^ (-(2 * eb)) :=
    Asm24.nahm_reflect hx0 hy0 E1
  have E2' : (1 - y⁻¹) ^ (2 * m) = x⁻¹ ^ (-(2 * eb)) * y⁻¹ ^ (2 * ((m : ℤ) - ed)) := by
    have E2s : (1 - y) ^ m = y ^ ed * x ^ eb := by
      rw [mul_comm]
      exact E2
    exact (Asm24.nahm_reflect hy0 hx0 E2s).trans (mul_comm _ _)
  -- the casts
  have c1 : ((1 - 1 : ℚ) : K) = 1 - ((1 : ℚ) : K) := by rw [Rat.cast_sub, Rat.cast_one]
  have c2 : ((-bq : ℚ) : K) = -(bq : K) := Rat.cast_neg bq
  have c3 : ((1 - dq : ℚ) : K) = 1 - (dq : K) := by rw [Rat.cast_sub, Rat.cast_one]
  have c4 : ((1 / 2 - Bq : ℚ) : K) = 1 / 2 - (Bq : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c5 : ((1 / 2 - Cq : ℚ) : K) = 1 / 2 - (Cq : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c6 : ((1 / 6 - rq : ℚ) : K) = 1 / 6 - (rq : K) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  -- the coefficients
  have hl1' : lam ((1 - 1 : ℚ) : K) ((-bq : ℚ) : K) ((1 - dq : ℚ) : K) ((1 / 2 - Bq : ℚ) : K)
      ((1 / 2 - Cq : ℚ) : K) (x⁻¹ / (1 - x⁻¹)) (y⁻¹ / (1 - y⁻¹)) 1 = ((1 / 6 - rq : ℚ) : K) := by
    rw [eX, eY, c1, c2, c3, c4, c5, c6, lam_reflect_one, hl1]
  have hl' : ∀ j ∈ [2, 3, 4, 5], lam ((1 - 1 : ℚ) : K) ((-bq : ℚ) : K) ((1 - dq : ℚ) : K)
      ((1 / 2 - Bq : ℚ) : K) ((1 / 2 - Cq : ℚ) : K) (x⁻¹ / (1 - x⁻¹)) (y⁻¹ / (1 - y⁻¹)) j =
      0 := by
    intro j hj
    have hj1 : j ≠ 1 := by
      intro h
      rw [h] at hj
      exact absurd hj (by decide)
    rw [eX, eY, c1, c2, c3, c4, c5, lam_reflect_ne_one hj1, hl j hj, mul_zero]
  -- the residues
  have ca' : ‖((1 - 1 : ℚ) : C7) - ((0 : ℕ) : C7)‖ < 1 := by
    rw [sub_self, Rat.cast_zero, Nat.cast_zero, sub_zero, norm_zero]
    exact zero_lt_one
  have cb' : ‖((-bq : ℚ) : C7) - (((7 - b0) % 7 : ℕ) : C7)‖ < 1 := cg_negq cb hJb
  have cd' : ‖((1 - dq : ℚ) : C7) - (((8 - d0) % 7 : ℕ) : C7)‖ < 1 := cg_oneSub cd hJd
  have hDK' : hessDet ((1 - 1 : ℚ) : K) ((-bq : ℚ) : K) ((1 - dq : ℚ) : K) (x⁻¹ / (1 - x⁻¹))
      (y⁻¹ / (1 - y⁻¹)) ≠ 0 := by
    rw [eX, eY, c1, c2, c3, Asm24.hessDet_reflect]
    exact hDK
  have hB' : ‖((1 / 2 - Bq : ℚ) : C7)‖ ≤ 1 := half_int hB
  have hC' : ‖((1 / 2 - Cq : ℚ) : C7)‖ ≤ 1 := half_int hC
  have hU' : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x⁻¹‖ = 1 ∧ ‖emb σ (1 - x⁻¹)‖ = 1 ∧
      ‖emb σ y⁻¹‖ = 1 ∧ ‖emb σ (1 - y⁻¹)‖ = 1 := by
    intro σ
    obtain ⟨h1, h2, h3, h4⟩ := hU σ
    obtain ⟨i1, i2⟩ := inv_letters hx0 σ h1 h2
    obtain ⟨i3, i4⟩ := inv_letters hy0 σ h3 h4
    exact ⟨i1, i2, i3, i4⟩
  exact Pole14.finrank_le_four_regL hm' (1 - 1) (-bq) (1 - dq) (1 / 2 - Bq) (1 / 2 - Cq)
    (1 / 6 - rq) hea' heb' hed' (a0 := 0) (b0 := (7 - b0) % 7) (d0 := (8 - d0) % 7)
    (by norm_num) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) ca' cb' cd' hJ
    hB' hC' (Asm24.adjoin_inv hgen) hxi1 hyi1 E1' E2' hDK' hl1' hl' hU'

set_option maxHeartbeats 2000000 in
/-- **The route `T₁`, integral shifts** (`a = 1`): `(0, -b; -b, d - b²)` at `(1/(1 - x), y)`
with shifts `1/2 - B`, `C - bB` (integral) and scalar `r - B²/2 + 1/24`, at a regular residue;
the local-unit row bound `Pole14.finrank_le_four_regL` applies to it (same field). -/
theorem finrank_T {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m) (bq dq Bq Cq rq : ℚ)
    (hea : (1 : ℚ) * m = ea) (heb : bq * m = eb) (hed : dq * m = ed) {b0 d0 : ℕ}
    (cb : ‖(bq : C7) - (b0 : C7)‖ < 1) (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hT : Cen22.regular ((0 : ℕ) : ZMod 7) (((7 - b0) % 7 : ℕ) : ZMod 7)
      (((d0 + 6 * (b0 * b0)) % 7 : ℕ) : ZMod 7) = true)
    (hTb : (b0 + (7 - b0) % 7) % 7 = 0 % 7)
    (hTd : ((d0 + 6 * (b0 * b0)) % 7 + b0 * b0) % 7 = d0 % 7)
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hDK : hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧
      ‖emb σ (1 - y)‖ = 1) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  rw [Rat.cast_one] at hDK hl1 hl
  -- the moved point
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hX0 : x / (1 - x) ≠ 0 := div_ne_zero hx0 h1x
  have hpJ : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h1x
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  have e1x : 1 - (1 - x)⁻¹ = -(x * (1 - x)⁻¹) := by linear_combination -hpJ
  have hden : 1 - (1 - x)⁻¹ ≠ 0 := by
    rw [e1x]
    exact neg_ne_zero.mpr (mul_ne_zero hx0 (inv_ne_zero h1x))
  have eX : (1 - x)⁻¹ / (1 - (1 - x)⁻¹) = T1.tX (x / (1 - x)) := by
    have e2 : T1.tX (x / (1 - x)) = -x⁻¹ := by
      rw [T1.tX, inv_div, div_eq_mul_inv]
      linear_combination hxx
    rw [e2, div_eq_iff hden]
    linear_combination (-x⁻¹) * hpJ + (-(1 - x)⁻¹) * hxx
  have hx1' : (1 - x)⁻¹ ≠ 1 := fun h => hx0 (sub_eq_self.mp (inv_eq_one.mp h))
  -- the casts
  have c1 : ((0 : ℚ) : K) = T1.ta (1 : K) := by
    rw [T1.ta, Rat.cast_zero, sub_self, zero_div]
  have c2 : ((-bq : ℚ) : K) = T1.tb (1 : K) (bq : K) := by
    rw [T1.tb, div_one, Rat.cast_neg]
  have c3 : ((dq - bq ^ 2 : ℚ) : K) = T1.td (1 : K) (bq : K) (dq : K) := by
    rw [T1.td, one_mul, div_one, Rat.cast_sub, Rat.cast_pow]
  have c4 : ((1 / 2 - Bq : ℚ) : K) = T1.tB (1 : K) (Bq : K) := by
    rw [T1.tB, div_one, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have c5 : ((Cq - bq * Bq : ℚ) : K) = T1.tC (1 : K) (bq : K) (Bq : K) (Cq : K) := by
    rw [T1.tC, div_one, Rat.cast_sub, Rat.cast_mul]
  have c6 : ((rq - Bq ^ 2 / 2 + 1 / 24 : ℚ) : K) = (rq : K) - (Bq : K) ^ 2 / (2 * 1) + 1 / 24 := by
    first
      | (push_cast; ring)
      | push_cast
  -- the Nahm equations of `T₁`
  have hem : ea = (m : ℤ) := by
    have h : ((ea : ℤ) : ℚ) = ((m : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hα : ‖(ea : C7)‖ = 1 := by
    rw [hem, Int.cast_natCast, C7.norm_natCast_eq_one hm]
  have n2 : ‖(2 : C7)‖ = 1 := by
    have h := C7.norm_natCast_eq_one (N := 2) (by decide)
    rwa [Nat.cast_ofNat] at h
  have hm' : Nat.Coprime 7 (2 * (ea * ea).natAbs * m) := by
    apply Sec16.T163.coprime_of_norm16
    rw [Sec16.T163.cast_mT16C, norm_mul, norm_mul, norm_mul, hα, n2, C7.norm_natCast_eq_one hm]
    norm_num
  obtain ⟨N1, N2⟩ := Sec16.T163.nahm_T h1x hy0 E1 E2
  have haq' : (0 : ℚ) * ((2 * (ea * ea).natAbs * m : ℕ) : ℚ) =
      ((2 * ea * m * (ea - m) : ℤ) : ℚ) := by
    rw [Sec16.T163.cast_mT16Q]
    push_cast
    linear_combination (2 * (ea : ℚ) * (m : ℚ)) * hea
  have hbq' : (-bq) * ((2 * (ea * ea).natAbs * m : ℕ) : ℚ) = ((-(2 * ea * m * eb) : ℤ) : ℚ) := by
    rw [Sec16.T163.cast_mT16Q]
    push_cast
    linear_combination (-2 * (ea : ℚ) * (m : ℚ)) * heb + (2 * bq * (ea : ℚ) * (m : ℚ)) * hea
  have hdq' : (dq - bq ^ 2) * ((2 * (ea * ea).natAbs * m : ℕ) : ℚ) =
      ((2 * ea * (ea * ed - eb ^ 2) : ℤ) : ℚ) := by
    rw [Sec16.T163.cast_mT16Q]
    push_cast
    linear_combination (2 * (ea : ℚ) ^ 2) * hed + (-2 * (ea : ℚ) * (bq * (m : ℚ) + (eb : ℚ))) * heb +
      (2 * (ea : ℚ) * bq ^ 2 * (m : ℚ)) * hea
  -- the coefficients
  have hl1' : lam ((0 : ℚ) : K) ((-bq : ℚ) : K) ((dq - bq ^ 2 : ℚ) : K) ((1 / 2 - Bq : ℚ) : K)
      ((Cq - bq * Bq : ℚ) : K) ((1 - x)⁻¹ / (1 - (1 - x)⁻¹)) (y / (1 - y)) 1 =
      ((rq - Bq ^ 2 / 2 + 1 / 24 : ℚ) : K) := by
    rw [eX, c1, c2, c3, c4, c5, T1.lam_T1_one one_ne_zero hX0 hDK, hl1, c6]
  have hl' : ∀ j ∈ [2, 3, 4, 5], lam ((0 : ℚ) : K) ((-bq : ℚ) : K) ((dq - bq ^ 2 : ℚ) : K)
      ((1 / 2 - Bq : ℚ) : K) ((Cq - bq * Bq : ℚ) : K) ((1 - x)⁻¹ / (1 - (1 - x)⁻¹))
      (y / (1 - y)) j = 0 := by
    intro j hj
    have hj' : 2 ≤ j ∧ j ≤ 5 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      omega
    rw [eX, c1, c2, c3, c4, c5, T1.lam_T1 one_ne_zero hX0 hDK hj'.1 hj'.2, hl j hj]
  -- the residues
  have ib : ‖(bq : C7)‖ ≤ 1 := Cen22.int_of_cong cb
  have ca' : ‖((0 : ℚ) : C7) - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Rat.cast_zero, Nat.cast_zero, sub_zero, norm_zero]
    exact zero_lt_one
  have cb' : ‖((-bq : ℚ) : C7) - (((7 - b0) % 7 : ℕ) : C7)‖ < 1 := cg_negq cb hTb
  have cd' : ‖((dq - bq ^ 2 : ℚ) : C7) - (((d0 + 6 * (b0 * b0)) % 7 : ℕ) : C7)‖ < 1 :=
    cg_subsq cd cb hTd
  have hDK' : hessDet ((0 : ℚ) : K) ((-bq : ℚ) : K) ((dq - bq ^ 2 : ℚ) : K)
      ((1 - x)⁻¹ / (1 - (1 - x)⁻¹)) (y / (1 - y)) ≠ 0 := by
    rw [eX, c1, c2, c3]
    exact T1.hessDet_T1_ne one_ne_zero hX0 hDK
  have hB' : ‖((1 / 2 - Bq : ℚ) : C7)‖ ≤ 1 := half_int hB
  have hC' : ‖((Cq - bq * Bq : ℚ) : C7)‖ ≤ 1 := by
    rw [Rat.cast_sub, Rat.cast_mul, sub_eq_add_neg]
    refine FlatExtra.nle_add hC ?_
    rw [norm_neg, norm_mul]
    nlinarith [norm_nonneg (bq : C7), norm_nonneg (Bq : C7)]
  have hU' : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 - x)⁻¹‖ = 1 ∧
      ‖emb σ (1 - (1 - x)⁻¹)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 := by
    intro σ
    obtain ⟨h1, h2, h3, h4⟩ := hU σ
    refine ⟨?_, ?_, h3, h4⟩
    · rw [map_inv₀, norm_inv, h2, inv_one]
    · rw [e1x, map_neg, norm_neg, map_mul, norm_mul, map_inv₀, norm_inv, h1, h2, inv_one, one_mul]
  exact Pole14.finrank_le_four_regL hm' 0 (-bq) (dq - bq ^ 2) (1 / 2 - Bq) (Cq - bq * Bq)
    (rq - Bq ^ 2 / 2 + 1 / 24) haq' hbq' hdq' (a0 := 0) (b0 := (7 - b0) % 7)
    (d0 := (d0 + 6 * (b0 * b0)) % 7) (by norm_num) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) ca' cb' cd' hT hB' hC' (Sec16.T163.adjoin_t1 hgen) hx1' hy1 N1 N2
    hDK' hl1' hl' hU'

end NahmDR.CanU
