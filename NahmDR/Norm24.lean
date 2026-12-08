import NahmDR.Asm24

/-!
# Section 24: the normalization of a matrix `A ≡ A₀`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24:
`A = A₀ + 7^k (a_k, b_k; b_k, d_k)` with a deformation that is primitive modulo `7`. For a
rational matrix `(a, b; b, d)` with `a ≡ 0`, `b ≡ 1`, `d ≡ 0` at `7` and `A ≠ A₀`:

* `rat_norm_pow`: a nonzero rational of norm less than one has norm `7^{-(k+1)}`;
* `scale_tab` (one compiled check): every nonzero vector of `𝔽₇³` is a unit multiple of one of
  the `57` directions;
* `normalize`: `a = tp`, `b = 1 + tq`, `d = tg` with rational `t, p, q, g`,
  `‖t‖ = 7^{-(k+1)}` and `(p, q, g) ≡ (α, β, γ)`, one of the `57` directions. Here `t = wλ`
  for an entry `w` of `(a, b − 1, d)` of the largest norm and an integer `1 ≤ λ ≤ 6`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.BP

namespace NahmDR.Asm24

/-- Every nonzero vector of `𝔽₇³` is `λ` times one of the `57` directions, `1 ≤ λ ≤ 6`. -/
theorem scale_tab : ∀ a ∈ List.range 7, ∀ b ∈ List.range 7, ∀ g ∈ List.range 7,
    ¬ (a = 0 ∧ b = 0 ∧ g = 0) →
    ∃ l ∈ [1, 2, 3, 4, 5, 6], ∃ d ∈ Ent24.dirs57,
      l % 7 ≠ 0 ∧ (l * d.1) % 7 = a ∧ (l * d.2.1) % 7 = b ∧ (l * d.2.2) % 7 = g := by
  native_decide

/-- Congruent natural numbers. -/
theorem cong_of_mod {a b : ℕ} (h : a % 7 = b % 7) : ‖(a : C7) - (b : C7)‖ < 1 := by
  have h0 : (a + 6 * b) % 7 = 0 := by omega
  have n4 : ‖((a + 6 * b : ℕ) : C7)‖ < 1 :=
    lt_of_le_of_lt (FlatExtra.norm_nat_dvd7 (Nat.dvd_of_mod_eq_zero h0)) (by norm_num)
  have t5 : ‖7 * (b : C7)‖ < 1 :=
    lt_of_le_of_lt (FlatExtra.norm_seven_mul_le _ (FlatExtra.norm_nat_le b)) (by norm_num)
  have e : (a : C7) - (b : C7) = ((a + 6 * b : ℕ) : C7) - 7 * (b : C7) := by
    push_cast
    ring
  rw [e]
  exact slt_sub n4 t5

/-- The residue of `p/λ`, for `p ≡ a₀` and `λα ≡ a₀`. -/
theorem scaled_res {p : C7} {l a0 α : ℕ} (ul : ‖(l : C7)‖ = 1) (hp : ‖p - (a0 : C7)‖ < 1)
    (h : (l * α) % 7 = a0 % 7) : ‖p / (l : C7) - (α : C7)‖ < 1 := by
  have hl0 : (l : C7) ≠ 0 := Val7.ne_zero_of_unit ul
  have e : p / (l : C7) - (α : C7) = (p - (l : C7) * (α : C7)) / (l : C7) := by
    rw [sub_div, mul_div_cancel_left₀ _ hl0]
  have e2 : p - (l : C7) * (α : C7) = (p - (a0 : C7)) - (((l * α : ℕ) : C7) - (a0 : C7)) := by
    push_cast
    ring
  rw [e, norm_div_unit _ ul, e2]
  exact slt_sub hp (cong_of_mod h)

/-- A nonzero rational number of norm less than one has norm `7^{-(k+1)}`. -/
theorem rat_norm_pow {w : ℚ} (hw : w ≠ 0) (h : ‖(w : C7)‖ < 1) :
    ∃ k : ℕ, ‖(w : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1) := by
  have hw0 : (w : C7) ≠ 0 := Val7.rat_ne_zero hw
  obtain ⟨n, hn⟩ := Val7.val_rat hw
  have hpos : 0 < Val7.val (w : C7) := (Val7.val_pos hw0).mpr h
  rw [hn] at hpos
  have hn0 : 0 < n := Int.cast_pos.mp hpos
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = n - 1 := ⟨(n - 1).toNat, Int.toNat_of_nonneg (by omega)⟩
  have h1 : n = (k : ℤ) + 1 := by omega
  have hnk : (n : ℝ) = (k : ℝ) + 1 := by exact_mod_cast h1
  refine ⟨k, ?_⟩
  have hv : Val7.val (w : C7) = Val7.val ((7 : C7) ^ (k + 1)) := by
    rw [hn, Val7.val_pow, Val7.val_seven, hnk, mul_one, Nat.cast_add, Nat.cast_one]
  rw [Val7.norm_eq_of_val_eq hw0 (pow_ne_zero _ Val7.seven_ne_zero) hv, norm_pow,
    Frob24.norm_seven]

/-- An entry of the largest norm. -/
theorem exists_max (a c d : ℚ) : ∃ w : ℚ, (w = a ∨ w = c ∨ w = d) ∧
    ‖(a : C7)‖ ≤ ‖(w : C7)‖ ∧ ‖(c : C7)‖ ≤ ‖(w : C7)‖ ∧ ‖(d : C7)‖ ≤ ‖(w : C7)‖ := by
  rcases le_total ‖(c : C7)‖ ‖(a : C7)‖ with h1 | h1
  · rcases le_total ‖(d : C7)‖ ‖(a : C7)‖ with h2 | h2
    · exact ⟨a, Or.inl rfl, le_rfl, h1, h2⟩
    · exact ⟨d, Or.inr (Or.inr rfl), h2, h1.trans h2, le_rfl⟩
  · rcases le_total ‖(d : C7)‖ ‖(c : C7)‖ with h2 | h2
    · exact ⟨c, Or.inr (Or.inl rfl), h1, le_rfl, h2⟩
    · exact ⟨d, Or.inr (Or.inr rfl), h1.trans h2, h2, le_rfl⟩

/-- The quotient by the entry of the largest norm is integral. -/
theorem quot_int {a w : ℚ} (hw : w ≠ 0) (h : ‖(a : C7)‖ ≤ ‖(w : C7)‖) :
    ‖((a / w : ℚ) : C7)‖ ≤ 1 := by
  have hw0 : (w : C7) ≠ 0 := Val7.rat_ne_zero hw
  have hwp : 0 < ‖(w : C7)‖ := norm_pos_iff.mpr hw0
  rw [Rat.cast_div, norm_div]
  exact (div_le_one hwp).mpr h

/-- If the residue of `a/w` is zero, then `‖a‖ < ‖w‖`. -/
theorem lt_of_res_zero {a w : ℚ} (hw : w ≠ 0)
    (h : ‖((a / w : ℚ) : C7) - ((0 : ℕ) : C7)‖ < 1) : ‖(a : C7)‖ < ‖(w : C7)‖ := by
  have hw0 : (w : C7) ≠ 0 := Val7.rat_ne_zero hw
  have hwp : 0 < ‖(w : C7)‖ := norm_pos_iff.mpr hw0
  rw [Nat.cast_zero, sub_zero, Rat.cast_div, norm_div, div_lt_one hwp] at h
  exact h

/-- `a = (wλ)(a/w/λ)`. -/
theorem scale_back {a w l : ℚ} (hw : w ≠ 0) (hl : l ≠ 0) : a = w * l * (a / w / l) := by
  have h : w * l ≠ 0 := mul_ne_zero hw hl
  rw [div_div, mul_comm, div_mul_cancel₀ a h]

set_option maxHeartbeats 1000000 in
/-- **The chart of a matrix `A ≡ A₀`, `A ≠ A₀`.** -/
theorem normalize {aq bq dq : ℚ} (na : ‖(aq : C7)‖ < 1) (nb : ‖(bq : C7) - 1‖ < 1)
    (nd : ‖(dq : C7)‖ < 1) (hne : ¬ (aq = 0 ∧ bq = 1 ∧ dq = 0)) :
    ∃ (tq pq qq gq : ℚ) (k α β γ : ℕ), aq = tq * pq ∧ bq = 1 + tq * qq ∧ dq = tq * gq ∧
      (α, β, γ) ∈ Ent24.dirs57 ∧ ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1) ∧
      ‖(pq : C7) - (α : C7)‖ < 1 ∧ ‖(qq : C7) - (β : C7)‖ < 1 ∧
      ‖(gq : C7) - (γ : C7)‖ < 1 := by
  obtain ⟨cq, hcq⟩ : ∃ cq : ℚ, cq = bq - 1 := ⟨_, rfl⟩
  have nc : ‖(cq : C7)‖ < 1 := by
    rw [hcq, Rat.cast_sub, Rat.cast_one]
    exact nb
  obtain ⟨w, hwm, ha, hc, hd⟩ := exists_max aq cq dq
  -- `w ≠ 0`
  have hw : w ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, norm_zero] at ha hc hd
    have ea : aq = 0 := Rat.cast_eq_zero.mp (norm_le_zero_iff.mp ha)
    have ec : cq = 0 := Rat.cast_eq_zero.mp (norm_le_zero_iff.mp hc)
    have ed : dq = 0 := Rat.cast_eq_zero.mp (norm_le_zero_iff.mp hd)
    refine hne ⟨ea, ?_, ed⟩
    rw [hcq] at ec
    linear_combination ec
  have hw1 : ‖(w : C7)‖ < 1 := by
    rcases hwm with h | h | h
    · rw [h]
      exact na
    · rw [h]
      exact nc
    · rw [h]
      exact nd
  obtain ⟨k, hk⟩ := rat_norm_pow hw hw1
  -- the residues of the quotients
  obtain ⟨a0, ha0, ra⟩ := UCap.exists_res (quot_int hw ha)
  obtain ⟨c0, hc0, rc⟩ := UCap.exists_res (quot_int hw hc)
  obtain ⟨d0, hd0, rd⟩ := UCap.exists_res (quot_int hw hd)
  have hres : ¬ (a0 = 0 ∧ c0 = 0 ∧ d0 = 0) := by
    rintro ⟨rfl, rfl, rfl⟩
    have la := lt_of_res_zero hw ra
    have lc := lt_of_res_zero hw rc
    have ld := lt_of_res_zero hw rd
    rcases hwm with h | h | h
    · rw [h] at la
      exact lt_irrefl _ la
    · rw [h] at lc
      exact lt_irrefl _ lc
    · rw [h] at ld
      exact lt_irrefl _ ld
  -- the direction
  obtain ⟨l, -, d, hdm, hl7, e1, e2, e3⟩ := scale_tab a0 (List.mem_range.mpr ha0) c0
    (List.mem_range.mpr hc0) d0 (List.mem_range.mpr hd0) hres
  obtain ⟨α, β, γ⟩ := d
  have f1 : (l * α) % 7 = a0 % 7 := by
    have h : (l * α) % 7 = a0 := e1
    rw [h, Nat.mod_eq_of_lt ha0]
  have f2 : (l * β) % 7 = c0 % 7 := by
    have h : (l * β) % 7 = c0 := e2
    rw [h, Nat.mod_eq_of_lt hc0]
  have f3 : (l * γ) % 7 = d0 % 7 := by
    have h : (l * γ) % 7 = d0 := e3
    rw [h, Nat.mod_eq_of_lt hd0]
  have ul : ‖(l : C7)‖ = 1 := Ent24.unit_nat hl7
  have hlQ : (l : ℚ) ≠ 0 := by
    intro h
    have h' : l = 0 := by exact_mod_cast h
    rw [h'] at hl7
    exact hl7 rfl
  have cast_q : ∀ r : ℚ, ((r / l : ℚ) : C7) = (r : C7) / (l : C7) := fun r => by
    rw [Rat.cast_div, Rat.cast_natCast]
  refine ⟨w * l, aq / w / l, cq / w / l, dq / w / l, k, α, β, γ, ?_, ?_, ?_, hdm, ?_, ?_, ?_, ?_⟩
  · exact scale_back hw hlQ
  · have h := scale_back (a := cq) hw hlQ
    rw [← h, hcq]
    ring
  · exact scale_back hw hlQ
  · rw [Rat.cast_mul, Rat.cast_natCast, norm_mul, ul, mul_one]
    exact hk
  · rw [cast_q]
    exact scaled_res ul ra f1
  · rw [cast_q]
    exact scaled_res ul rc f2
  · rw [cast_q]
    exact scaled_res ul rd f3

end NahmDR.Asm24
