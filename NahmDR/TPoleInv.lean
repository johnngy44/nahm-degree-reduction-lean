import NahmDR.CanT2

/-!
# The inverse chart of the τ-pole rows with `v₇(h) ≥ 0` (Section 11.24)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.24. For
the canonical matrix `(1, b; b, d)` (`b = -h`, `d = τ`) with `‖b‖ ≤ 1 < ‖d‖`, the inverse matrix
`A⁻¹ = (d, -b; -b, 1)/(d - b²)` is integral with residue `diag(1, 0)`, and the move `I` gives a
datum at `(1 - x, 1 - y)` in the same field. This is the construction in the proof of
`CanT.canon_tpole_finrank` (where `‖b‖ = 1` and every place is a unit place), stated once for
`‖b‖ ≤ 1` and for the unit places only:

* `nΔ_eq'`, `ia_close'`, `ib_small'`, `id_small'`, `hD_norm'`: the norms at the inverse residue;
* `InvDatum`: the inverse datum `(a_I, b_I, d_I; B_I, C_I; r_I)` at `(1 - x, 1 - y)`: residues
  `(1, 0, 0)`, Nahm equations with a denominator `2D` prime to `7`, `λ₁ = r_I`,
  `λ₂ = … = λ₅ = 0`, `D_I ≠ 0`, and `D_I` a unit at every embedding where the four letters are
  units;
* `inv_datum`: its existence.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.InvI NahmDR.Asm22 NahmDR.Kap14
  NahmDR.CanT

namespace NahmDR.TPoleInv

/-! ## Norms at the inverse residue -/

theorem nΔ_eq' {bq dq : ℚ} (hbu : ‖(bq : C7)‖ ≤ 1) (hτ : 1 < ‖(dq : C7)‖) :
    ‖((dq - bq ^ 2 : ℚ) : C7)‖ = ‖(dq : C7)‖ := by
  have h : ‖-((bq : C7) ^ 2)‖ < ‖(dq : C7)‖ := by
    rw [norm_neg, norm_pow]
    exact lt_of_le_of_lt (pow_le_one₀ (norm_nonneg _) hbu) hτ
  rw [Rat.cast_sub, Rat.cast_pow, sub_eq_add_neg, FlatExtra.nadd_of_lt h]

theorem small_div' {bq dq : ℚ} (hbu : ‖(bq : C7)‖ ≤ 1) (hτ : 1 < ‖(dq : C7)‖) {u : ℚ}
    (hu : ‖(u : C7)‖ ≤ 1) : ‖((u / (dq - bq ^ 2) : ℚ) : C7)‖ < 1 := by
  have hpos : 0 < ‖(dq : C7)‖ := lt_trans one_pos hτ
  rw [Rat.cast_div, norm_div, nΔ_eq' hbu hτ, div_lt_one hpos]
  linarith

theorem ia_close' {bq dq : ℚ} (hbu : ‖(bq : C7)‖ ≤ 1) (hτ : 1 < ‖(dq : C7)‖)
    (hΔq : dq - bq ^ 2 ≠ 0) : ‖((ia 1 bq dq : ℚ) : C7) - ((1 : ℕ) : C7)‖ < 1 := by
  have eq : ia 1 bq dq - 1 = bq ^ 2 / (dq - bq ^ 2) := by
    unfold ia
    rw [one_mul, div_sub_one hΔq]
    congr 1
    ring
  have e1 : ((1 : ℕ) : C7) = ((1 : ℚ) : C7) := by rw [Nat.cast_one, Rat.cast_one]
  have hb2 : ‖((bq ^ 2 : ℚ) : C7)‖ ≤ 1 := by
    rw [Rat.cast_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hbu
  rw [e1, ← Rat.cast_sub, eq]
  exact small_div' hbu hτ hb2

theorem ib_small' {bq dq : ℚ} (hbu : ‖(bq : C7)‖ ≤ 1) (hτ : 1 < ‖(dq : C7)‖) :
    ‖((ib 1 bq dq : ℚ) : C7) - ((0 : ℕ) : C7)‖ < 1 := by
  have eq : ib 1 bq dq = (-bq) / (dq - bq ^ 2) := by
    unfold ib
    rw [one_mul]
  have hnb : ‖((-bq : ℚ) : C7)‖ ≤ 1 := by
    rw [Rat.cast_neg, norm_neg]
    exact hbu
  rw [Nat.cast_zero, sub_zero, eq]
  exact small_div' hbu hτ hnb

theorem id_small' {bq dq : ℚ} (hbu : ‖(bq : C7)‖ ≤ 1) (hτ : 1 < ‖(dq : C7)‖) :
    ‖((idd 1 bq dq : ℚ) : C7) - ((0 : ℕ) : C7)‖ < 1 := by
  have eq : idd 1 bq dq = 1 / (dq - bq ^ 2) := by
    unfold idd
    rw [one_mul]
  rw [Nat.cast_zero, sub_zero, eq]
  exact small_div' hbu hτ (le_of_eq (by rw [Rat.cast_one, norm_one]))

/-- The determinant of the canonical datum has the pole of `τ`. -/
theorem hD_norm' {bq dq : ℚ} (hbu : ‖(bq : C7)‖ ≤ 1) (hτ : 1 < ‖(dq : C7)‖) {X Y : C7}
    (h1X : ‖1 + X‖ = 1) (hY : ‖Y‖ ≤ 1) :
    ‖hessDet ((1 : ℚ) : C7) (bq : C7) (dq : C7) X Y‖ = ‖(dq : C7)‖ := by
  have e : hessDet ((1 : ℚ) : C7) (bq : C7) (dq : C7) X Y =
      (1 + X) * (dq : C7) + ((1 + X) * Y - (bq : C7) ^ 2) := by
    unfold hessDet
    rw [Rat.cast_one]
    ring
  have h1 : ‖(1 + X) * (dq : C7)‖ = ‖(dq : C7)‖ := by rw [norm_mul, h1X, one_mul]
  have hb2 : ‖(bq : C7) ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hbu
  have h2 : ‖(1 + X) * Y - (bq : C7) ^ 2‖ ≤ 1 := by
    refine Eis14.nle_sub' ?_ hb2
    rw [norm_mul, h1X, one_mul]
    exact hY
  have h3 : ‖(1 + X) * Y - (bq : C7) ^ 2‖ < ‖(1 + X) * (dq : C7)‖ := by
    rw [h1]
    linarith
  rw [e, FlatExtra.nadd_of_lt h3, h1]

/-! ## The inverse datum -/

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **The inverse datum** at `(1 - x, 1 - y)`. -/
structure InvDatum (K : Type*) [Field K] [CharZero K] (x y : K) (aI bI dI BI CI rI : ℚ)
    (D : ℕ) (αI βI δI : ℤ) : Prop where
  ca : ‖(aI : C7) - ((1 : ℕ) : C7)‖ < 1
  cb : ‖(bI : C7) - ((0 : ℕ) : C7)‖ < 1
  cd : ‖(dI : C7) - ((0 : ℕ) : C7)‖ < 1
  hm : Nat.Coprime 7 (2 * D)
  ha : aI * ((2 * D : ℕ) : ℚ) = ((2 * αI : ℤ) : ℚ)
  hb : bI * ((2 * D : ℕ) : ℚ) = ((2 * βI : ℤ) : ℚ)
  hd : dI * ((2 * D : ℕ) : ℚ) = ((2 * δI : ℤ) : ℚ)
  E1 : (1 - (1 - x)) ^ (2 * D) = (1 - x) ^ (2 * αI) * (1 - y) ^ (2 * βI)
  E2 : (1 - (1 - y)) ^ (2 * D) = (1 - x) ^ (2 * βI) * (1 - y) ^ (2 * δI)
  hl1 : lam (aI : K) (bI : K) (dI : K) (BI : K) (CI : K) ((1 - x) / (1 - (1 - x)))
    ((1 - y) / (1 - (1 - y))) 1 = (rI : K)
  hl : ∀ j ∈ [2, 3, 4, 5], lam (aI : K) (bI : K) (dI : K) (BI : K) (CI : K)
    ((1 - x) / (1 - (1 - x))) ((1 - y) / (1 - (1 - y))) j = 0
  hD0 : hessDet (aI : K) (bI : K) (dI : K) ((1 - x) / (1 - (1 - x)))
    ((1 - y) / (1 - (1 - y))) ≠ 0
  hDu : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 → ‖emb σ (1 - x)‖ = 1 →
    ‖emb σ y‖ = 1 → ‖emb σ (1 - y)‖ = 1 → ‖emb σ (hessDet (aI : K) (bI : K) (dI : K)
    ((1 - x) / (1 - (1 - x))) ((1 - y) / (1 - (1 - y))))‖ = 1

set_option maxHeartbeats 1000000 in
/-- **The move `I`** for the canonical matrix `(1, b; b, d)` with `‖b‖ ≤ 1 < ‖d‖`: the inverse
datum exists. `E1`, `E2` are the Nahm equations with any nonzero denominator `m`. -/
theorem inv_datum {m : ℕ} {ea eb ed : ℤ} (hm0 : m ≠ 0) (bq dq Bq Cq rq : ℚ)
    (hea : (1 : ℚ) * m = ea) (heb : bq * m = eb) (hed : dq * m = ed)
    (hbu : ‖(bq : C7)‖ ≤ 1) (hτ : 1 < ‖(dq : C7)‖) {x y : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb)
    (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hDK : hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (ρ : K →+* ℝ) :
    ∃ (aI bI dI BI CI rI : ℚ) (D : ℕ) (αI βI δI : ℤ),
      aI = ia 1 bq dq ∧ bI = ib 1 bq dq ∧ dI = idd 1 bq dq ∧ BI = iB 1 bq dq Bq Cq ∧
      CI = iC 1 bq dq Bq Cq ∧
      rI = 1 / 12 + (dq * Bq ^ 2 - 2 * bq * Bq * Cq + 1 * Cq ^ 2) / (2 * (1 * dq - bq ^ 2)) -
        rq ∧
      InvDatum K x y aI bI dI BI CI rI D αI βI δI := by
  classical
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hX0 : x / (1 - x) ≠ 0 := div_ne_zero hx0 h1x
  have hY0 : y / (1 - y) ≠ 0 := div_ne_zero hy0 h1y
  have nΔ := nΔ_eq' hbu hτ
  have hdpos : 0 < ‖(dq : C7)‖ := lt_trans one_pos hτ
  have hΔq : dq - bq ^ 2 ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, norm_zero] at nΔ
    linarith
  have hc : (dq - bq ^ 2) * (dq - bq ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hΔq
  have ha1 : ((1 : ℚ) : K) ≠ 0 := by
    rw [Rat.cast_one]
    exact one_ne_zero
  have hΔK : ((1 : ℚ) : K) * (dq : K) - (bq : K) ^ 2 ≠ 0 := by
    have e : ((1 : ℚ) : K) * (dq : K) - (bq : K) ^ 2 = ((dq - bq ^ 2 : ℚ) : K) := by
      push_cast
      ring
    rw [e]
    exact_mod_cast hΔq
  -- the data of the inverse chart
  obtain ⟨aI, haI⟩ : ∃ q : ℚ, q = ia 1 bq dq := ⟨_, rfl⟩
  obtain ⟨bI, hbI⟩ : ∃ q : ℚ, q = ib 1 bq dq := ⟨_, rfl⟩
  obtain ⟨dI, hdI⟩ : ∃ q : ℚ, q = idd 1 bq dq := ⟨_, rfl⟩
  obtain ⟨BI, hBI⟩ : ∃ q : ℚ, q = iB 1 bq dq Bq Cq := ⟨_, rfl⟩
  obtain ⟨CI, hCI⟩ : ∃ q : ℚ, q = iC 1 bq dq Bq Cq := ⟨_, rfl⟩
  obtain ⟨rI, hrI⟩ : ∃ q : ℚ,
      q = 1 / 12 + (dq * Bq ^ 2 - 2 * bq * Bq * Cq + 1 * Cq ^ 2) / (2 * (1 * dq - bq ^ 2)) - rq :=
    ⟨_, rfl⟩
  have caI : ((aI : ℚ) : K) = ia ((1 : ℚ) : K) (bq : K) (dq : K) := by
    rw [haI]
    unfold ia
    first
      | (push_cast; ring)
      | push_cast
  have cbI : ((bI : ℚ) : K) = ib ((1 : ℚ) : K) (bq : K) (dq : K) := by
    rw [hbI]
    unfold ib
    first
      | (push_cast; ring)
      | push_cast
  have cdI : ((dI : ℚ) : K) = idd ((1 : ℚ) : K) (bq : K) (dq : K) := by
    rw [hdI]
    unfold idd
    first
      | (push_cast; ring)
      | push_cast
  have cBI : ((BI : ℚ) : K) = iB ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) := by
    rw [hBI]
    unfold iB
    first
      | (push_cast; ring)
      | push_cast
  have cCI : ((CI : ℚ) : K) = iC ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) := by
    rw [hCI]
    unfold iC
    first
      | (push_cast; ring)
      | push_cast
  have crI : ((rI : ℚ) : K) = 1 / 12 + ((dq : K) * (Bq : K) ^ 2 - 2 * (bq : K) * (Bq : K) * (Cq : K) +
      ((1 : ℚ) : K) * (Cq : K) ^ 2) / (2 * (((1 : ℚ) : K) * (dq : K) - (bq : K) ^ 2)) - (rq : K) := by
    rw [hrI]
    first
      | (push_cast; ring)
      | push_cast
  -- the coefficients and the determinant at `(1 - x, 1 - y)`
  have hl1' : lam (aI : K) (bI : K) (dI : K) (BI : K) (CI : K) ((1 - x) / (1 - (1 - x)))
      ((1 - y) / (1 - (1 - y))) 1 = (rI : K) := by
    rw [inv_point, inv_point, caI, cbI, cdI, cBI, cCI, lam_I_one ha1 hΔK hX0 hY0 hDK, hl1, crI]
  have hl' : ∀ j ∈ [2, 3, 4, 5], lam (aI : K) (bI : K) (dI : K) (BI : K) (CI : K)
      ((1 - x) / (1 - (1 - x))) ((1 - y) / (1 - (1 - y))) j = 0 := by
    intro j hj
    have hj' : 2 ≤ j ∧ j ≤ 5 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      omega
    rw [inv_point, inv_point, caI, cbI, cdI, cBI, cCI, lam_I ha1 hΔK hX0 hY0 hDK hj'.1 hj'.2,
      hl j hj, mul_zero]
  have hD0' : hessDet (aI : K) (bI : K) (dI : K) ((1 - x) / (1 - (1 - x)))
      ((1 - y) / (1 - (1 - y))) ≠ 0 := by
    rw [inv_point, inv_point, caI, cbI, cdI, hessDet_I hΔK hX0 hY0]
    exact div_ne_zero hDK (mul_ne_zero (mul_ne_zero hΔK hX0) hY0)
  have hDu' : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 → ‖emb σ (1 - x)‖ = 1 →
      ‖emb σ y‖ = 1 → ‖emb σ (1 - y)‖ = 1 → ‖emb σ (hessDet (aI : K) (bI : K) (dI : K)
      ((1 - x) / (1 - (1 - x))) ((1 - y) / (1 - (1 - y))))‖ = 1 := by
    intro σ u1 u2 u3 u4
    have P := Thm221.pt_of 1 bq dq Bq Cq rq hx1 hy1 E1 E2 hDK hl1 hl σ ⟨u1, u2, u3, u4⟩
    have eD : emb σ (hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y))) =
        hessDet ((1 : ℚ) : C7) (bq : C7) (dq : C7) (emb σ (x / (1 - x)))
          (emb σ (y / (1 - y))) := by
      rw [map_hessDet (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ)]
    have eΔ : emb σ (((1 : ℚ) : K) * (dq : K) - (bq : K) ^ 2) = ((dq - bq ^ 2 : ℚ) : C7) := by
      rw [map_sub, map_mul, map_pow, map_ratCast (emb σ), map_ratCast (emb σ),
        map_ratCast (emb σ)]
      first
        | (push_cast; ring)
        | push_cast
    rw [inv_point, inv_point, caI, cbI, cdI, hessDet_I hΔK hX0 hY0, map_div₀, map_mul, map_mul,
      norm_div, norm_mul, norm_mul, P.uX, P.uY, mul_one, mul_one, eD, eΔ, nΔ,
      hD_norm' hbu hτ P.uX1 P.uY.le]
    exact div_self (ne_of_gt hdpos)
  -- residues and the denominator of the inverse matrix
  have caI' := ia_close' hbu hτ hΔq
  have cbI' := ib_small' hbu hτ
  have cdI' := id_small' hbu hτ
  rw [← haI] at caI'
  rw [← hbI] at cbI'
  rw [← hdI] at cdI'
  have iaI : ‖(aI : C7)‖ ≤ 1 := Cen22.int_of_cong caI'
  have ibI : ‖(bI : C7)‖ ≤ 1 := Cen22.int_of_cong cbI'
  have idI : ‖(dI : C7)‖ ≤ 1 := Cen22.int_of_cong cdI'
  obtain ⟨D, hD7, hD0, αI, βI, δI, hαq, hβq, hδq⟩ : ∃ D : ℕ, Nat.Coprime 7 D ∧ D ≠ 0 ∧
      ∃ αI βI δI : ℤ, aI * D = αI ∧ bI * D = βI ∧ dI * D = δI := by
    refine ⟨aI.den * bI.den * dI.den, ?_, ?_, aI.num * bI.den * dI.den,
      bI.num * aI.den * dI.den, dI.num * aI.den * bI.den, ?_, ?_, ?_⟩
    · exact Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (SemTr14.coprime_den_of_norm_le iaI) (SemTr14.coprime_den_of_norm_le ibI))
        (SemTr14.coprime_den_of_norm_le idI)
    · exact Nat.mul_ne_zero (Nat.mul_ne_zero aI.den_nz bI.den_nz) dI.den_nz
    · push_cast
      rw [← Rat.mul_den_eq_num aI]
      ring
    · push_cast
      rw [← Rat.mul_den_eq_num bI]
      ring
    · push_cast
      rw [← Rat.mul_den_eq_num dI]
      ring
  -- the Nahm equations of the inverse matrix
  have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hN : ea * ed - eb ^ 2 ≠ 0 := by
    intro h0
    have h : ((ea : ℚ) * ed - (eb : ℚ) ^ 2) = 0 := by exact_mod_cast h0
    rw [← hea, ← heb, ← hed] at h
    have h2 : (m : ℚ) ^ 2 * (dq - bq ^ 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hmq ((pow_eq_zero_iff two_ne_zero).mp h3)
    · exact hΔq h3
  have hα : (ea * ed - eb ^ 2) * αI = (m : ℤ) * ed * D := by
    have h : ((ea : ℚ) * ed - (eb : ℚ) ^ 2) * (αI : ℚ) = (m : ℚ) * ed * (D : ℚ) := by
      rw [← hαq, ← hea, ← heb, ← hed, haI]
      unfold ia
      linear_combination ((m : ℚ) ^ 2 * dq * (D : ℚ)) * hc
    exact_mod_cast h
  have hβ : (ea * ed - eb ^ 2) * βI = (m : ℤ) * -eb * D := by
    have h : ((ea : ℚ) * ed - (eb : ℚ) ^ 2) * (βI : ℚ) = (m : ℚ) * -(eb : ℚ) * (D : ℚ) := by
      rw [← hβq, ← hea, ← heb, ← hed, hbI]
      unfold ib
      linear_combination (-((m : ℚ) ^ 2) * bq * (D : ℚ)) * hc
    exact_mod_cast h
  have hδ : (ea * ed - eb ^ 2) * δI = (m : ℤ) * ea * D := by
    have h : ((ea : ℚ) * ed - (eb : ℚ) ^ 2) * (δI : ℚ) = (m : ℚ) * ea * (D : ℚ) := by
      rw [← hδq, ← hea, ← heb, ← hed, hdI]
      unfold idd
      linear_combination ((m : ℚ) ^ 2 * (D : ℚ)) * hc
    exact_mod_cast h
  obtain ⟨E1', E2'⟩ := nahm_I ρ hx0 hy0 h1x h1y E1 E2 hN hα hβ hδ
  have hm' : Nat.Coprime 7 (2 * D) := Nat.Coprime.mul_right (by decide) hD7
  have haI' : aI * ((2 * D : ℕ) : ℚ) = ((2 * αI : ℤ) : ℚ) := by
    push_cast
    linear_combination 2 * hαq
  have hbI' : bI * ((2 * D : ℕ) : ℚ) = ((2 * βI : ℤ) : ℚ) := by
    push_cast
    linear_combination 2 * hβq
  have hdI' : dI * ((2 * D : ℕ) : ℚ) = ((2 * δI : ℤ) : ℚ) := by
    push_cast
    linear_combination 2 * hδq
  exact ⟨aI, bI, dI, BI, CI, rI, D, αI, βI, δI, haI, hbI, hdI, hBI, hCI, hrI,
    ⟨caI', cbI', cdI', hm', haI', hbI', hdI', E1', E2', hl1', hl', hD0', hDu'⟩⟩

end NahmDR.TPoleInv
