import NahmDR.CanT1
import NahmDR.CanTC
import NahmDR.DUZ
import NahmDR.Lemma238
import NahmDR.CanU3
import NahmDR.R3

/-!
# Row E1b.u.tpole: a pole of `τ` with `v₇(h) = 0` (Section 11.23)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.23: for the
canonical matrix `(1, -h; -h, τ)` (`b = -h`, `d = τ`) with `h` a seven-unit and a pole of `τ`, the
inverse matrix `A⁻¹ = (τ, h; h, 1)/(τ - h²)` is integral with residue `diag(1, 0)`. The four
letters are local units (Proposition 11.1), so the move `I` (`InvI`, `CanT.nahm_I`) gives a datum
at `(1 - x, 1 - y)`, in the same field, whose determinant `D(A)/((τ - h²)XY)` is a unit at every
place (`D(A)` has the pole of `τ`). With `J, K_sh, R` the transformed shifts and scalar:

* `J, K_sh, R` integral: the census at `(1, 0, 0)` on the equations stripped of their factors `D`
  (`matz100`, `DUZ.kf_censusz`) and Theorem 16.3 on its 15 curve fibres;
* `J, K_sh` integral, `R` a pole: `Ψ₁ = R D³` is impossible at a determinant-unit place;
* a pole of `J` or `K_sh`: Lemma 23.8 at `(1, 0, 0) ∈ M` (at most one determinant-unit place);
  its global hypotheses hold at the real point (`CanU.exact_noneC` for the dual-sum curve).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.InvI NahmDR.Asm22 NahmDR.Kap14

namespace NahmDR.CanT

/-! ## Norms at the inverse residue -/

theorem nΔ_eq {bq dq : ℚ} (hbu : ‖(bq : C7)‖ = 1) (hτ : 1 < ‖(dq : C7)‖) :
    ‖((dq - bq ^ 2 : ℚ) : C7)‖ = ‖(dq : C7)‖ := by
  have h : ‖-((bq : C7) ^ 2)‖ < ‖(dq : C7)‖ := by
    rw [norm_neg, norm_pow, hbu, one_pow]
    exact hτ
  rw [Rat.cast_sub, Rat.cast_pow, sub_eq_add_neg, FlatExtra.nadd_of_lt h]

theorem small_div {bq dq : ℚ} (hbu : ‖(bq : C7)‖ = 1) (hτ : 1 < ‖(dq : C7)‖) {u : ℚ}
    (hu : ‖(u : C7)‖ ≤ 1) : ‖((u / (dq - bq ^ 2) : ℚ) : C7)‖ < 1 := by
  have hpos : 0 < ‖(dq : C7)‖ := lt_trans one_pos hτ
  rw [Rat.cast_div, norm_div, nΔ_eq hbu hτ, div_lt_one hpos]
  linarith

theorem ia_close {bq dq : ℚ} (hbu : ‖(bq : C7)‖ = 1) (hτ : 1 < ‖(dq : C7)‖)
    (hΔq : dq - bq ^ 2 ≠ 0) : ‖((ia 1 bq dq : ℚ) : C7) - ((1 : ℕ) : C7)‖ < 1 := by
  have eq : ia 1 bq dq - 1 = bq ^ 2 / (dq - bq ^ 2) := by
    unfold ia
    rw [one_mul, div_sub_one hΔq]
    congr 1
    ring
  have e1 : ((1 : ℕ) : C7) = ((1 : ℚ) : C7) := by rw [Nat.cast_one, Rat.cast_one]
  rw [e1, ← Rat.cast_sub, eq]
  exact small_div hbu hτ (le_of_eq (by rw [Rat.cast_pow, norm_pow, hbu, one_pow]))

theorem ib_small {bq dq : ℚ} (hbu : ‖(bq : C7)‖ = 1) (hτ : 1 < ‖(dq : C7)‖) :
    ‖((ib 1 bq dq : ℚ) : C7) - ((0 : ℕ) : C7)‖ < 1 := by
  have eq : ib 1 bq dq = (-bq) / (dq - bq ^ 2) := by
    unfold ib
    rw [one_mul]
  rw [Nat.cast_zero, sub_zero, eq]
  exact small_div hbu hτ (le_of_eq (by rw [Rat.cast_neg, norm_neg, hbu]))

theorem id_small {bq dq : ℚ} (hbu : ‖(bq : C7)‖ = 1) (hτ : 1 < ‖(dq : C7)‖) :
    ‖((idd 1 bq dq : ℚ) : C7) - ((0 : ℕ) : C7)‖ < 1 := by
  have eq : idd 1 bq dq = 1 / (dq - bq ^ 2) := by
    unfold idd
    rw [one_mul]
  rw [Nat.cast_zero, sub_zero, eq]
  exact small_div hbu hτ (le_of_eq (by rw [Rat.cast_one, norm_one]))

/-- The determinant of the canonical datum has the pole of `τ`. -/
theorem hD_norm {bq dq : ℚ} (hbu : ‖(bq : C7)‖ = 1) (hτ : 1 < ‖(dq : C7)‖) {X Y : C7}
    (h1X : ‖1 + X‖ = 1) (hY : ‖Y‖ ≤ 1) :
    ‖hessDet ((1 : ℚ) : C7) (bq : C7) (dq : C7) X Y‖ = ‖(dq : C7)‖ := by
  have e : hessDet ((1 : ℚ) : C7) (bq : C7) (dq : C7) X Y =
      (1 + X) * (dq : C7) + ((1 + X) * Y - (bq : C7) ^ 2) := by
    unfold hessDet
    rw [Rat.cast_one]
    ring
  have h1 : ‖(1 + X) * (dq : C7)‖ = ‖(dq : C7)‖ := by rw [norm_mul, h1X, one_mul]
  have h2 : ‖(1 + X) * Y - (bq : C7) ^ 2‖ ≤ 1 := by
    refine Eis14.nle_sub' ?_ ?_
    · rw [norm_mul, h1X, one_mul]
      exact hY
    · exact le_of_eq (by rw [norm_pow, hbu, one_pow])
  have h3 : ‖(1 + X) * Y - (bq : C7) ^ 2‖ < ‖(1 + X) * (dq : C7)‖ := by
    rw [h1]
    linarith
  rw [e, FlatExtra.nadd_of_lt h3, h1]

/-! ## The field -/

variable {K : Type*} [Field K] [CharZero K]

/-- `ℚ(1 - x, 1 - y) = ℚ(x, y)`. -/
theorem adjoin_one_sub {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤) :
    Algebra.adjoin ℚ {1 - x, 1 - y} = ⊤ := by
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra ℚ K, A = Algebra.adjoin ℚ {1 - x, 1 - y} := ⟨_, rfl⟩
  rw [← hA]
  have hxs : 1 - x ∈ A := by
    rw [hA]
    exact Algebra.subset_adjoin (Set.mem_insert _ _)
  have hys : 1 - y ∈ A := by
    rw [hA]
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have key : ∀ z : K, 1 - z ∈ A → z ∈ A := by
    intro z hmem
    have h2 : 1 - (1 - z) ∈ A := sub_mem (one_mem A) hmem
    rwa [sub_sub_cancel] at h2
  rw [eq_top_iff, ← hgen]
  refine Algebra.adjoin_le ?_
  intro z hz
  rcases Set.mem_insert_iff.mp hz with h | h
  · rw [h]
    exact key x hxs
  · rw [Set.mem_singleton_iff.mp h]
    exact key y hys

variable [FiniteDimensional ℚ K]

/-! ## The row -/

set_option maxHeartbeats 8000000 in
/-- **Row `E1b.u.tpole`** (Section 11.23). `K = ℚ(x, y)`, `(x, y)` a point of the Nahm equations of
the canonical matrix `(1, b; b, d)` (`b = -h` a seven-unit, `d = τ` with a pole at `7`), rational
shifts and scalar, `D ≠ 0`, `λ₁ = r`, `λ₂ = … = λ₅ = 0`, the four letters local units at every
embedding into `ℚ̄₇` (Proposition 11.1); at a real embedding `0 < x < 1`, `y < 1`; `b ≠ -1`.
Then `[K : ℚ] ≤ 4`. -/
theorem canon_tpole_finrank {m : ℕ} {ea eb ed : ℤ} (hm0 : m ≠ 0) (bq dq Bq Cq rq : ℚ)
    (hea : (1 : ℚ) * m = ea) (heb : bq * m = eb) (hed : dq * m = ed)
    (hbu : ‖(bq : C7)‖ = 1) (hτ : 1 < ‖(dq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hDK : hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧
      ‖emb σ (1 - y)‖ = 1)
    (ρ : K →+* ℝ) (hρx : 0 < ρ x ∧ ρ x < 1) (hρy : ρ y < 1) (hbm1 : bq ≠ -1) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hX0 : x / (1 - x) ≠ 0 := div_ne_zero hx0 h1x
  have hY0 : y / (1 - y) ≠ 0 := div_ne_zero hy0 h1y
  have nΔ := nΔ_eq hbu hτ
  have hdpos : 0 < ‖(dq : C7)‖ := lt_trans one_pos hτ
  have hΔq : dq - bq ^ 2 ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, norm_zero] at nΔ
    linarith
  have hc : (dq - bq ^ 2) * (dq - bq ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hΔq
  have hb0 : bq ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, norm_zero] at hbu
    exact zero_ne_one hbu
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
  have hU' : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ (1 - (1 - x))‖ = 1 ∧
      ‖emb σ (1 - y)‖ = 1 ∧ ‖emb σ (1 - (1 - y))‖ = 1 := by
    intro σ
    obtain ⟨u1, u2, u3, u4⟩ := hU σ
    rw [sub_sub_cancel, sub_sub_cancel]
    exact ⟨u2, u1, u4, u3⟩
  have hDu' : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ (hessDet (aI : K) (bI : K) (dI : K)
      ((1 - x) / (1 - (1 - x))) ((1 - y) / (1 - (1 - y))))‖ = 1 := by
    intro σ
    have P := Thm221.pt_of 1 bq dq Bq Cq rq hx1 hy1 E1 E2 hDK hl1 hl σ (hU σ)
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
      hD_norm hbu hτ P.uX1 P.uY.le]
    exact div_self (ne_of_gt hdpos)
  -- residues and the denominator of the inverse matrix
  have caI' := ia_close hbu hτ hΔq
  have cbI' := ib_small hbu hτ
  have cdI' := id_small hbu hτ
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
  have hgen' := adjoin_one_sub hgen
  have hx1' : (1 : K) - x ≠ 1 := fun h => hx0 (by linear_combination -h)
  have hy1' : (1 : K) - y ≠ 1 := fun h => hy0 (by linear_combination -h)
  -- an embedding
  have hcardK := card_embeddings (K := K)
  have hpos : 0 < Fintype.card (K →ₐ[ℚ] PadicAlgCl 7) := by
    rw [hcardK]
    exact Module.finrank_pos
  obtain ⟨σ0⟩ := Fintype.card_pos_iff.mp hpos
  -- the shifts of the inverse chart
  rcases le_or_gt (max ‖(BI : C7)‖ ‖(CI : C7)‖) 1 with hsh | hsh
  · have nB : ‖(BI : C7)‖ ≤ 1 := le_trans (le_max_left _ _) hsh
    have nC : ‖(CI : C7)‖ ≤ 1 := le_trans (le_max_right _ _) hsh
    rcases le_or_gt ‖(rI : C7)‖ 1 with hr | hr
    · -- integral transformed data: the census at `(1, 0, 0)`
      obtain ⟨J0, hJ0, cJ⟩ := UCap.exists_res nB
      obtain ⟨K0, hK0, cK⟩ := UCap.exists_res nC
      obtain ⟨R0, hR0, cR⟩ := UCap.exists_res hr
      have F : Sec16.T163.KFacts aI bI dI BI CI rI (1 - x) (1 - y) ((1 : ℕ) : ZMod 7)
          ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) (J0 : ZMod 7) (K0 : ZMod 7) (R0 : ZMod 7) :=
        { nahm := ⟨2 * D, 2 * αI, 2 * βI, 2 * δI, hm', haI', hbI', hdI', E1', E2'⟩
          hgen := hgen'
          hx0 := h1x
          hy0 := h1y
          hx1 := hx1'
          hy1 := hy1'
          hD0 := hD0'
          hl1 := hl1'
          hl := hl'
          hU := hU'
          hDu := hDu'
          ra := RK.digit caI'
          rb := RK.digit cbI'
          rd := RK.digit cdI'
          rB := RK.digit cJ
          rC := RK.digit cK
          rr := RK.digit cR }
      by_cases hc : (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (J0 : ZMod 7),
          (K0 : ZMod 7), (R0 : ZMod 7)) ∈ Sec16.fibs428
      · exact Sec16.T163.thm163 ρ hc F
      · have hex : U1S.exFib (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7),
            (J0 : ZMod 7), (K0 : ZMod 7), (R0 : ZMod 7)) = false := by
          simp only [U1S.exFib, Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨hc, no5 hJ0 hK0 hR0⟩
        exact DUZ.kf_censusz (v := (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7),
          (J0 : ZMod 7), (K0 : ZMod 7), (R0 : ZMod 7))) F matz100 hex
    · -- a pole of the transformed scalar: no determinant-unit place
      exfalso
      have P := Thm221.pt_of aI bI dI BI CI rI hx1' hy1' E1' E2' hD0' hl1' hl' σ0 (hU' σ0)
      have hD1 : ‖hessDet (aI : C7) (bI : C7) (dI : C7) (emb σ0 ((1 - x) / (1 - (1 - x))))
          (emb σ0 ((1 - y) / (1 - (1 - y))))‖ = 1 := by
        have h := hDu' σ0
        rwa [map_hessDet (emb σ0), map_ratCast (emb σ0), map_ratCast (emb σ0),
          map_ratCast (emb σ0)] at h
      obtain ⟨iR, -, -⟩ := Int14.int_vals iaI ibI idI nB nC P.uX.le P.uY.le
      have e := (Psi_one P.h1).symm.trans (Div14.psi_one _ _ _ _ _ _ _ P.hD0)
      have h := congrArg norm e
      rw [norm_mul, norm_pow, hD1, one_pow, one_mul] at h
      rw [← h] at iR
      linarith
  · -- a pole of the transformed shifts: Lemma 23.8 at `(1, 0, 0)`
    have hpole : 7 ≤ max ‖(BI : C7)‖ ‖(CI : C7)‖ := by
      rcases Asm24.rat_le_one_or_seven_le BI with h' | h'
      · rcases Asm24.rat_le_one_or_seven_le CI with h'' | h''
        · exfalso
          have := max_le h' h''
          linarith
        · exact le_max_of_le_right h''
      · exact le_max_of_le_left h'
    -- the global hypotheses of Lemma 23.8 at the inverse datum
    have hΔ' : aI * dI - bI ^ 2 ≠ -1 := by
      intro h0
      have e : aI * dI - bI ^ 2 = 1 / (dq - bq ^ 2) := by
        rw [haI, hdI, hbI]
        unfold ia idd ib
        linear_combination (dq - bq ^ 2)⁻¹ * hc
      rw [e] at h0
      have h2 : dq - bq ^ 2 = -1 := by
        have h3 : (dq - bq ^ 2) * (1 / (dq - bq ^ 2)) = 1 := mul_one_div_cancel hΔq
        rw [h0] at h3
        linarith
      rw [h2] at nΔ
      rw [Rat.cast_neg, Rat.cast_one, norm_neg, norm_one] at nΔ
      linarith
    have hxy' : (1 - x) * (1 - y) ≠ 1 := by
      intro h0
      refine CanU.exact_noneC hm0 bq dq hea heb hed hb0 hx0 hy0 hx1 hy1 E1 E2 ρ hρx hρy hbm1
        (fun _ h2 => ?_) σ0 ?_
      · rw [h2] at nΔ
        rw [Rat.cast_neg, Rat.cast_one, norm_neg, norm_one] at nΔ
        linarith
      · unfold Lemma238.ExactCurve
        right
        left
        have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
        have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
        have e3 : (1 + x / (1 - x)) * (1 + y / (1 - y)) * ((1 - x) * (1 - y)) = 1 := by
          linear_combination ((1 - y) + y / (1 - y) * (1 - y)) * hXx + hYy
        rw [h0, mul_one] at e3
        have e4 := congrArg (emb σ0) e3
        rw [map_mul, map_add, map_add, map_one] at e4
        exact e4
    have hdual' : (1 - (1 - x)) * (1 - (1 - y)) ≠ 1 := by
      rw [sub_sub_cancel, sub_sub_cancel]
      intro h0
      have hr : ρ x * ρ y = 1 := by rw [← map_mul, h0, map_one]
      nlinarith [mul_pos hρx.1 (sub_pos.mpr hρy), hρx.2]
    have hhalf' : (1 - x) + (1 - y) = 1 → bI = 1 - aI → dI = aI →
        1 - x = 1 / 2 ∧ 1 - y = 1 / 2 := by
      intro _ _ hda
      exfalso
      have e : dq = 1 := by
        rw [hdI, haI] at hda
        unfold idd ia at hda
        rw [one_mul] at hda
        have h2 : (1 : ℚ) / (dq - bq ^ 2) * (dq - bq ^ 2) = dq / (dq - bq ^ 2) * (dq - bq ^ 2) := by
          rw [hda]
        rw [div_mul_cancel₀ _ hΔq, div_mul_cancel₀ _ hΔq] at h2
        linarith
      rw [e, Rat.cast_one, norm_one] at hτ
      exact lt_irrefl _ hτ
    have hle := Lemma238.det_unit_embeddings_le_one23 hm' aI bI dI BI CI rI haI' hbI' hdI'
      (a0 := 1) (b0 := 0) (d0 := 0) (by norm_num) (by norm_num) (by norm_num) caI' cbI' cdI'
      inM100 hpole hgen' hx1' hy1' E1' E2' hl1' hl' hΔ' hxy' hdual' hhalf'
    have hle' : (Finset.univ : Finset (K →ₐ[ℚ] PadicAlgCl 7)).card ≤ 1 := by
      refine le_trans (Finset.card_le_card ?_) hle
      intro σ _
      rw [Finset.mem_filter]
      obtain ⟨u1, u2, u3, u4⟩ := hU' σ
      exact ⟨Finset.mem_univ σ, u1, u2, u3, u4, hDu' σ⟩
    rw [Finset.card_univ, hcardK] at hle'
    omega

end NahmDR.CanT
