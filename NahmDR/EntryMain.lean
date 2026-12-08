import NahmDR.EntryNorm

/-!
# Entry (Section 19): every datum enters a row of Table 6

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19. Let
`(a b; b d)` be a rational positive definite matrix with rational shifts, let `(x, y)` be a point
of a number field `K = ℚ(x, y)` with a real embedding `ρ` such that `ρ(x), ρ(y) ∈ (0, 1)`, and
assume the signed Nahm equations, `D ≠ 0`, `λ₁ ∈ ℚ`, `λ₂ = ⋯ = λ₅ = 0` (`Entry.EData`).

* On the five loci `E₁, …, E₅` the datum is routed to the exceptional branch (`exc_route`).
* Outside them the four letters `X, 1 + X, Y, 1 + Y` are global units (`units_off_loci`, from
  `four_units`), the matrix is normalized at `7`, and the finite residue graph applies
  (`gen_all`).

`main_abs`: if `[K : ℚ] ≤ 24` then `[K : ℚ] ≤ 4`. The four rows of Table 6 that are stated in the
real format of the frozen statement enter through the hypothesis `RealRows ρ`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Entry

/-- Signs and the value one for a rational number `q = t/m`. -/
theorem rat_sign {q : ℚ} {t : ℤ} {m : ℕ} (hm : 0 < m) (h : q * (m : ℚ) = (t : ℚ)) :
    (0 < t → 0 < q) ∧ (t ≤ 0 → q ≤ 0) ∧ (t = (m : ℤ) → q = 1) := by
  have hmq : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_⟩
  · intro ht
    have h1 : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht
    rw [← h] at h1
    by_contra hn
    have hq : q ≤ 0 := not_lt.mp hn
    have h2 := mul_nonneg (neg_nonneg.mpr hq) hmq.le
    linarith
  · intro ht
    have h1 : (t : ℚ) ≤ 0 := by exact_mod_cast ht
    rw [← h] at h1
    by_contra hn
    have hq : 0 < q := not_le.mp hn
    have h2 := mul_pos hq hmq
    linarith
  · intro ht
    have h1 : (t : ℚ) = (m : ℚ) := by exact_mod_cast ht
    rw [← h] at h1
    have h2 : q * (m : ℚ) = 1 * (m : ℚ) := by rw [h1, one_mul]
    exact mul_right_cancel₀ hmq.ne' h2

section Main

variable {K : Type*} [Field K] [NumberField K]

/-- **Outside the five loci the four letters are global units** (Section 19.2), for a datum. -/
theorem units_off_loci {ρ : K →+* ℝ} {a b d B C r : ℚ} {x y : K}
    (E : EData ρ a b d B C r x y) (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2)
    (hloc : ¬((a = 1 ∧ b ≤ 0) ∨ (d = 1 ∧ b ≤ 0) ∨ (a * d - b ^ 2 = a ∧ 0 < b) ∨
      (a * d - b ^ 2 = d ∧ 0 < b) ∨ ((a - 1) * (d - 1) = b ^ 2 ∧ b * (a - 1) < 0))) :
    U4 x y := by
  have hd0 : 0 < d := pd_d_pos ha hΔ
  have ea : a * (a.den : ℚ) = (a.num : ℚ) := Rat.mul_den_eq_num a
  have eb : b * (b.den : ℚ) = (b.num : ℚ) := Rat.mul_den_eq_num b
  have ed : d * (d.den : ℚ) = (d.num : ℚ) := Rat.mul_den_eq_num d
  have h1 : a * ((a.den * b.den * d.den : ℕ) : ℚ) =
      ((a.num * ((b.den * d.den : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast
    linear_combination ((b.den : ℚ) * (d.den : ℚ)) * ea
  have h2 : b * ((a.den * b.den * d.den : ℕ) : ℚ) =
      ((b.num * ((a.den * d.den : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast
    linear_combination ((a.den : ℚ) * (d.den : ℚ)) * eb
  have h3 : d * ((a.den * b.den * d.den : ℕ) : ℚ) =
      ((d.num * ((a.den * b.den : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast
    linear_combination ((a.den : ℚ) * (b.den : ℚ)) * ed
  obtain ⟨N1, N2⟩ := E.nahm h1 h2 h3
  -- the exponents `m = 2 m₀`, `α = 2 α₀`, …
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * (a.den * b.den * d.den) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℤ, α = 2 * (a.num * ((b.den * d.den : ℕ) : ℤ)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℤ, β = 2 * (b.num * ((a.den * d.den : ℕ) : ℤ)) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, δ = 2 * (d.num * ((a.den * b.den : ℕ) : ℤ)) := ⟨_, rfl⟩
  rw [← hm, ← hα, ← hβ] at N1
  rw [← hm, ← hβ, ← hδ] at N2
  have hmpos : 0 < m := by
    rw [hm]
    exact Nat.mul_pos (by norm_num)
      (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) d.den_pos)
  have hmq : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hmpos
  have ka : a * (m : ℚ) = (α : ℚ) := by
    rw [hm, hα]
    push_cast
    linear_combination (2 * (b.den : ℚ) * (d.den : ℚ)) * ea
  have kb : b * (m : ℚ) = (β : ℚ) := by
    rw [hm, hβ]
    push_cast
    linear_combination (2 * (a.den : ℚ) * (d.den : ℚ)) * eb
  have kd : d * (m : ℚ) = (δ : ℚ) := by
    rw [hm, hδ]
    push_cast
    linear_combination (2 * (a.den : ℚ) * (b.den : ℚ)) * ed
  obtain ⟨_, sa0, sa1⟩ := rat_sign hmpos ka
  obtain ⟨sbp, sb0, _⟩ := rat_sign hmpos kb
  obtain ⟨_, _, sd1⟩ := rat_sign hmpos kd
  have hm2 : (0 : ℚ) < (m : ℚ) ^ 2 := pow_pos hmq 2
  -- positivity
  have tα : (0 : ℤ) < α := by
    have h : (0 : ℚ) < (α : ℚ) := by
      rw [← ka]
      exact mul_pos ha hmq
    exact_mod_cast h
  have tδ : (0 : ℤ) < δ := by
    have h : (0 : ℚ) < (δ : ℚ) := by
      rw [← kd]
      exact mul_pos hd0 hmq
    exact_mod_cast h
  have tΔ : (0 : ℤ) < α * δ - β ^ 2 := by
    have h : (0 : ℚ) < (α : ℚ) * (δ : ℚ) - (β : ℚ) ^ 2 := by
      have e : (α : ℚ) * (δ : ℚ) - (β : ℚ) ^ 2 = (m : ℚ) ^ 2 * (a * d - b ^ 2) := by
        rw [← ka, ← kb, ← kd]
        ring
      rw [e]
      exact mul_pos hm2 hΔ
    exact_mod_cast h
  -- the five loci
  have n2 : ¬(α = (m : ℤ) ∧ β ≤ 0) := by
    rintro ⟨e1, e2⟩
    exact hloc (Or.inl ⟨sa1 e1, sb0 e2⟩)
  have n3 : ¬(δ = (m : ℤ) ∧ β ≤ 0) := by
    rintro ⟨e1, e2⟩
    exact hloc (Or.inr (Or.inl ⟨sd1 e1, sb0 e2⟩))
  have n4 : ¬(α * δ - β ^ 2 = (m : ℤ) * α ∧ 0 < β) := by
    rintro ⟨e1, e2⟩
    have e1q : (α : ℚ) * (δ : ℚ) - (β : ℚ) ^ 2 = (m : ℚ) * (α : ℚ) := by exact_mod_cast e1
    rw [← ka, ← kb, ← kd] at e1q
    have e : (a * d - b ^ 2 - a) * (m : ℚ) ^ 2 = 0 := by linear_combination e1q
    rcases mul_eq_zero.mp e with h | h
    · exact hloc (Or.inr (Or.inr (Or.inl ⟨sub_eq_zero.mp h, sbp e2⟩)))
    · exact hm2.ne' h
  have n5 : ¬(α * δ - β ^ 2 = (m : ℤ) * δ ∧ 0 < β) := by
    rintro ⟨e1, e2⟩
    have e1q : (α : ℚ) * (δ : ℚ) - (β : ℚ) ^ 2 = (m : ℚ) * (δ : ℚ) := by exact_mod_cast e1
    rw [← ka, ← kb, ← kd] at e1q
    have e : (a * d - b ^ 2 - d) * (m : ℚ) ^ 2 = 0 := by linear_combination e1q
    rcases mul_eq_zero.mp e with h | h
    · exact hloc (Or.inr (Or.inr (Or.inr (Or.inl ⟨sub_eq_zero.mp h, sbp e2⟩))))
    · exact hm2.ne' h
  have n1 : ¬((α - (m : ℤ)) * (δ - (m : ℤ)) = β ^ 2 ∧ β * (α - (m : ℤ)) < 0) := by
    rintro ⟨e1, e2⟩
    have e1q : ((α : ℚ) - (m : ℚ)) * ((δ : ℚ) - (m : ℚ)) = (β : ℚ) ^ 2 := by exact_mod_cast e1
    have e2q : (β : ℚ) * ((α : ℚ) - (m : ℚ)) < 0 := by exact_mod_cast e2
    rw [← ka, ← kb, ← kd] at e1q
    rw [← ka, ← kb] at e2q
    have e : ((a - 1) * (d - 1) - b ^ 2) * (m : ℚ) ^ 2 = 0 := by linear_combination e1q
    have e3 : b * (a - 1) * (m : ℚ) ^ 2 = b * (m : ℚ) * (a * (m : ℚ) - (m : ℚ)) := by ring
    have hneg : b * (a - 1) < 0 := by
      by_contra hn
      have h0 : 0 ≤ b * (a - 1) := not_lt.mp hn
      have h4 := mul_nonneg h0 hm2.le
      rw [e3] at h4
      linarith
    rcases mul_eq_zero.mp e with h | h
    · exact hloc (Or.inr (Or.inr (Or.inr (Or.inr ⟨sub_eq_zero.mp h, hneg⟩))))
    · exact hm2.ne' h
  obtain ⟨u1, u2, u3, u4⟩ :=
    four_units hmpos E.hx0 E.hy0 E.hx1 E.hy1 N1 N2 tα tδ tΔ n2 n3 n4 n5 n1
  exact ⟨u1, u2, u3, u4⟩

/-- **Section 19**: a datum with a positive definite matrix and a positive point, of degree at
most `24`, has degree at most `4`, given the four rows of Table 6 in the real format. -/
theorem main_abs (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K} (E : EData ρ a b d B C r x y)
    (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) (hx : 0 < ρ x ∧ ρ x < 1) (hy : 0 < ρ y ∧ ρ y < 1)
    (HR : RealRows ρ) (hdeg : Module.finrank ℚ K ≤ 24) : Module.finrank ℚ K ≤ 4 := by
  by_cases hloc : (a = 1 ∧ b ≤ 0) ∨ (d = 1 ∧ b ≤ 0) ∨ (a * d - b ^ 2 = a ∧ 0 < b) ∨
      (a * d - b ^ 2 = d ∧ 0 < b) ∨ ((a - 1) * (d - 1) = b ^ 2 ∧ b * (a - 1) < 0)
  · exact exc_route ρ E ha hΔ hx hy hloc HR hdeg
  · exact gen_all ρ E (units_off_loci E ha hΔ hloc) ha hΔ hx hy hdeg

end Main

end NahmDR.Entry
