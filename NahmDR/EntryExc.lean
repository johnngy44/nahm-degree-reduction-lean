import NahmDR.EntryCan

/-!
# Entry (Section 19.2): the five-locus split

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.2. A
positive definite matrix `(a b; b d)` on one of the loci

  `E₂ : a = 1, b ≤ 0`,  `E₃ : d = 1, b ≤ 0`,  `E₄ : Δ = a, b > 0`,  `E₅ : Δ = d, b > 0`,
  `E₁ : (a - 1)(d - 1) = b², b (a - 1) < 0`

is routed to the exceptional branch:

| locus | word      | `h`          | `τ`         |
|-------|-----------|--------------|-------------|
| `E₂`  | id        | `-b`         | `d`         |
| `E₃`  | `S`       | `-b`         | `a`         |
| `E₄`  | `I, S`    | `b/a`        | `d/a`       |
| `E₅`  | `I`       | `b/d`        | `a/d`       |
| `E₁`  | `T₁, I, S`| `-b/(a - 1)` | `Δ/(a - 1)` |

The words from `E₂, …, E₅` use only `S` and `I`, so the matrix stays positive definite and the
point stays in `(0, 1)²`; they all end on `E₂` (`exc_E2`). There `b = 0` is row `E0`, `τ = 1` is
row `E1a.T`, `h = 1` is row `E1a.H`, and the rest is the canonical route (`can_route`). On `E₁`,
`h = 1` means that the row sums of the original matrix are one (row `E1a.E1`); otherwise
`τ - 1 = d/(a - 1) ≠ 0`, `τ - h² = a/(a - 1) ≠ 0`, the canonical point is
`(1 - y, -x/(1 - x))`, and the canonical route applies (`exc_E1`).

The four rows `E0`, `E1a.E1`, `E1a.T`, `E1a.H` are stated at the positive point of a positive
definite matrix in the format of the frozen statement. They enter here through the hypothesis
`RealRows ρ`, which is proved for `K = ℚ(x, y) ⊆ ℝ` in the final file.

* `RealRow`, `RealRows`: the matrices of the four rows, and the hypothesis.
* `EData.cast`, `EData.inv'`, `EData.t1'`: the moves with the transformed shifts left implicit.
* `exc_E2`, `exc_E1`, `exc_route`: the five-locus split.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Entry

/-- The matrices of the rows `E0`, `E1a.E1`, `E1a.T`, `E1a.H`. -/
def RealRow (a b d : ℚ) : Prop :=
  (a = 1 ∧ b = 0) ∨ (a + b = 1 ∧ b + d = 1) ∨ (a = 1 ∧ d = 1 ∧ -1 < b ∧ b < 0) ∨
    (a = 1 ∧ b = -1 ∧ 1 < d)

section Moves

variable {K : Type*} [Field K] [CharZero K]

/-- **The rows `E0`, `E1a.E1`, `E1a.T`, `E1a.H` over `K`**: a datum with a positive definite
matrix of one of the four kinds and a positive point has degree at most four. -/
def RealRows (ρ : K →+* ℝ) : Prop :=
  ∀ (a b d B C r : ℚ) (x y : K), EData ρ a b d B C r x y → (0 < ρ x ∧ ρ x < 1) →
    (0 < ρ y ∧ ρ y < 1) → 0 < a → 0 < a * d - b ^ 2 → RealRow a b d → Module.finrank ℚ K ≤ 4

/-- `0 < 1 - x < 1` for `0 < x < 1`. -/
theorem one_sub_mem {ρ : K →+* ℝ} {x : K} (h : 0 < ρ x ∧ ρ x < 1) :
    0 < ρ (1 - x) ∧ ρ (1 - x) < 1 := by
  rw [map_sub ρ, map_one ρ]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

namespace EData

variable {ρ : K →+* ℝ} {a b d B C r : ℚ} {x y : K}

/-- Rewriting the matrix of a datum. -/
theorem cast (E : EData ρ a b d B C r x y) {a' b' d' : ℚ} (ha : a = a') (hb : b = b')
    (hd : d = d') : EData ρ a' b' d' B C r x y := by
  subst ha
  subst hb
  subst hd
  exact E

/-- **`I`**, with the determinant named and the transformed shifts and scalar left implicit. -/
theorem inv' (E : EData ρ a b d B C r x y) (ha0 : a ≠ 0) {Δ : ℚ} (hΔ : a * d - b ^ 2 = Δ)
    (hΔ0 : Δ ≠ 0) :
    ∃ B' C' r' : ℚ, EData ρ (d / Δ) (-b / Δ) (a / Δ) B' C' r' (1 - x) (1 - y) := by
  subst hΔ
  exact ⟨_, _, _, E.inv ha0 hΔ0⟩

/-- **`T₁`**, with the transformed shifts and scalar left implicit. -/
theorem t1' [FiniteDimensional ℚ K] (E : EData ρ a b d B C r x y) (ha0 : a ≠ 0) :
    ∃ B' C' r' : ℚ,
      EData ρ ((a - 1) / a) (-b / a) ((a * d - b ^ 2) / a) B' C' r' (1 - x)⁻¹ y :=
  ⟨_, _, _, E.t1 ha0⟩

end EData

end Moves

/-- `-b/c > 0` when `b c < 0`. -/
theorem neg_div_pos_of_mul_neg {b c : ℚ} (h : b * c < 0) : 0 < -b / c := by
  have hc : c ≠ 0 := by
    intro e
    rw [e, mul_zero] at h
    exact lt_irrefl _ h
  have hci : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  have hc2 : 0 < (c⁻¹) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (inv_ne_zero hc)))
  have e : -b / c = (-(b * c)) * (c⁻¹) ^ 2 := by
    linear_combination (b * c⁻¹) * hci
  rw [e]
  exact mul_pos (neg_pos.mpr h) hc2

/-- A positive definite matrix has `d > 0`. -/
theorem pd_d_pos {a b d : ℚ} (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2) : 0 < d := by
  by_contra hn
  have hd' : d ≤ 0 := not_lt.mp hn
  nlinarith [sq_nonneg b, mul_nonneg ha.le (neg_nonneg.mpr hd')]

/-- **The locus `E₂`** (`a = 1`, `b ≤ 0`): rows `E0`, `E1a.T`, `E1a.H`, or the canonical
route. -/
theorem exc_E2 {K : Type*} [Field K] [NumberField K] (ρ : K →+* ℝ) {b d B C r : ℚ} {x y : K}
    (E : EData ρ 1 b d B C r x y) (hb : b ≤ 0) (hΔ : 0 < d - b ^ 2)
    (hx : 0 < ρ x ∧ ρ x < 1) (hy : 0 < ρ y ∧ ρ y < 1) (HR : RealRows ρ)
    (hdeg : Module.finrank ℚ K ≤ 24) : Module.finrank ℚ K ≤ 4 := by
  have hPD : (0 : ℚ) < 1 * d - b ^ 2 := by linarith
  rcases eq_or_lt_of_le hb with hb0 | hbneg
  · -- row `E0`
    exact HR 1 b d B C r x y E hx hy one_pos hPD (Or.inl ⟨rfl, hb0⟩)
  by_cases hd1 : d = 1
  · -- row `E1a.T`
    have h2 : b ^ 2 < 1 := by
      have h3 := hΔ
      rw [hd1] at h3
      linarith
    have hb1 : -1 < b := by
      by_contra hn
      have h4 : b ≤ -1 := not_lt.mp hn
      nlinarith [mul_self_nonneg (b + 1)]
    exact HR 1 b d B C r x y E hx hy one_pos hPD (Or.inr (Or.inr (Or.inl ⟨rfl, hd1, hb1, hbneg⟩)))
  by_cases hbm : b = -1
  · -- row `E1a.H`
    have hd : 1 < d := by
      have h3 := hΔ
      have h4 : ((-1 : ℚ)) ^ 2 = 1 := by norm_num
      rw [hbm, h4] at h3
      linarith
    exact HR 1 b d B C r x y E hx hy one_pos hPD (Or.inr (Or.inr (Or.inr ⟨rfl, hbm, hd⟩)))
  -- the canonical route
  have E' : EData ρ 1 (-(-b)) d B C r x y := E.cast rfl (neg_neg b).symm rfl
  have hsq : (-b) ^ 2 = b ^ 2 := by ring
  refine can_route ρ E' (by linarith) ?_ hd1 ?_ hx hy.2 ?_ hdeg
  · intro e
    apply hbm
    linarith
  · intro e
    have h3 := hΔ
    rw [e, hsq] at h3
    linarith
  · intro _ e
    rw [hsq] at e
    linarith

/-- **The locus `E₁`** (`(a - 1)(d - 1) = b²`, `b (a - 1) < 0`): row `E1a.E1` or the canonical
route along `T₁, I, S`. -/
theorem exc_E1 {K : Type*} [Field K] [NumberField K] (ρ : K →+* ℝ) {a b d B C r : ℚ}
    {x y : K} (E : EData ρ a b d B C r x y) (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2)
    (hx : 0 < ρ x ∧ ρ x < 1) (hy : 0 < ρ y ∧ ρ y < 1) (hk : (a - 1) * (d - 1) = b ^ 2)
    (hneg : b * (a - 1) < 0) (HR : RealRows ρ) (hdeg : Module.finrank ℚ K ≤ 24) :
    Module.finrank ℚ K ≤ 4 := by
  have ha0 : a ≠ 0 := ha.ne'
  have ha1 : a - 1 ≠ 0 := by
    intro e
    have h1 := hneg
    rw [e, mul_zero] at h1
    exact lt_irrefl _ h1
  have hd0 : 0 < d := pd_d_pos ha hΔ
  by_cases hb1 : b = 1 - a
  · -- the row sums are one: row `E1a.E1`
    have hd : d = a := by
      have h1 : (a - 1) * (d - 1) = (a - 1) * (a - 1) := by
        rw [hk, hb1]
        ring
      have h2 := mul_left_cancel₀ ha1 h1
      linarith
    have r1 : a + b = 1 := by
      rw [hb1]
      ring
    have r2 : b + d = 1 := by
      rw [hb1, hd]
      ring
    exact HR a b d B C r x y E hx hy ha hΔ (Or.inr (Or.inl ⟨r1, r2⟩))
  · -- the canonical route
    have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
    have hV : (a - 1) * (a - 1)⁻¹ = 1 := mul_inv_cancel₀ ha1
    obtain ⟨B1, C1, r1, E1⟩ := E.t1' ha0
    have ha1' : (a - 1) / a ≠ 0 := div_ne_zero ha1 ha0
    have hΔ1 : (a - 1) / a * ((a * d - b ^ 2) / a) - (-b / a) ^ 2 = (a - 1) / a := by
      linear_combination ((a - 1) * a⁻¹) * hai + (a⁻¹ ^ 2 * a) * hk
    obtain ⟨B2, C2, r2, E2⟩ := E1.inv' ha1' hΔ1 ha1'
    have E4 : EData ρ 1 (-(-b / (a - 1))) ((a * d - b ^ 2) / (a - 1)) C2 B2 r2 (1 - y)
        (1 - (1 - x)⁻¹) :=
      E2.swap.cast (div_self ha1')
        ((div_eq_iff ha1').mpr (by linear_combination (-(b * a⁻¹)) * hV))
        ((div_eq_iff ha1').mpr (by linear_combination (-((a * d - b ^ 2) * a⁻¹)) * hV))
    -- the point
    have h1x : (0 : ℝ) < 1 - ρ x := by linarith [hx.2]
    have hWpos : (0 : ℝ) < (1 - ρ x)⁻¹ := inv_pos.mpr h1x
    have hW : (1 - ρ x)⁻¹ * (1 - ρ x) = 1 := inv_mul_cancel₀ h1x.ne'
    have hW' : (1 - ρ x)⁻¹ - (1 - ρ x)⁻¹ * ρ x = 1 := by linear_combination hW
    have hW1 : (1 : ℝ) < (1 - ρ x)⁻¹ := by
      have h2 := mul_pos hWpos hx.1
      linarith
    have ey : ρ (1 - (1 - x)⁻¹) = 1 - (1 - ρ x)⁻¹ := by
      rw [map_sub ρ, map_one ρ, map_inv₀ ρ, map_sub ρ, map_one ρ]
    have hρy : ρ (1 - (1 - x)⁻¹) < 1 := by
      rw [ey]
      linarith
    -- the conditions (19.3)
    have hh0 : 0 < -b / (a - 1) := neg_div_pos_of_mul_neg hneg
    have hh1 : -b / (a - 1) ≠ 1 := by
      intro e
      apply hb1
      have h2 := (div_eq_iff ha1).mp e
      linarith
    have hk' : a * d - a - d + 1 = b ^ 2 := by linear_combination hk
    have hτ1 : (a * d - b ^ 2) / (a - 1) ≠ 1 := by
      intro e
      have h2 := (div_eq_iff ha1).mp e
      linarith
    have hτh : (a * d - b ^ 2) / (a - 1) ≠ (-b / (a - 1)) ^ 2 := by
      intro e
      have e2 : (a * d - b ^ 2) * (a - 1) = b ^ 2 := by
        linear_combination ((a - 1) ^ 2) * e -
          ((a * d - b ^ 2) * (a - 1) - b ^ 2 * ((a - 1) * (a - 1)⁻¹ + 1)) * hV
      have e3 : a * (a - 1) = 0 := by linear_combination e2 - a * hk
      exact mul_ne_zero ha0 ha1 e3
    refine can_route ρ E4 hh0 hh1 hτ1 hτh (one_sub_mem hy) hρy ?_ hdeg
    intro hxy
    exfalso
    have h2 := congrArg ρ hxy
    rw [map_add ρ, ey, map_sub ρ, map_one ρ] at h2
    linarith [hy.1]

/-- **The five-locus split** (Section 19.2): a datum with a positive definite matrix on
`E₁ ∪ ⋯ ∪ E₅`, a positive point and degree at most `24` has degree at most `4`. -/
theorem exc_route {K : Type*} [Field K] [NumberField K] (ρ : K →+* ℝ) {a b d B C r : ℚ}
    {x y : K} (E : EData ρ a b d B C r x y) (ha : 0 < a) (hΔ : 0 < a * d - b ^ 2)
    (hx : 0 < ρ x ∧ ρ x < 1) (hy : 0 < ρ y ∧ ρ y < 1)
    (hloc : (a = 1 ∧ b ≤ 0) ∨ (d = 1 ∧ b ≤ 0) ∨ (a * d - b ^ 2 = a ∧ 0 < b) ∨
      (a * d - b ^ 2 = d ∧ 0 < b) ∨ ((a - 1) * (d - 1) = b ^ 2 ∧ b * (a - 1) < 0))
    (HR : RealRows ρ) (hdeg : Module.finrank ℚ K ≤ 24) : Module.finrank ℚ K ≤ 4 := by
  have hd0 : 0 < d := pd_d_pos ha hΔ
  rcases hloc with ⟨ha1, hb⟩ | ⟨hd1, hb⟩ | ⟨hΔa, hb⟩ | ⟨hΔd, hb⟩ | ⟨hk, hneg⟩
  · -- `E₂`
    have E' : EData ρ 1 b d B C r x y := E.cast ha1 rfl rfl
    have hΔ' : 0 < d - b ^ 2 := by
      have h1 := hΔ
      rw [ha1, one_mul] at h1
      exact h1
    exact exc_E2 ρ E' hb hΔ' hx hy HR hdeg
  · -- `E₃`: `S`
    have E' : EData ρ 1 b a C B r y x := E.swap.cast hd1 rfl rfl
    have hΔ' : 0 < a - b ^ 2 := by
      have h1 := hΔ
      rw [hd1, mul_one] at h1
      exact h1
    exact exc_E2 ρ E' hb hΔ' hy hx HR hdeg
  · -- `E₄`: `I, S`
    obtain ⟨B', C', r', E1⟩ := E.inv' ha.ne' hΔa ha.ne'
    have E2 : EData ρ 1 (-b / a) (d / a) C' B' r' (1 - y) (1 - x) :=
      E1.swap.cast (div_self ha.ne') rfl rfl
    have hb' : -b / a ≤ 0 := by
      rw [neg_div]
      exact neg_nonpos.mpr (div_nonneg hb.le ha.le)
    have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    have e : d / a - (-b / a) ^ 2 = a⁻¹ := by
      linear_combination (a⁻¹ ^ 2) * hΔa - (d * a⁻¹ - a⁻¹) * hai
    have hΔ' : 0 < d / a - (-b / a) ^ 2 := by
      rw [e]
      exact inv_pos.mpr ha
    exact exc_E2 ρ E2 hb' hΔ' (one_sub_mem hy) (one_sub_mem hx) HR hdeg
  · -- `E₅`: `I`
    obtain ⟨B', C', r', E1⟩ := E.inv' ha.ne' hΔd hd0.ne'
    have E2 : EData ρ 1 (-b / d) (a / d) B' C' r' (1 - x) (1 - y) :=
      E1.cast (div_self hd0.ne') rfl rfl
    have hb' : -b / d ≤ 0 := by
      rw [neg_div]
      exact neg_nonpos.mpr (div_nonneg hb.le hd0.le)
    have hdi : d * d⁻¹ = 1 := mul_inv_cancel₀ hd0.ne'
    have e : a / d - (-b / d) ^ 2 = d⁻¹ := by
      linear_combination (d⁻¹ ^ 2) * hΔd - (a * d⁻¹ - d⁻¹) * hdi
    have hΔ' : 0 < a / d - (-b / d) ^ 2 := by
      rw [e]
      exact inv_pos.mpr hd0
    exact exc_E2 ρ E2 hb' hΔ' (one_sub_mem hx) (one_sub_mem hy) HR hdeg
  · -- `E₁`: `T₁, I, S`
    exact exc_E1 ρ E ha hΔ hx hy hk hneg HR hdeg

end NahmDR.Entry
