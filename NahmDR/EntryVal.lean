import NahmDR.Thm221

/-!
# Entry (Section 19.2): the valuation table and the global units

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.2. At a
finite place of `K = ℚ(x, y)` put `u = v(x)`, `w = v(y)`. The rules `v(1 − z) = 0` for `v(z) > 0`,
`v(1 − z) = v(z)` for `v(z) < 0` and `v(1 − z) ≥ 0` for `v(z) = 0`, applied to the Nahm equations
`(1 − x)^m = x^α y^β`, `(1 − y)^m = x^β y^δ`, leave only the sign patterns of the table of
Section 19.2.

* `Rule`, `table_generic`, `table_canon`: the table in logarithmic form (real numbers
  `U = log |x|`, `W = log |y|`, `P = log |1 − x|`, `Q = log |1 − y|`). Outside the five loci
  `E₁, …, E₅` a positive definite matrix has `U = W = 0`; the canonical matrix `(1, −h; −h, τ)`
  with `h > 0`, `τ ≠ 1`, `τ ≠ h²` has `W = 0`, `U ≥ 0`, `P = U`, `Q ≤ 0`.
* `rule_abv`, `log_eq`: the rules and the logarithms of the equations for a nonarchimedean
  absolute value of `K`.
* `vabs`, `isIntegral_of_vabs_le_one`, `globalUnit_of_vabs`: for a number field, an element
  that is integral at every finite place is integral over `ℤ`
  (`IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one`).
* `four_units`: outside the five loci the four letters `X, 1 + X, Y, 1 + Y` are global units.
* `canon_units`: on the canonical domain `X` and `y` are global units, and `1 + X`, `1 − y`,
  `1/x` are algebraic integers ((19.4)).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Entry

open NumberField IsDedekindDomain

/-! ## The table in logarithmic form -/

/-- The rules for `1 − z`: `U = log |z|`, `P = log |1 − z|` for a nonarchimedean absolute
value. -/
def Rule (U P : ℝ) : Prop := (U < 0 → P = 0) ∧ (0 < U → P = U) ∧ (U = 0 → P ≤ 0)

/-- **The table of Section 19.2 for a positive definite matrix**: outside the five loci both
valuations vanish. Here `m P = α U + β W` and `m Q = β U + δ W` are the logarithms of the Nahm
equations with exponents `(α, β, δ) = m (a, b, d)`. -/
theorem table_generic {m α β δ U W P Q : ℝ} (hm : 0 < m)
    (e1 : m * P = α * U + β * W) (e2 : m * Q = β * U + δ * W)
    (hP : Rule U P) (hQ : Rule W Q) (hα : 0 < α) (hδ : 0 < δ) (hΔ : 0 < α * δ - β ^ 2)
    (h2 : ¬(α = m ∧ β ≤ 0)) (h3 : ¬(δ = m ∧ β ≤ 0))
    (h4 : ¬(α * δ - β ^ 2 = m * α ∧ 0 < β)) (h5 : ¬(α * δ - β ^ 2 = m * δ ∧ 0 < β))
    (h1 : ¬((α - m) * (δ - m) = β ^ 2 ∧ β * (α - m) < 0)) : U = 0 ∧ W = 0 := by
  obtain ⟨p1, p2, p3⟩ := hP
  obtain ⟨q1, q2, q3⟩ := hQ
  rcases lt_trichotomy U 0 with hU | hU | hU
  · have hP0 : P = 0 := p1 hU
    rcases lt_trichotomy W 0 with hW | hW | hW
    · -- `(+, +)`: `A (u, w)ᵗ = 0`
      exfalso
      have hQ0 : Q = 0 := q1 hW
      have h : (α * δ - β ^ 2) * U = 0 := by
        linear_combination (-δ) * e1 + β * e2 + m * δ * hP0 - m * β * hQ0
      rcases mul_eq_zero.mp h with h' | h'
      · exact hΔ.ne' h'
      · exact hU.ne h'
    · -- `(+, 0)`: `a = 0`
      exfalso
      have h : α * U = 0 := by linear_combination (-1 : ℝ) * e1 + m * hP0 - β * hW
      rcases mul_eq_zero.mp h with h' | h'
      · exact hα.ne' h'
      · exact hU.ne h'
    · -- `(+, −)`: `Δ = a`, `b > 0`
      exfalso
      have hQW : Q = W := q2 hW
      have hβW : β * W + α * U = 0 := by linear_combination (-1 : ℝ) * e1 + m * hP0
      have hαU : α * U < 0 := mul_neg_of_pos_of_neg hα hU
      have hβ : 0 < β := by
        by_contra hn
        have hβ' : β ≤ 0 := not_lt.mp hn
        have h' : 0 ≤ -β * W := mul_nonneg (by linarith) hW.le
        linarith
      have h : (α * δ - β ^ 2 - m * α) * W = 0 := by
        linear_combination β * e1 - α * e2 - m * β * hP0 + m * α * hQW
      rcases mul_eq_zero.mp h with h' | h'
      · exact h4 ⟨by linarith, hβ⟩
      · exact hW.ne' h'
  · rcases lt_trichotomy W 0 with hW | hW | hW
    · -- `(0, +)`: `d = 0`
      exfalso
      have hQ0 : Q = 0 := q1 hW
      have h : δ * W = 0 := by linear_combination (-1 : ℝ) * e2 + m * hQ0 - β * hU
      rcases mul_eq_zero.mp h with h' | h'
      · exact hδ.ne' h'
      · exact hW.ne h'
    · exact ⟨hU, hW⟩
    · -- `(0, −)`: `d = 1`, `b ≤ 0`
      exfalso
      have hQW : Q = W := q2 hW
      have hP' : P ≤ 0 := p3 hU
      have h : (δ - m) * W = 0 := by linear_combination (-1 : ℝ) * e2 + m * hQW - β * hU
      have hδm : δ = m := by
        rcases mul_eq_zero.mp h with h' | h'
        · linarith
        · exact absurd h' hW.ne'
      have hβW : β * W - m * P = 0 := by linear_combination (-1 : ℝ) * e1 - α * hU
      have hβ : β ≤ 0 := by
        by_contra hn
        have h1' : 0 < β * W := mul_pos (not_le.mp hn) hW
        have h2' : 0 ≤ m * -P := mul_nonneg hm.le (by linarith)
        linarith
      exact h3 ⟨hδm, hβ⟩
  · have hPU : P = U := p2 hU
    rcases lt_trichotomy W 0 with hW | hW | hW
    · -- `(−, +)`: `Δ = d`, `b > 0`
      exfalso
      have hQ0 : Q = 0 := q1 hW
      have hβU : β * U + δ * W = 0 := by linear_combination (-1 : ℝ) * e2 + m * hQ0
      have hδW : δ * W < 0 := mul_neg_of_pos_of_neg hδ hW
      have hβ : 0 < β := by
        by_contra hn
        have hβ' : β ≤ 0 := not_lt.mp hn
        have h' : 0 ≤ -β * U := mul_nonneg (by linarith) hU.le
        linarith
      have h : (α * δ - β ^ 2 - m * δ) * U = 0 := by
        linear_combination (-δ) * e1 + β * e2 + m * δ * hPU - m * β * hQ0
      rcases mul_eq_zero.mp h with h' | h'
      · exact h5 ⟨by linarith, hβ⟩
      · exact hU.ne' h'
    · -- `(−, 0)`: `a = 1`, `b ≤ 0`
      exfalso
      have hQ' : Q ≤ 0 := q3 hW
      have h : (α - m) * U = 0 := by linear_combination (-1 : ℝ) * e1 + m * hPU - β * hW
      have hαm : α = m := by
        rcases mul_eq_zero.mp h with h' | h'
        · linarith
        · exact absurd h' hU.ne'
      have hβU : β * U - m * Q = 0 := by linear_combination (-1 : ℝ) * e2 - δ * hW
      have hβ : β ≤ 0 := by
        by_contra hn
        have h1' : 0 < β * U := mul_pos (not_le.mp hn) hU
        have h2' : 0 ≤ m * -Q := mul_nonneg hm.le (by linarith)
        linarith
      exact h2 ⟨hαm, hβ⟩
    · -- `(−, −)`: `(A − I)(u, w)ᵗ = 0`
      exfalso
      have hQW : Q = W := q2 hW
      have hA : (α - m) * U + β * W = 0 := by linear_combination (-1 : ℝ) * e1 + m * hPU
      have hB : β * U + (δ - m) * W = 0 := by linear_combination (-1 : ℝ) * e2 + m * hQW
      have hd : ((α - m) * (δ - m) - β ^ 2) * U = 0 := by
        linear_combination (δ - m) * hA - β * hB
      have hdet : (α - m) * (δ - m) = β ^ 2 := by
        rcases mul_eq_zero.mp hd with h' | h'
        · linarith
        · exact absurd h' hU.ne'
      by_cases hβ0 : β = 0
      · have h : (α - m) * U = 0 := by linear_combination hA - W * hβ0
        have hαm : α = m := by
          rcases mul_eq_zero.mp h with h' | h'
          · linarith
          · exact absurd h' hU.ne'
        exact h2 ⟨hαm, hβ0.le⟩
      · have hk : β * (α - m) * U + β ^ 2 * W = 0 := by linear_combination β * hA
        have hb2 : 0 < β ^ 2 := by
          first
            | positivity
            | exact sq_pos_of_ne_zero hβ0
            | exact sq_pos_iff.mpr hβ0
            | nlinarith [mul_self_pos.mpr hβ0]
        have hbb : 0 < β ^ 2 * W := mul_pos hb2 hW
        have hs : β * (α - m) < 0 := by
          by_contra hn
          have h' : 0 ≤ β * (α - m) * U := mul_nonneg (not_lt.mp hn) hU.le
          linarith
        exact h1 ⟨hdet, hs⟩

/-- **The table of Section 19.2 for the canonical matrix** `(1, −h; −h, τ)` with `h > 0`,
`τ ≠ 1`, `τ ≠ h²` (here `α = m`, `β = −hm < 0`, `δ = τm`): the only nonzero pattern is
`v(x) < 0`, `v(y) = 0`. -/
theorem table_canon {m β δ U W P Q : ℝ} (hm : 0 < m)
    (e1 : m * P = m * U + β * W) (e2 : m * Q = β * U + δ * W)
    (hP : Rule U P) (hQ : Rule W Q) (hβ : β < 0) (hδm : δ ≠ m) (hdet : m * δ ≠ β ^ 2) :
    W = 0 ∧ 0 ≤ U ∧ P = U ∧ Q ≤ 0 := by
  obtain ⟨p1, p2, p3⟩ := hP
  obtain ⟨q1, q2, q3⟩ := hQ
  rcases lt_trichotomy U 0 with hU | hU | hU
  · exfalso
    have hP0 : P = 0 := p1 hU
    rcases lt_trichotomy W 0 with hW | hW | hW
    · have hQ0 : Q = 0 := q1 hW
      have h : (m * δ - β ^ 2) * U = 0 := by
        linear_combination (-δ) * e1 + β * e2 + m * δ * hP0 - m * β * hQ0
      rcases mul_eq_zero.mp h with h' | h'
      · exact hdet (by linarith)
      · exact hU.ne h'
    · have h : m * U = 0 := by linear_combination (-1 : ℝ) * e1 + m * hP0 - β * hW
      rcases mul_eq_zero.mp h with h' | h'
      · exact hm.ne' h'
      · exact hU.ne h'
    · have h : m * U + β * W = 0 := by linear_combination (-1 : ℝ) * e1 + m * hP0
      have h1' : m * U < 0 := mul_neg_of_pos_of_neg hm hU
      have h2' : 0 < -β * W := mul_pos (neg_pos.mpr hβ) hW
      linarith
  · rcases lt_trichotomy W 0 with hW | hW | hW
    · exfalso
      have hP' : P ≤ 0 := p3 hU
      have h : m * P - β * W = 0 := by linear_combination e1 + m * hU
      have h1' : 0 < -β * -W := mul_pos (neg_pos.mpr hβ) (neg_pos.mpr hW)
      have h2' : 0 ≤ m * -P := mul_nonneg hm.le (by linarith)
      linarith
    · have h : m * P = 0 := by linear_combination e1 + m * hU + β * hW
      have hP0 : P = 0 := by
        rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' hm.ne'
        · exact h'
      exact ⟨hW, hU.ge, by rw [hP0, hU], q3 hW⟩
    · exfalso
      have hQW : Q = W := q2 hW
      have h : (δ - m) * W = 0 := by linear_combination (-1 : ℝ) * e2 + m * hQW - β * hU
      rcases mul_eq_zero.mp h with h' | h'
      · exact hδm (by linarith)
      · exact hW.ne' h'
  · have hPU : P = U := p2 hU
    have h : β * W = 0 := by linear_combination (-1 : ℝ) * e1 + m * hPU
    have hW : W = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hβ.ne
      · exact h'
    exact ⟨hW, hU.le, hPU, q3 hW⟩

/-! ## Nonarchimedean absolute values -/

section Abv

variable {K : Type*} [Field K] (f : AbsoluteValue K ℝ)

/-- The rules for `1 − z`. -/
theorem rule_abv (hf : IsNonarchimedean f) {z : K} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Rule (Real.log (f z)) (Real.log (f (1 - z))) := by
  have h1z : (1 : K) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have pz : 0 < f z := f.pos_iff.mpr hz0
  have p1z : 0 < f (1 - z) := f.pos_iff.mpr h1z
  have b1 : f (1 - z) ≤ max 1 (f z) := by
    have h := hf 1 (-z)
    rw [f.map_one, f.map_neg, ← sub_eq_add_neg] at h
    exact h
  have b2 : (1 : ℝ) ≤ max (f (1 - z)) (f z) := by
    have h := hf (1 - z) z
    rw [sub_add_cancel, f.map_one] at h
    exact h
  have b3 : f z ≤ max 1 (f (1 - z)) := by
    have h := hf 1 (-(1 - z))
    have e : (1 : K) + -(1 - z) = z := by ring
    rw [e, f.map_one, f.map_neg] at h
    exact h
  refine ⟨fun hU => ?_, fun hU => ?_, fun hU => ?_⟩
  · have hz : f z < 1 := by
      by_contra hc
      have h := Real.log_nonneg (not_lt.mp hc)
      linarith
    have h1 : f (1 - z) ≤ 1 := b1.trans (max_le le_rfl hz.le)
    have h2 : 1 ≤ f (1 - z) := by
      rcases le_max_iff.mp b2 with h | h
      · exact h
      · exact absurd h (not_le.mpr hz)
    rw [le_antisymm h1 h2, Real.log_one]
  · have hz : 1 < f z := by
      by_contra hc
      have h := Real.log_nonpos pz.le (not_lt.mp hc)
      linarith
    have h1 : f (1 - z) ≤ f z := b1.trans (max_le hz.le le_rfl)
    have h2 : f z ≤ f (1 - z) := by
      rcases le_max_iff.mp b3 with h | h
      · exact absurd h (not_le.mpr hz)
      · exact h
    rw [le_antisymm h1 h2]
  · have hz : f z = 1 := Real.eq_one_of_pos_of_log_eq_zero pz hU
    have h1 : f (1 - z) ≤ 1 := by
      have h := b1
      rw [hz, max_self] at h
      exact h
    exact Real.log_nonpos p1z.le h1

/-- The logarithm of a Nahm equation. -/
theorem log_eq {m : ℕ} {α β : ℤ} {x y w : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (E : w ^ m = x ^ α * y ^ β) :
    (m : ℝ) * Real.log (f w) = (α : ℝ) * Real.log (f x) + (β : ℝ) * Real.log (f y) := by
  have px : f x ≠ 0 := f.ne_zero_iff.mpr hx0
  have py : f y ≠ 0 := f.ne_zero_iff.mpr hy0
  have h1 : f (w ^ m) = f (x ^ α * y ^ β) := by rw [E]
  rw [f.map_pow, f.map_mul, map_zpow₀ f, map_zpow₀ f] at h1
  have h2 : Real.log (f w ^ m) = Real.log (f x ^ α * f y ^ β) := by rw [h1]
  rw [Real.log_pow, Real.log_mul (zpow_ne_zero _ px) (zpow_ne_zero _ py), Real.log_zpow,
    Real.log_zpow] at h2
  exact h2

/-- A value from the vanishing of its logarithm. -/
theorem abv_eq_one_of_log {z : K} (hz : z ≠ 0) (h : Real.log (f z) = 0) : f z = 1 :=
  Real.eq_one_of_pos_of_log_eq_zero (f.pos_iff.mpr hz) h

/-- `|a| = |c|` if `a b = c` and `|b| = 1`. -/
theorem abv_of_mul {a b c : K} (e : a * b = c) (hb : f b = 1) : f a = f c := by
  rw [← e, f.map_mul, hb, mul_one]

end Abv

/-! ## Number fields: integrality from the finite places -/

section NF

variable {K : Type*} [Field K] [NumberField K]

/-- The `v`-adic absolute value (with base `2`). -/
def vabs (v : HeightOneSpectrum (𝓞 K)) : AbsoluteValue K ℝ :=
  v.adicAbv (b := 2) one_lt_two

theorem vabs_nonarch (v : HeightOneSpectrum (𝓞 K)) : IsNonarchimedean (vabs v) :=
  v.isNonarchimedean_adicAbv one_lt_two

/-- An element of a number field that is integral at every finite place is integral. -/
theorem isIntegral_of_vabs_le_one (z : K)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), vabs v z ≤ 1) : IsIntegral ℤ z := by
  have hmem : z ∈ (algebraMap (𝓞 K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one K z fun v => ?_
    have h' := h v
    first
      | exact (WithZeroMulInt.toNNReal_le_one_iff one_lt_two).mp (NNReal.coe_le_one.mp
          (show ((WithZeroMulInt.toNNReal (ne_zero_of_lt (one_lt_two : (1 : NNReal) < 2))
            (v.valuation K z) : NNReal) : ℝ) ≤ 1 from h'))
      | simpa [vabs, HeightOneSpectrum.adicAbv, HeightOneSpectrum.adicAbvDef,
          WithZeroMulInt.toNNReal_le_one_iff (one_lt_two : (1 : NNReal) < 2)] using h'
  obtain ⟨r, rfl⟩ := RingHom.mem_range.mp hmem
  exact RingOfIntegers.isIntegral_coe r

/-- An element with absolute value one at every finite place is a global unit. -/
theorem globalUnit_of_vabs {z : K} (hz : z ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), vabs v z = 1) : Thm221.IsGlobalUnit z := by
  refine ⟨hz, isIntegral_of_vabs_le_one z fun v => (h v).le,
    isIntegral_of_vabs_le_one z⁻¹ fun v => ?_⟩
  rw [map_inv₀ (vabs v), h v, inv_one]

/-- **Outside the five loci the four letters are global units** (Section 19.2). The matrix is
`(a b; b d) = (α/m, β/m; β/m, δ/m)`, positive definite; the five excluded loci are
`E₂ : a = 1, b ≤ 0`, `E₃ : d = 1, b ≤ 0`, `E₄ : Δ = a, b > 0`, `E₅ : Δ = d, b > 0` and
`E₁ : det(A − I) = 0` with a negative kernel vector. -/
theorem four_units {m : ℕ} {α β δ : ℤ} (hm : 0 < m) {x y : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ α * y ^ β)
    (E2 : (1 - y) ^ m = x ^ β * y ^ δ) (hα : 0 < α) (hδ : 0 < δ) (hΔ : 0 < α * δ - β ^ 2)
    (h2 : ¬(α = (m : ℤ) ∧ β ≤ 0)) (h3 : ¬(δ = (m : ℤ) ∧ β ≤ 0))
    (h4 : ¬(α * δ - β ^ 2 = (m : ℤ) * α ∧ 0 < β))
    (h5 : ¬(α * δ - β ^ 2 = (m : ℤ) * δ ∧ 0 < β))
    (h1 : ¬((α - (m : ℤ)) * (δ - (m : ℤ)) = β ^ 2 ∧ β * (α - (m : ℤ)) < 0)) :
    Thm221.IsGlobalUnit (x / (1 - x)) ∧ Thm221.IsGlobalUnit (1 + x / (1 - x)) ∧
      Thm221.IsGlobalUnit (y / (1 - y)) ∧ Thm221.IsGlobalUnit (1 + y / (1 - y)) := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have key : ∀ v : HeightOneSpectrum (𝓞 K), vabs v x = 1 ∧ vabs v (1 - x) = 1 ∧
      vabs v y = 1 ∧ vabs v (1 - y) = 1 := by
    intro v
    have e1 := log_eq (vabs v) hx0 hy0 E1
    have e2 := log_eq (vabs v) hx0 hy0 E2
    have rP := rule_abv (vabs v) (vabs_nonarch v) hx0 hx1
    have rQ := rule_abv (vabs v) (vabs_nonarch v) hy0 hy1
    obtain ⟨hU, hW⟩ := table_generic hm' e1 e2 rP rQ (by exact_mod_cast hα)
      (by exact_mod_cast hδ) (by exact_mod_cast hΔ)
      (fun h => h2 ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩)
      (fun h => h3 ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩)
      (fun h => h4 ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩)
      (fun h => h5 ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩)
      (fun h => h1 ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩)
    have hP0 : Real.log (vabs v (1 - x)) = 0 := by
      have h : (m : ℝ) * Real.log (vabs v (1 - x)) = 0 := by
        rw [e1, hU, hW]
        ring
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hm'.ne'
      · exact h'
    have hQ0 : Real.log (vabs v (1 - y)) = 0 := by
      have h : (m : ℝ) * Real.log (vabs v (1 - y)) = 0 := by
        rw [e2, hU, hW]
        ring
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hm'.ne'
      · exact h'
    exact ⟨abv_eq_one_of_log (vabs v) hx0 hU, abv_eq_one_of_log (vabs v) h1x hP0,
      abv_eq_one_of_log (vabs v) hy0 hW, abv_eq_one_of_log (vabs v) h1y hQ0⟩
  have hX0 : x / (1 - x) ≠ 0 := div_ne_zero hx0 h1x
  have hY0 : y / (1 - y) ≠ 0 := div_ne_zero hy0 h1y
  have hX10 : 1 + x / (1 - x) ≠ 0 := fun h => by
    rw [h, zero_mul] at h1X
    exact zero_ne_one h1X
  have hY10 : 1 + y / (1 - y) ≠ 0 := fun h => by
    rw [h, zero_mul] at h1Y
    exact zero_ne_one h1Y
  refine ⟨globalUnit_of_vabs hX0 fun v => ?_, globalUnit_of_vabs hX10 fun v => ?_,
    globalUnit_of_vabs hY0 fun v => ?_, globalUnit_of_vabs hY10 fun v => ?_⟩
  · rw [abv_of_mul (vabs v) hXx (key v).2.1]
    exact (key v).1
  · rw [abv_of_mul (vabs v) h1X (key v).2.1]
    exact (vabs v).map_one
  · rw [abv_of_mul (vabs v) hYy (key v).2.2.2]
    exact (key v).2.2.1
  · rw [abv_of_mul (vabs v) h1Y (key v).2.2.2]
    exact (vabs v).map_one

/-- **The letters on the canonical domain** ((19.4)). The matrix is `(1, −h; −h, τ)` with
`h > 0`, `τ ≠ 1`, `τ ≠ h²` (exponents `α = m`, `β = −hm < 0`, `δ = τm`): `X` and `y` are global
units, and `1 + X`, `1 − y`, `1/x` are algebraic integers. -/
theorem canon_units {m : ℕ} {β δ : ℤ} (hm : 0 < m) {x y : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ (m : ℤ) * y ^ β)
    (E2 : (1 - y) ^ m = x ^ β * y ^ δ) (hβ : β < 0) (hδm : δ ≠ (m : ℤ))
    (hdet : (m : ℤ) * δ ≠ β ^ 2) :
    Thm221.IsGlobalUnit (x / (1 - x)) ∧ Thm221.IsGlobalUnit y ∧
      IsIntegral ℤ (1 + x / (1 - x)) ∧ IsIntegral ℤ (1 - y) ∧ IsIntegral ℤ x⁻¹ := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have h1X : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have key : ∀ v : HeightOneSpectrum (𝓞 K), vabs v y = 1 ∧ 1 ≤ vabs v x ∧
      vabs v (1 - x) = vabs v x ∧ vabs v (1 - y) ≤ 1 := by
    intro v
    have px : 0 < vabs v x := (vabs v).pos_iff.mpr hx0
    have p1x : 0 < vabs v (1 - x) := (vabs v).pos_iff.mpr h1x
    have p1y : 0 < vabs v (1 - y) := (vabs v).pos_iff.mpr h1y
    have e1 := log_eq (vabs v) hx0 hy0 E1
    have e2 := log_eq (vabs v) hx0 hy0 E2
    rw [Int.cast_natCast] at e1
    have rP := rule_abv (vabs v) (vabs_nonarch v) hx0 hx1
    have rQ := rule_abv (vabs v) (vabs_nonarch v) hy0 hy1
    obtain ⟨hW, hU, hPU, hQ⟩ := table_canon hm' e1 e2 rP rQ (by exact_mod_cast hβ)
      (fun h => hδm (by exact_mod_cast h)) (fun h => hdet (by exact_mod_cast h))
    refine ⟨abv_eq_one_of_log (vabs v) hy0 hW, ?_, ?_, ?_⟩
    · by_contra hc
      have h := Real.log_neg px (not_le.mp hc)
      linarith
    · rw [← Real.exp_log p1x, ← Real.exp_log px, hPU]
    · by_contra hc
      have h := Real.log_pos (not_le.mp hc)
      linarith
  have hX0 : x / (1 - x) ≠ 0 := div_ne_zero hx0 h1x
  refine ⟨globalUnit_of_vabs hX0 fun v => ?_, globalUnit_of_vabs hy0 fun v => (key v).1,
    isIntegral_of_vabs_le_one _ fun v => ?_, isIntegral_of_vabs_le_one _ fun v => (key v).2.2.2,
    isIntegral_of_vabs_le_one _ fun v => ?_⟩
  · -- `|X| = |x| / |1 − x| = 1`
    have px : vabs v x ≠ 0 := (vabs v).ne_zero_iff.mpr hx0
    rw [map_div₀ (vabs v), (key v).2.2.1, div_self px]
  · -- `|1 + X| = 1 / |1 − x| ≤ 1`
    have px : 0 < vabs v x := (vabs v).pos_iff.mpr hx0
    have e : vabs v (1 + x / (1 - x)) * vabs v x = 1 := by
      rw [← (key v).2.2.1, ← (vabs v).map_mul, h1X, (vabs v).map_one]
    have hle : vabs v (1 + x / (1 - x)) * 1 ≤ vabs v (1 + x / (1 - x)) * vabs v x :=
      mul_le_mul_of_nonneg_left (key v).2.1 ((vabs v).nonneg _)
    rw [e, mul_one] at hle
    exact hle
  · -- `|1/x| ≤ 1`
    have px : 0 < vabs v x := (vabs v).pos_iff.mpr hx0
    rw [map_inv₀ (vabs v)]
    exact inv_le_one_of_one_le₀ (key v).2.1

end NF

end NahmDR.Entry
