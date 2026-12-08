import NahmDR.Frob24a

/-!
# The local Frobenius restriction, part 2: Lemma 24.3

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.5,
Lemma 24.3: "Under the local Nahm hypotheses and `42 ∤ e`, suppose `v(σ) = k`. Write
`H = x̄/ȳ` and `(α, β, γ) = (āₖ, b̄ₖ, d̄ₖ)`. Then `γH⁸ − β(H⁷ + H) + α = 0`."

Here `x, y` are units of `ℂ₇`, `s = x + y − 1` has norm `7^{-(k+1)}`, and the two units
`W₁ = x^A y^B`, `W₂ = x^B y^D` (integer exponents) satisfy

  `W₁^{7^{k+1}} = (1 − s/y)^m`,  `W₂^{7^{k+1}} = (1 − s/x)^m`,  `‖Wᵢ − 1‖ = ρ`, `ρ⁷ = 1/7`

(the last is `v(Wᵢ − 1) = 1/7`, Lemma 24.2). Let `f ≥ 1` with `x^{7^f} ≡ x`.

* `pow_top`: `Wᵢ^{7^{k+1}} − 1 = 7^k (Wᵢ − 1)⁷ + O(7^{-(k+1)} ρ)`; `lin_top`:
  `u((1 − s/u)^m − 1) = −ms + O(s²)`. Hence `part_one`: `y(W₁ − 1)⁷ ≡ x(W₂ − 1)⁷` modulo
  `7ρ`.
* `base_point`: at `b = x^{7^f}` the functions `fᵢ(u) = u^{·}(1 − u)^{·}` are `≡ 1 (mod 7)`
  (`fv_iter`); `pi_lin`: `Wᵢ − 1 = (x − b) Gᵢ + O(max(7⁻¹, ‖x − b‖²))` with the logarithmic
  derivatives `G₁ = A/b − B/(1 − b)`, `G₂ = B/b − D/(1 − b)`.
* `frob_restriction` (**Lemma 24.3**): `‖y (Ay − Bx)⁷ − x (By − Dx)⁷‖ < 1`. In the residue
  field, with `H = x̄/ȳ`: `(A − BH)⁷ = H (B − DH)⁷`, which is `DH⁸ − B(H⁷ + H) + A = 0`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.FlatExtra NahmDR.ProdExtra NahmDR.Gauss7
  NahmDR.Val7 NahmDR.Ram24

open NahmDR.Cubic22 (i_add i_neg i_sub i_mul i_pow i_one n2 n3)

namespace NahmDR.Frob24

theorem lt_sub {x y : C7} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x - y‖ < r := by
  have hy' : ‖-y‖ < r := by
    rw [norm_neg]
    exact hy
  rw [sub_eq_add_neg]
  exact nlt_add hx hy'

/-! ## The norm `ρ = 7^{-1/7}` -/

theorem rho_facts {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ7 : ρ ^ 7 = 7⁻¹) : ρ < 1 ∧ 7⁻¹ < ρ ∧ 0 < ρ := by
  have hpos : 0 < ρ := by
    refine lt_of_le_of_ne h0 fun h => ?_
    rw [← h] at hρ7
    norm_num at hρ7
  have h1 : ρ < 1 := by
    by_contra hcon
    have h : (1 : ℝ) ≤ ρ ^ 7 := one_le_pow₀ (not_lt.mp hcon)
    rw [hρ7] at h
    norm_num at h
  have h2 : (7⁻¹ : ℝ) < ρ := by
    rw [← hρ7]
    calc ρ ^ 7 = ρ ^ 6 * ρ := pow_succ ρ 6
      _ < 1 * ρ := mul_lt_mul_of_pos_right (pow_lt_one₀ h0 h1 (by norm_num)) hpos
      _ = ρ := one_mul ρ
  exact ⟨h1, h2, hpos⟩

/-- `v(p) = 1/7` in terms of the norm. -/
theorem rho_of_val {p : C7} (hp0 : p ≠ 0) (hv : val p = 1 / 7) : ‖p‖ ^ 7 = 7⁻¹ := by
  have h7 : val (p ^ 7) = val (7 : C7) := by
    rw [val_pow, hv, val_seven]
    norm_num
  have h := norm_eq_of_val_eq (pow_ne_zero 7 hp0) seven_ne_zero h7
  rw [norm_pow, norm_seven] at h
  exact h

/-! ## The top of the tower -/

/-- The seventh power of `1 + p` with `‖p‖ = ρ`: `(1 + p)⁷ − 1 = p⁷ + 7pG`, `G` a unit. -/
theorem pow7_rho {p : C7} {ρ : ℝ} (np : ‖p‖ = ρ) (hρ7 : ρ ^ 7 = 7⁻¹) :
    ∃ G : C7, ‖G‖ = 1 ∧ (1 + p) ^ 7 - 1 = p ^ 7 + 7 * p * G ∧ ‖(1 + p) ^ 7 - 1‖ ≤ 7⁻¹ := by
  have h0 : 0 ≤ ρ := by
    rw [← np]
    exact norm_nonneg _
  obtain ⟨hρ1, hρ7s, hρ0⟩ := rho_facts h0 hρ7
  have hp1 : ‖p‖ < 1 := by
    rw [np]
    exact hρ1
  refine ⟨1 + p * (3 + 5 * p + 5 * p ^ 2 + 3 * p ^ 3 + p ^ 4), pow7_cof hp1, pow7_split p, ?_⟩
  rw [pow7_split p]
  exact nle_add (le_of_eq (by rw [norm_pow, np, hρ7]))
    (mul_small (mul_small (le_of_eq norm_seven) hp1.le) (le_of_eq (pow7_cof hp1)))

theorem pow7_of_rho {W : C7} {ρ : ℝ} (hW : ‖W - 1‖ = ρ) (hρ7 : ρ ^ 7 = 7⁻¹) :
    ‖W ^ 7 - 1‖ ≤ 7⁻¹ := by
  obtain ⟨G, -, -, h⟩ := pow7_rho hW hρ7
  have e : (1 : C7) + (W - 1) = W := by ring
  rw [e] at h
  exact h

/-- **The top of the tower**: `W^{7^{k+1}} − 1 = 7^k (W − 1)⁷ + O(7^{-(k+1)} ρ)`. -/
theorem pow_top {W : C7} {ρ : ℝ} (hW : ‖W - 1‖ = ρ) (hρ7 : ρ ^ 7 = 7⁻¹) (k : ℕ) :
    ‖W ^ 7 ^ (k + 1) - 1 - (7 : C7) ^ k * (W - 1) ^ 7‖ ≤ (7⁻¹ : ℝ) ^ (k + 1) * ρ := by
  have h0 : 0 ≤ ρ := by
    rw [← hW]
    exact norm_nonneg _
  obtain ⟨hρ1, hρ7s, hρ0⟩ := rho_facts h0 hρ7
  obtain ⟨p, hp⟩ : ∃ p : C7, p = W - 1 := ⟨_, rfl⟩
  have hWp : W = 1 + p := by
    rw [hp]
    ring
  have np : ‖p‖ = ρ := by
    rw [hp]
    exact hW
  obtain ⟨G, nG, hsplit, hV7⟩ := pow7_rho np hρ7
  obtain ⟨V, hV⟩ : ∃ V : C7, V = (1 + p) ^ 7 - 1 := ⟨_, rfl⟩
  rw [← hV] at hsplit hV7
  have n7pG : ‖(7 : C7) * p * G‖ = 7⁻¹ * ρ := by
    rw [norm_mul, norm_mul, norm_seven, np, nG, mul_one]
  have hlin := pow_lin hV7 k 1
  rw [zpow_one, Int.cast_one, mul_one] at hlin
  have e1 : W ^ 7 ^ (k + 1) = (1 + V) ^ 7 ^ k := by
    have e0 : 1 + V = W ^ 7 := by
      rw [hV, hWp]
      ring
    rw [e0]
    exact pow_seven_succ' W k
  have key : W ^ 7 ^ (k + 1) - 1 - (7 : C7) ^ k * (W - 1) ^ 7 =
      ((1 + V) ^ 7 ^ k - 1 - (7 : C7) ^ k * V) + (7 : C7) ^ k * (7 * p * G) := by
    rw [e1, ← hp]
    linear_combination ((7 : C7) ^ k) * hsplit
  rw [key]
  refine nle_add ?_ ?_
  · refine hlin.trans ?_
    have hV2 : ‖V‖ ^ 2 ≤ 7⁻¹ * ρ := by
      have h1 : ‖V‖ ^ 2 ≤ (7⁻¹ : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV7 2
      have h2 : (7⁻¹ : ℝ) ^ 2 ≤ 7⁻¹ * ρ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hρ7s.le (by norm_num)
      exact h1.trans h2
    rw [pow_succ (7⁻¹ : ℝ) k, mul_assoc]
    exact mul_le_mul_of_nonneg_left hV2 (by positivity)
  · rw [norm_mul, norm_seven_pow, n7pG]
    exact le_of_eq (by rw [pow_succ (7⁻¹ : ℝ) k, mul_assoc])

/-- `u((1 − s/u)^m − 1) = −ms + O(s²)` for a unit `u`. -/
theorem lin_top {s u : C7} (hs : ‖s‖ < 1) (hu : ‖u‖ = 1) (m : ℕ) :
    ‖u * ((1 - s / u) ^ m - 1) + (m : C7) * s‖ ≤ ‖s‖ ^ 2 := by
  have hu0 : u ≠ 0 := ne_zero_of_unit hu
  have nd : ‖-(s / u)‖ = ‖s‖ := by rw [norm_neg, norm_div, hu, div_one]
  have hd : ‖-(s / u)‖ < 1 := by
    rw [nd]
    exact hs
  have h := one_add_zpow hd (m : ℤ)
  rw [zpow_natCast, Int.cast_natCast, nd] at h
  have hus : u * (s / u) = s := by
    rw [mul_comm]
    exact div_mul_cancel₀ s hu0
  have e0 : (1 : C7) - s / u = 1 + -(s / u) := by ring
  have e : u * ((1 - s / u) ^ m - 1) + (m : C7) * s =
      u * ((1 + -(s / u)) ^ m - 1 - (m : C7) * -(s / u)) := by
    rw [e0]
    linear_combination (-(m : C7)) * hus
  rw [e]
  exact small_mul (le_of_eq hu) h

/-- **The seventh powers of `W₁ − 1` and `W₂ − 1`**: `y(W₁ − 1)⁷ ≡ x(W₂ − 1)⁷` modulo `7ρ`. -/
theorem part_one {x y W1 W2 : C7} {ρ : ℝ} {m : ℕ} (ux : ‖x‖ = 1) (uy : ‖y‖ = 1) (k : ℕ)
    (hs : ‖x + y - 1‖ = (7⁻¹ : ℝ) ^ (k + 1)) (h1 : ‖W1 - 1‖ = ρ) (h2 : ‖W2 - 1‖ = ρ)
    (hρ7 : ρ ^ 7 = 7⁻¹) (e1 : W1 ^ 7 ^ (k + 1) = (1 - (x + y - 1) / y) ^ m)
    (e2 : W2 ^ 7 ^ (k + 1) = (1 - (x + y - 1) / x) ^ m) :
    ‖y * (W1 - 1) ^ 7 - x * (W2 - 1) ^ 7‖ ≤ 7⁻¹ * ρ := by
  have h0 : 0 ≤ ρ := by
    rw [← h1]
    exact norm_nonneg _
  obtain ⟨hρ1, hρ7s, hρ0⟩ := rho_facts h0 hρ7
  obtain ⟨s, hsd⟩ : ∃ s : C7, s = x + y - 1 := ⟨_, rfl⟩
  rw [← hsd] at hs e1 e2
  have hpk : (0 : ℝ) < (7⁻¹ : ℝ) ^ k := by positivity
  have hs7 : ‖s‖ ≤ 7⁻¹ := by
    rw [hs, pow_succ (7⁻¹ : ℝ) k]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hs1 : ‖s‖ < 1 := lt_of_le_of_lt hs7 (by norm_num)
  have hs2 : ‖s‖ ^ 2 ≤ (7⁻¹ : ℝ) ^ (k + 1) * ρ := by
    calc ‖s‖ ^ 2 = ‖s‖ * ‖s‖ := pow_two _
      _ ≤ (7⁻¹ : ℝ) ^ (k + 1) * ρ :=
        mul_le_mul (le_of_eq hs) (hs7.trans hρ7s.le) (norm_nonneg _) (by positivity)
  have T1 := pow_top h1 hρ7 k
  have T2 := pow_top h2 hρ7 k
  rw [e1] at T1
  rw [e2] at T2
  have L1 := lin_top hs1 uy m
  have L2 := lin_top hs1 ux m
  have key : (7 : C7) ^ k * (y * (W1 - 1) ^ 7 - x * (W2 - 1) ^ 7) =
      (y * ((1 - s / y) ^ m - 1) + (m : C7) * s) - (x * ((1 - s / x) ^ m - 1) + (m : C7) * s) -
        y * ((1 - s / y) ^ m - 1 - (7 : C7) ^ k * (W1 - 1) ^ 7) +
        x * ((1 - s / x) ^ m - 1 - (7 : C7) ^ k * (W2 - 1) ^ 7) := by ring
  have hb : ‖(7 : C7) ^ k * (y * (W1 - 1) ^ 7 - x * (W2 - 1) ^ 7)‖ ≤
      (7⁻¹ : ℝ) ^ (k + 1) * ρ := by
    rw [key]
    exact nle_add (le_sub (le_sub (L1.trans hs2) (L2.trans hs2))
      (small_mul (le_of_eq uy) T1)) (small_mul (le_of_eq ux) T2)
  rw [norm_mul, norm_seven_pow, pow_succ (7⁻¹ : ℝ) k, mul_assoc] at hb
  exact le_of_mul_le_mul_left hb hpk

/-! ## The base point -/

theorem one_sub_unit {x y : C7} (uy : ‖y‖ = 1) (hs : ‖x + y - 1‖ ≤ 7⁻¹) : ‖1 - x‖ = 1 := by
  have hlt : ‖(1 - x) - y‖ < ‖y‖ := by
    have e : (1 - x) - y = -(x + y - 1) := by ring
    rw [e, norm_neg, uy]
    exact lt_of_le_of_lt hs (by norm_num)
  rw [UCensus.norm_eq_of_sub_lt hlt, uy]

/-- `x^A y^B ≡ f(x) (mod 7)` on `‖x + y − 1‖ ≤ 1/7`. -/
theorem W_fv (A B : ℤ) {x y : C7} (ux : ‖x‖ = 1) (uy : ‖y‖ = 1) (hs : ‖x + y - 1‖ ≤ 7⁻¹) :
    ‖x ^ A * y ^ B - fv A B x‖ ≤ 7⁻¹ := by
  have h1x := one_sub_unit uy hs
  have e : x ^ A * y ^ B - fv A B x = x ^ A * (y ^ B - (1 - x) ^ B) := by
    unfold fv
    ring
  have e2 : y - (1 - x) = x + y - 1 := by ring
  have hd : ‖y - (1 - x)‖ ≤ 7⁻¹ := by
    rw [e2]
    exact hs
  rw [e]
  exact small_mul (le_of_eq (unit_zpow ux A)) ((zpow_sub_le uy h1x B).trans hd)

/-- **The base point** `b = x^{7^{f+1}}`: `1 − b` is a unit and `f(b) ≡ 1 (mod 7)`. -/
theorem base_point (A B : ℤ) {x y : C7} (ux : ‖x‖ = 1) (uy : ‖y‖ = 1)
    (hs : ‖x + y - 1‖ ≤ 7⁻¹) (hW : ‖(x ^ A * y ^ B) ^ 7 - 1‖ ≤ 7⁻¹) (f : ℕ) :
    ‖1 - x ^ 7 ^ (f + 1)‖ = 1 ∧ ‖fv A B (x ^ 7 ^ (f + 1)) - 1‖ ≤ 7⁻¹ := by
  have h1x := one_sub_unit uy hs
  have hd := W_fv A B ux uy hs
  have hW1 : ‖x ^ A * y ^ B‖ ≤ 1 :=
    le_of_eq (by rw [norm_mul, unit_zpow ux A, unit_zpow uy B, one_mul])
  have hf1 : ‖fv A B x‖ ≤ 1 := le_of_eq (norm_fv A B ux h1x)
  have h7 : ‖(x ^ A * y ^ B) ^ 7 - fv A B x ^ 7‖ ≤ 7⁻¹ := by
    have h := pow7_sub_le hW1 hf1
    rw [one_pow, mul_one] at h
    exact h.trans hd
  have hF : ‖fv A B x ^ 7 - 1‖ ≤ 7⁻¹ := by
    have e : fv A B x ^ 7 - 1 =
        ((x ^ A * y ^ B) ^ 7 - 1) - ((x ^ A * y ^ B) ^ 7 - fv A B x ^ 7) := by ring
    rw [e]
    exact le_sub hW h7
  exact fv_iter A B ux h1x hF f

/-- **The linear term** of `W − 1` at the base point. -/
theorem pi_lin (A B : ℤ) {x y b : C7} (ux : ‖x‖ = 1) (uy : ‖y‖ = 1) (hs : ‖x + y - 1‖ ≤ 7⁻¹)
    (hb : ‖b‖ = 1) (h1b : ‖1 - b‖ = 1) (he : ‖x - b‖ < 1) (hfb : ‖fv A B b - 1‖ ≤ 7⁻¹) :
    ‖(x ^ A * y ^ B - 1) - (x - b) * ((A : C7) * b⁻¹ - (B : C7) * (1 - b)⁻¹)‖ ≤
      max (7⁻¹ : ℝ) (‖x - b‖ ^ 2) := by
  obtain ⟨e, hed⟩ : ∃ e : C7, e = x - b := ⟨_, rfl⟩
  rw [← hed] at he ⊢
  have hxe : b + e = x := by
    rw [hed]
    ring
  obtain ⟨G, hG⟩ : ∃ G : C7, G = (A : C7) * b⁻¹ - (B : C7) * (1 - b)⁻¹ := ⟨_, rfl⟩
  rw [← hG]
  have nG : ‖G‖ ≤ 1 := by
    rw [hG]
    exact i_sub (i_mul (norm_int_le A) (le_of_eq (unit_inv hb)))
      (i_mul (norm_int_le B) (le_of_eq (unit_inv h1b)))
  have hd := W_fv A B ux uy hs
  have hT := fv_taylor A B hb h1b he
  rw [hxe, ← hG] at hT
  have h1G : ‖1 + e * G‖ ≤ 1 := i_add i_one (i_mul he.le nG)
  have key : (x ^ A * y ^ B - 1) - e * G =
      (x ^ A * y ^ B - fv A B x) + (fv A B x - fv A B b * (1 + e * G)) +
        (fv A B b - 1) * (1 + e * G) := by ring
  rw [key]
  exact nle_add (nle_add (hd.trans (le_max_left _ _)) (hT.trans (le_max_right _ _)))
    ((mul_small hfb h1G).trans (le_max_left _ _))

/-! ## Lemma 24.3 -/

set_option maxHeartbeats 1000000 in
/-- **Lemma 24.3** (the local Frobenius restriction). -/
theorem frob_restriction {x y : C7} (ux : ‖x‖ = 1) (uy : ‖y‖ = 1) (k : ℕ)
    (hs : ‖x + y - 1‖ = (7⁻¹ : ℝ) ^ (k + 1)) {m : ℕ} (A B D : ℤ)
    (e1 : (x ^ A * y ^ B) ^ 7 ^ (k + 1) = (1 - (x + y - 1) / y) ^ m)
    (e2 : (x ^ B * y ^ D) ^ 7 ^ (k + 1) = (1 - (x + y - 1) / x) ^ m) {ρ : ℝ}
    (hρ7 : ρ ^ 7 = 7⁻¹) (h1 : ‖x ^ A * y ^ B - 1‖ = ρ) (h2 : ‖x ^ B * y ^ D - 1‖ = ρ)
    (f : ℕ) (hper : ‖x ^ 7 ^ (f + 1) - x‖ < 1) :
    ‖y * ((A : C7) * y - (B : C7) * x) ^ 7 - x * ((B : C7) * y - (D : C7) * x) ^ 7‖ < 1 := by
  have h0 : 0 ≤ ρ := by
    rw [← h1]
    exact norm_nonneg _
  obtain ⟨hρ1, hρ7s, hρ0⟩ := rho_facts h0 hρ7
  have hs7 : ‖x + y - 1‖ ≤ 7⁻¹ := by
    rw [hs, pow_succ (7⁻¹ : ℝ) k]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hs1 : ‖x + y - 1‖ < 1 := lt_of_le_of_lt hs7 (by norm_num)
  -- the seventh powers
  have hI := part_one ux uy k hs h1 h2 hρ7 e1 e2
  -- the base point
  obtain ⟨h1b, hf1⟩ := base_point A B ux uy hs7 (pow7_of_rho h1 hρ7) f
  obtain ⟨-, hf2⟩ := base_point B D ux uy hs7 (pow7_of_rho h2 hρ7) f
  obtain ⟨b, hbd⟩ : ∃ b : C7, b = x ^ 7 ^ (f + 1) := ⟨_, rfl⟩
  rw [← hbd] at h1b hf1 hf2 hper
  have hb : ‖b‖ = 1 := by
    rw [hbd]
    exact unit_pow ux _
  have he : ‖x - b‖ < 1 := by
    rw [norm_sub_rev]
    exact hper
  have L1 := pi_lin A B ux uy hs7 hb h1b he hf1
  have L2 := pi_lin B D ux uy hs7 hb h1b he hf2
  obtain ⟨e, hed⟩ : ∃ e : C7, e = x - b := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G1 : C7, G1 = (A : C7) * b⁻¹ - (B : C7) * (1 - b)⁻¹ := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G2 : C7, G2 = (B : C7) * b⁻¹ - (D : C7) * (1 - b)⁻¹ := ⟨_, rfl⟩
  rw [← hed, ← hG1] at L1
  rw [← hed, ← hG2] at L2
  rw [← hed] at he
  obtain ⟨p1, hp1⟩ : ∃ p1 : C7, p1 = x ^ A * y ^ B - 1 := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p2 : C7, p2 = x ^ B * y ^ D - 1 := ⟨_, rfl⟩
  rw [← hp1] at L1 h1 hI
  rw [← hp2] at L2 h2 hI
  obtain ⟨P1, hP1⟩ : ∃ P1 : C7, P1 = (A : C7) * y - (B : C7) * x := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P2 : C7, P2 = (B : C7) * y - (D : C7) * x := ⟨_, rfl⟩
  rw [← hP1, ← hP2]
  -- sizes
  have nbi : ‖b⁻¹‖ ≤ 1 := le_of_eq (unit_inv hb)
  have n1i : ‖(1 - b)⁻¹‖ ≤ 1 := le_of_eq (unit_inv h1b)
  have nG1 : ‖G1‖ ≤ 1 := by
    rw [hG1]
    exact i_sub (i_mul (norm_int_le A) nbi) (i_mul (norm_int_le B) n1i)
  have nG2 : ‖G2‖ ≤ 1 := by
    rw [hG2]
    exact i_sub (i_mul (norm_int_le B) nbi) (i_mul (norm_int_le D) n1i)
  have nP1 : ‖P1‖ ≤ 1 := by
    rw [hP1]
    exact i_sub (i_mul (norm_int_le A) (le_of_eq uy)) (i_mul (norm_int_le B) (le_of_eq ux))
  have nP2 : ‖P2‖ ≤ 1 := by
    rw [hP2]
    exact i_sub (i_mul (norm_int_le B) (le_of_eq uy)) (i_mul (norm_int_le D) (le_of_eq ux))
  have nc : ‖b * (1 - b)‖ ≤ 1 := i_mul (le_of_eq hb) (le_of_eq h1b)
  -- `Pᵢ ≡ b(1 − b) Gᵢ`
  have hbi : b * b⁻¹ = 1 := mul_inv_cancel₀ (ne_zero_of_unit hb)
  have h1bi : (1 - b) * (1 - b)⁻¹ = 1 := mul_inv_cancel₀ (ne_zero_of_unit h1b)
  have hse : ‖(x + y - 1) - e‖ < 1 := lt_sub hs1 he
  have hd1 : ‖P1 - b * (1 - b) * G1‖ < 1 := by
    have e' : P1 - b * (1 - b) * G1 = (A : C7) * ((x + y - 1) - e) - (B : C7) * e := by
      rw [hP1, hG1, hed]
      linear_combination (-((A : C7) * (1 - b))) * hbi + ((B : C7) * b) * h1bi
    rw [e']
    exact lt_sub (lt_of_le_of_lt (small_mul (norm_int_le A) le_rfl) hse)
      (lt_of_le_of_lt (small_mul (norm_int_le B) le_rfl) he)
  have hd2 : ‖P2 - b * (1 - b) * G2‖ < 1 := by
    have e' : P2 - b * (1 - b) * G2 = (B : C7) * ((x + y - 1) - e) - (D : C7) * e := by
      rw [hP2, hG2, hed]
      linear_combination (-((B : C7) * (1 - b))) * hbi + ((D : C7) * b) * h1bi
    rw [e']
    exact lt_sub (lt_of_le_of_lt (small_mul (norm_int_le B) le_rfl) hse)
      (lt_of_le_of_lt (small_mul (norm_int_le D) le_rfl) he)
  -- `ρ ≤ ‖e‖`
  have hρe : ρ ≤ ‖e‖ := by
    by_contra hcon
    have hlt : ‖e‖ < ρ := not_le.mp hcon
    have hsq : ‖e‖ ^ 2 ≤ ‖e‖ := pow_le_of_le_one (norm_nonneg _) he.le two_ne_zero
    have hEl : max (7⁻¹ : ℝ) (‖e‖ ^ 2) < ρ := max_lt hρ7s (lt_of_le_of_lt hsq hlt)
    have hp : ‖p1‖ < ρ := by
      have e' : p1 = (p1 - e * G1) + e * G1 := by ring
      rw [e']
      exact nlt_add (lt_of_le_of_lt L1 hEl) (lt_of_le_of_lt (mul_small le_rfl nG1) hlt)
    rw [h1] at hp
    exact lt_irrefl _ hp
  rcases lt_or_eq_of_le hρe with hgt | heq
  · -- `ρ < ‖e‖`: both logarithmic derivatives are small
    have he0 : 0 < ‖e‖ := lt_trans hρ0 hgt
    have hsq : ‖e‖ ^ 2 < ‖e‖ := by
      rw [pow_two]
      calc ‖e‖ * ‖e‖ < 1 * ‖e‖ := mul_lt_mul_of_pos_right he he0
        _ = ‖e‖ := one_mul _
    have hEl : max (7⁻¹ : ℝ) (‖e‖ ^ 2) < ‖e‖ := max_lt (lt_trans hρ7s hgt) hsq
    have small : ∀ {p G : C7}, ‖p‖ = ρ → ‖p - e * G‖ ≤ max (7⁻¹ : ℝ) (‖e‖ ^ 2) → ‖G‖ < 1 := by
      intro p G hp hL
      have e' : e * G = p - (p - e * G) := by ring
      have hpe : ‖p‖ < ‖e‖ := by
        rw [hp]
        exact hgt
      have h : ‖p - (p - e * G)‖ < ‖e‖ := lt_sub hpe (lt_of_le_of_lt hL hEl)
      rw [← e', norm_mul] at h
      by_contra hcon
      have h1' : ‖e‖ * 1 ≤ ‖e‖ * ‖G‖ :=
        mul_le_mul_of_nonneg_left (not_lt.mp hcon) (norm_nonneg _)
      rw [mul_one] at h1'
      exact absurd h (not_lt.mpr h1')
    have g1 := small h1 L1
    have g2 := small h2 L2
    have hP1s : ‖P1‖ < 1 := by
      have e' : P1 = (P1 - b * (1 - b) * G1) + b * (1 - b) * G1 := by ring
      rw [e']
      exact nlt_add hd1 (lt_of_le_of_lt (small_mul nc le_rfl) g1)
    have hP2s : ‖P2‖ < 1 := by
      have e' : P2 = (P2 - b * (1 - b) * G2) + b * (1 - b) * G2 := by ring
      rw [e']
      exact nlt_add hd2 (lt_of_le_of_lt (small_mul nc le_rfl) g2)
    have t1 : ‖y * P1 ^ 7‖ < 1 := by
      refine lt_of_le_of_lt (small_mul (le_of_eq uy) le_rfl) ?_
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hP1s (by norm_num)
    have t2 : ‖x * P2 ^ 7‖ < 1 := by
      refine lt_of_le_of_lt (small_mul (le_of_eq ux) le_rfl) ?_
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hP2s (by norm_num)
    exact lt_sub t1 t2
  · -- `‖e‖ = ρ`: the two linear terms are proportional
    have hE : max (7⁻¹ : ℝ) (‖e‖ ^ 2) < ρ := by
      refine max_lt hρ7s ?_
      rw [← heq, pow_two]
      calc ρ * ρ < 1 * ρ := mul_lt_mul_of_pos_right hρ1 hρ0
        _ = ρ := one_mul ρ
    have hGp : ‖G2 * p1 - G1 * p2‖ < ρ := by
      have e' : G2 * p1 - G1 * p2 = G2 * (p1 - e * G1) - G1 * (p2 - e * G2) := by ring
      rw [e']
      exact lt_sub (lt_of_le_of_lt (small_mul nG2 L1) hE) (lt_of_le_of_lt (small_mul nG1 L2) hE)
    have hPp : ‖P2 * p1 - P1 * p2‖ < ρ := by
      have e' : P2 * p1 - P1 * p2 = b * (1 - b) * (G2 * p1 - G1 * p2) +
          (P2 - b * (1 - b) * G2) * p1 - (P1 - b * (1 - b) * G1) * p2 := by ring
      rw [e']
      refine lt_sub (nlt_add ?_ ?_) ?_
      · exact lt_of_le_of_lt (small_mul nc le_rfl) hGp
      · rw [norm_mul, h1]
        calc ‖P2 - b * (1 - b) * G2‖ * ρ < 1 * ρ := mul_lt_mul_of_pos_right hd2 hρ0
          _ = ρ := one_mul ρ
      · rw [norm_mul, h2]
        calc ‖P1 - b * (1 - b) * G1‖ * ρ < 1 * ρ := mul_lt_mul_of_pos_right hd1 hρ0
          _ = ρ := one_mul ρ
    have ha : ‖P2 * p1‖ ≤ ρ := small_mul nP2 (le_of_eq h1)
    have hb' : ‖P1 * p2‖ ≤ ρ := small_mul nP1 (le_of_eq h2)
    have h7 : ‖(P2 * p1) ^ 7 - (P1 * p2) ^ 7‖ < 7⁻¹ := by
      refine lt_of_le_of_lt (pow7_sub_le ha hb') ?_
      calc ‖P2 * p1 - P1 * p2‖ * ρ ^ 6 < ρ * ρ ^ 6 :=
            mul_lt_mul_of_pos_right hPp (pow_pos hρ0 6)
        _ = ρ ^ 7 := by ring
        _ = 7⁻¹ := hρ7
    have hI' : ‖y * p1 ^ 7 - x * p2 ^ 7‖ < 7⁻¹ := by
      refine lt_of_le_of_lt hI ?_
      calc (7⁻¹ : ℝ) * ρ < 7⁻¹ * 1 := mul_lt_mul_of_pos_left hρ1 (by norm_num)
        _ = 7⁻¹ := mul_one _
    have key : (y * P1 ^ 7 - x * P2 ^ 7) * p2 ^ 7 =
        y * ((P1 * p2) ^ 7 - (P2 * p1) ^ 7) + P2 ^ 7 * (y * p1 ^ 7 - x * p2 ^ 7) := by ring
    have hprod : ‖(y * P1 ^ 7 - x * P2 ^ 7) * p2 ^ 7‖ < 7⁻¹ := by
      rw [key]
      refine nlt_add ?_ ?_
      · refine lt_of_le_of_lt (small_mul (le_of_eq uy) le_rfl) ?_
        rw [norm_sub_rev]
        exact h7
      · exact lt_of_le_of_lt (small_mul (i_pow nP2 7) le_rfl) hI'
    rw [norm_mul, norm_pow, h2, hρ7] at hprod
    by_contra hcon
    have h1' : (1 : ℝ) * 7⁻¹ ≤ ‖y * P1 ^ 7 - x * P2 ^ 7‖ * 7⁻¹ :=
      mul_le_mul_of_nonneg_right (not_lt.mp hcon) (by norm_num)
    rw [one_mul] at h1'
    exact absurd hprod (not_lt.mpr h1')

/-- **Lemma 24.3**, with the hypothesis `v(Wᵢ − 1) = 1/7` of Lemma 24.2 (`Ram24.ram_seventh`). -/
theorem frob_restriction_val {x y : C7} (ux : ‖x‖ = 1) (uy : ‖y‖ = 1) (k : ℕ)
    (hs : ‖x + y - 1‖ = (7⁻¹ : ℝ) ^ (k + 1)) {m : ℕ} (A B D : ℤ)
    (e1 : (x ^ A * y ^ B) ^ 7 ^ (k + 1) = (1 - (x + y - 1) / y) ^ m)
    (e2 : (x ^ B * y ^ D) ^ 7 ^ (k + 1) = (1 - (x + y - 1) / x) ^ m)
    (n1 : x ^ A * y ^ B - 1 ≠ 0) (n2 : x ^ B * y ^ D - 1 ≠ 0)
    (v1 : val (x ^ A * y ^ B - 1) = 1 / 7) (v2 : val (x ^ B * y ^ D - 1) = 1 / 7)
    (f : ℕ) (hper : ‖x ^ 7 ^ (f + 1) - x‖ < 1) :
    ‖y * ((A : C7) * y - (B : C7) * x) ^ 7 - x * ((B : C7) * y - (D : C7) * x) ^ 7‖ < 1 :=
  frob_restriction ux uy k hs A B D e1 e2 (rho_of_val n1 v1) rfl
    (norm_eq_of_val_eq n2 n1 (v2.trans v1.symm)) f hper

end NahmDR.Frob24
