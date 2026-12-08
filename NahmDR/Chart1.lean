import NahmDR.Chart1Data
import NahmDR.Depth11

/-!
# Section 11.21: the first outer chart `0 < α < 2s` is empty

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.21.

Setting: `‖h‖ = 7^{-s}`, `‖v‖ = 7^{-w}`, `‖h v U‖ = ‖z‖ = 7^{-u}`, `α = u − w ∈ (0, 2s)`, and
`u`, `u + w`, `w` not integers (Section 11.20, `Depth11.depth_cases`). Then `t = h U` has
valuation `α` and `R = h/U` has valuation `2s − α`.

**Errors.** A monomial `hⁱ tʲ Rˡ vⁿ τᵈ Bᵃ Cᶜ` of `24 E` has valuation

  `i s + j α + ℓ(2s − α) + n w + a b₀ + c c₀ = [a b₀ + c(α/2 + w + c₀)] + gain`,
  `gain = ((2s − α)/2)(i + 2ℓ) + (α/2)(i + 2j − c) + w(n − c) > 0`,

and the bracket is at least `min(0, 2b₀, α + 2w + 2c₀)` because `a + c ≤ 2` (`exponent_gt`).
So `‖24 E‖ < max(‖12B² − 1‖, ‖12 t v² C²‖)` (`norm_E24_lt`). The correction
`24 r t v((L − R)³ − 1)` is below `‖24 r t v‖`.

**Principal terms.** Their valuations are `min(0, 2b₀) ∈ ℤ`, `u + w + 2c₀` and `u + v₇(r)`,
pairwise different by the nonintegrality, so one of them is strictly smallest and the equation
cannot sum to zero (`sum_ne_zero_of_unique`). Zero shifts or a zero scalar only remove terms.
-/

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Shift11

namespace NahmDR.Chart1

/-! ## The exponent inequality -/

/-- **The convex-hull certificate.** A monomial passing `Mono.ok` has valuation strictly above
`min(0, 2b₀, α + 2w + 2c₀)`, for all real `b₀, c₀`. -/
theorem exponent_gt (m : Mono) (hm : m.ok = true) {s α w b0 c0 : ℝ} (hα : 0 < α)
    (hα2 : α < 2 * s) (hw : 0 < w) :
    min (min 0 (2 * b0)) (α + 2 * w + 2 * c0) <
      m.i * s + m.j * α + m.l * (2 * s - α) + m.n * w + m.a * b0 + m.c * c0 := by
  simp only [Mono.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨hac, hc1⟩, hc2⟩, hstr⟩ := hm
  set μ := min (min 0 (2 * b0)) (α + 2 * w + 2 * c0) with hμ
  have hμ0 : μ ≤ 0 := (min_le_left _ _).trans (min_le_left _ _)
  have hμb : μ ≤ 2 * b0 := (min_le_left _ _).trans (min_le_right _ _)
  have hμc : μ ≤ α + 2 * w + 2 * c0 := min_le_right _ _
  have hac' : (m.a : ℝ) + m.c ≤ 2 := by exact_mod_cast hac
  have hc1' : (m.c : ℝ) ≤ m.i + 2 * m.j := by exact_mod_cast hc1
  have hc2' : (m.c : ℝ) ≤ m.n := by exact_mod_cast hc2
  have ha0 : (0 : ℝ) ≤ m.a := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ m.c := Nat.cast_nonneg _
  have hi0 : (0 : ℝ) ≤ m.i := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ m.l := Nat.cast_nonneg _
  have hconv : μ ≤ m.a * b0 + m.c * (α / 2 + w + c0) := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hμb), mul_nonneg hc0 (sub_nonneg.mpr hμc),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - m.a - m.c) (by linarith : (0 : ℝ) ≤ -μ)]
  have h2s : 0 < 2 * s - α := by linarith
  have p1 : 0 ≤ (2 * s - α) / 2 * (m.i + 2 * m.l) := mul_nonneg (by linarith) (by positivity)
  have p2 : 0 ≤ α / 2 * (m.i + 2 * m.j - m.c) := mul_nonneg (by linarith) (by linarith)
  have p3 : 0 ≤ w * (m.n - m.c) := mul_nonneg hw.le (by linarith)
  have hgain : 0 < (2 * s - α) / 2 * (m.i + 2 * m.l) + α / 2 * (m.i + 2 * m.j - m.c) +
      w * (m.n - m.c) := by
    rcases hstr with (h | h) | h
    · have h' : (0 : ℝ) < m.i + 2 * m.l := by exact_mod_cast h
      have := mul_pos (by linarith : (0 : ℝ) < (2 * s - α) / 2) h'
      linarith
    · have h' : (m.c : ℝ) < m.i + 2 * m.j := by exact_mod_cast h
      have := mul_pos (by linarith : (0 : ℝ) < α / 2) (by linarith : (0 : ℝ) < m.i + 2 * m.j - m.c)
      linarith
    · have h' : (m.c : ℝ) < m.n := by exact_mod_cast h
      have := mul_pos hw (by linarith : (0 : ℝ) < m.n - m.c)
      linarith
  have key : (m.i : ℝ) * s + m.j * α + m.l * (2 * s - α) + m.n * w + m.a * b0 + m.c * c0 =
      (m.a * b0 + m.c * (α / 2 + w + c0)) +
        ((2 * s - α) / 2 * (m.i + 2 * m.l) + α / 2 * (m.i + 2 * m.j - m.c) + w * (m.n - m.c)) := by
    ring
  rw [key]
  linarith

/-! ## Powers of `7` -/

theorem rpow7_pos (x : ℝ) : 0 < (7 : ℝ) ^ x := by positivity

theorem rpow7_lt_rpow7 {x y : ℝ} : (7 : ℝ) ^ (-x) < 7 ^ (-y) ↔ y < x := by
  rw [Real.rpow_lt_rpow_left_iff (by norm_num)]
  constructor <;> intro h <;> linarith

theorem rpow7_mul (x y : ℝ) : (7 : ℝ) ^ (-x) * 7 ^ (-y) = 7 ^ (-(x + y)) := by
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  ring

theorem rpow7_min (x y : ℝ) : (7 : ℝ) ^ (-(min x y)) = max (7 ^ (-x)) (7 ^ (-y)) := by
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy,
      max_eq_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))]
  · rw [min_eq_right hxy,
      max_eq_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))]

theorem rpow7_lt_one {x : ℝ} (hx : 0 < x) : (7 : ℝ) ^ (-x) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

/-! ## Norms of monomials -/

theorem C7.norm_intCast_le_one (k : ℤ) : ‖(k : C7)‖ ≤ 1 := by
  rw [← map_intCast ιC, norm_ιC]
  exact PadicInt.norm_le_one _

theorem norm_mono_le (m : Mono) {h t R v τ B C : C7} {s α w b0 c0 : ℝ}
    (hh : ‖h‖ = (7 : ℝ) ^ (-s)) (ht : ‖t‖ = (7 : ℝ) ^ (-α))
    (hR : ‖R‖ = (7 : ℝ) ^ (-(2 * s - α))) (hv : ‖v‖ = (7 : ℝ) ^ (-w)) (hτ : ‖τ‖ ≤ 1)
    (hB : ‖B‖ ≤ (7 : ℝ) ^ (-b0)) (hC : ‖C‖ ≤ (7 : ℝ) ^ (-c0)) :
    ‖m.eval h t R v τ B C‖ ≤
      (7 : ℝ) ^ (-(m.i * s + m.j * α + m.l * (2 * s - α) + m.n * w + m.a * b0 + m.c * c0)) := by
  have hk := C7.norm_intCast_le_one m.k
  have hτd : ‖τ‖ ^ m.d ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ
  rw [Mono.eval]
  simp only [norm_mul, norm_pow]
  rw [hh, ht, hR, hv]
  calc ‖(m.k : C7)‖ * ((7 : ℝ) ^ (-s)) ^ m.i * ((7 : ℝ) ^ (-α)) ^ m.j *
        ((7 : ℝ) ^ (-(2 * s - α))) ^ m.l * ((7 : ℝ) ^ (-w)) ^ m.n * ‖τ‖ ^ m.d * ‖B‖ ^ m.a *
        ‖C‖ ^ m.c
      ≤ 1 * ((7 : ℝ) ^ (-s)) ^ m.i * ((7 : ℝ) ^ (-α)) ^ m.j *
        ((7 : ℝ) ^ (-(2 * s - α))) ^ m.l * ((7 : ℝ) ^ (-w)) ^ m.n * 1 *
        ((7 : ℝ) ^ (-b0)) ^ m.a * ((7 : ℝ) ^ (-c0)) ^ m.c := by gcongr
    _ = (7 : ℝ) ^ (-(m.i * s)) * 7 ^ (-(m.j * α)) * 7 ^ (-(m.l * (2 * s - α))) *
        7 ^ (-(m.n * w)) * 7 ^ (-(m.a * b0)) * 7 ^ (-(m.c * c0)) := by
      rw [rpow7_npow, rpow7_npow, rpow7_npow, rpow7_npow, rpow7_npow, rpow7_npow]
      ring
    _ = _ := by rw [rpow7_mul, rpow7_mul, rpow7_mul, rpow7_mul, rpow7_mul]

theorem norm_list_sum_lt {L : List Mono} {f : Mono → C7} {M : ℝ} (hM : 0 < M)
    (h : ∀ m ∈ L, ‖f m‖ < M) : ‖(L.map f).sum‖ < M := by
  revert h
  induction L with
  | nil => intro _; simpa using hM
  | cons m L ih =>
    intro h
    rw [List.map_cons, List.sum_cons]
    exact ultra_add_lt (h m (by simp)) (ih fun m' hm' => h m' (by simp [hm']))

/-- `‖24 E‖ < 7^{-min(0, 2b₀, α + 2w + 2c₀)}`. -/
theorem norm_E24_lt {h t R v τ B C : C7} {s α w b0 c0 : ℝ} (hα : 0 < α) (hα2 : α < 2 * s)
    (hw : 0 < w) (hh : ‖h‖ = (7 : ℝ) ^ (-s)) (ht : ‖t‖ = (7 : ℝ) ^ (-α))
    (hR : ‖R‖ = (7 : ℝ) ^ (-(2 * s - α))) (hv : ‖v‖ = (7 : ℝ) ^ (-w)) (hτ : ‖τ‖ ≤ 1)
    (hB : ‖B‖ ≤ (7 : ℝ) ^ (-b0)) (hC : ‖C‖ ≤ (7 : ℝ) ^ (-c0)) :
    ‖E24 h t R v τ B C‖ < (7 : ℝ) ^ (-(min (min 0 (2 * b0)) (α + 2 * w + 2 * c0))) := by
  unfold E24
  refine norm_list_sum_lt (rpow7_pos _) fun m hm => ?_
  have hok : m.ok = true := List.all_eq_true.mp Ecert_ok m hm
  exact (norm_mono_le m hh ht hR hv hτ hB hC).trans_lt
    (rpow7_lt_rpow7.mpr (exponent_gt m hok hα hα2 hw))

/-! ## Valuations of the rational shifts -/

theorem exists_val7 (q : ℚ_[7]) : ∃ b : ℤ, ‖ιQ q‖ ≤ (7 : ℝ) ^ (-(b : ℝ)) ∧
    (q ≠ 0 → ‖ιQ q‖ = (7 : ℝ) ^ (-(b : ℝ))) ∧ (q = 0 → b = 0) := by
  by_cases hq : q = 0
  · refine ⟨0, ?_, fun h => absurd hq h, fun _ => rfl⟩
    rw [hq, map_zero, norm_zero]
    exact (rpow7_pos _).le
  · have e : ‖ιQ q‖ = (7 : ℝ) ^ (-(q.valuation : ℝ)) := by
      rw [norm_ιQ, Padic.norm_eq_zpow_neg_valuation hq,
        show (-(q.valuation : ℝ)) = ((-q.valuation : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
      norm_num
    exact ⟨q.valuation, e.le, fun _ => e, fun h => absurd h hq⟩

theorem norm_twelve_sq_sub_one (B : ℚ_[7]) : ‖12 * ιQ B ^ 2 - 1‖ = max 1 (‖ιQ B‖ ^ 2) := by
  have hge := norm_FB_ge B
  have e : 12 * ιQ B ^ 2 - 1 = 24 * (ιQ B ^ 2 / 2 - 1 / 24) := by ring
  have hn : ‖12 * ιQ B ^ 2 - 1‖ = ‖ιQ B ^ 2 / 2 - 1 / 24‖ := by
    rw [e, norm_mul, C7.norm_24, one_mul]
  apply le_antisymm
  · calc ‖12 * ιQ B ^ 2 - 1‖ ≤ max ‖12 * ιQ B ^ 2‖ ‖(-1 : C7)‖ := by
          rw [sub_eq_add_neg]
          exact IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 (‖ιQ B‖ ^ 2) := by
          rw [norm_mul, C7.norm_twelve, one_mul, norm_pow, norm_neg, norm_one, max_comm]
  · rw [hn]
    exact max_le hge.1 hge.2

/-! ## One principal term is strictly largest -/

theorem ultra_norm_add_of_lt {x y : C7} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

/-- Three principal terms with pairwise different nonzero norms, `x₁ ≠ 0`, an error below
`max(‖x₁‖, ‖x₂‖)` and a second error below `‖x₃‖` (zero when `x₃ = 0`) cannot sum to zero. -/
theorem sum_ne_zero_of_unique {x1 x2 x3 e1 e2 : C7} (h1 : x1 ≠ 0)
    (h12 : x2 ≠ 0 → ‖x1‖ ≠ ‖x2‖) (h13 : x3 ≠ 0 → ‖x1‖ ≠ ‖x3‖)
    (h23 : x2 ≠ 0 → x3 ≠ 0 → ‖x2‖ ≠ ‖x3‖) (he1 : ‖e1‖ < max ‖x1‖ ‖x2‖)
    (he2 : x3 ≠ 0 → ‖e2‖ < ‖x3‖) (he2' : x3 = 0 → e2 = 0) :
    x1 + x2 + x3 + e1 + e2 ≠ 0 := by
  have hx1 : 0 < ‖x1‖ := norm_pos_iff.mpr h1
  intro hsum
  rcases max_choice (max ‖x1‖ ‖x2‖) ‖x3‖ with hm | hm
  · rcases max_choice ‖x1‖ ‖x2‖ with hm' | hm'
    · -- `x₁` is largest
      have hle2 : ‖x2‖ ≤ ‖x1‖ := (le_max_right _ _).trans hm'.le
      have hle3 : ‖x3‖ ≤ ‖x1‖ := (le_max_right _ _).trans (hm.le.trans hm'.le)
      have hl2 : ‖x2‖ < ‖x1‖ := by
        by_cases hx2 : x2 = 0
        · rw [hx2, norm_zero]; exact hx1
        · exact lt_of_le_of_ne hle2 (h12 hx2).symm
      have hl3 : ‖x3‖ < ‖x1‖ := by
        by_cases hx3 : x3 = 0
        · rw [hx3, norm_zero]; exact hx1
        · exact lt_of_le_of_ne hle3 (h13 hx3).symm
      have hle1 : ‖e1‖ < ‖x1‖ := he1.trans_le hm'.le
      have hle2' : ‖e2‖ < ‖x1‖ := by
        by_cases hx3 : x3 = 0
        · rw [he2' hx3, norm_zero]; exact hx1
        · exact (he2 hx3).trans hl3
      have hrest : ‖x2 + x3 + e1 + e2‖ < ‖x1‖ :=
        ultra_add_lt (ultra_add_lt (ultra_add_lt hl2 hl3) hle1) hle2'
      have e : x1 + x2 + x3 + e1 + e2 = x1 + (x2 + x3 + e1 + e2) := by ring
      rw [e] at hsum
      have := ultra_norm_add_of_lt hrest
      rw [hsum, norm_zero] at this
      linarith
    · -- `x₂` is largest
      have hle1 : ‖x1‖ ≤ ‖x2‖ := (le_max_left _ _).trans hm'.le
      have hx2 : x2 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hle1
        linarith
      have hpos : 0 < ‖x2‖ := norm_pos_iff.mpr hx2
      have hle3 : ‖x3‖ ≤ ‖x2‖ := (le_max_right _ _).trans (hm.le.trans hm'.le)
      have hl1 : ‖x1‖ < ‖x2‖ := lt_of_le_of_ne hle1 (h12 hx2)
      have hl3 : ‖x3‖ < ‖x2‖ := by
        by_cases hx3 : x3 = 0
        · rw [hx3, norm_zero]; exact hpos
        · exact lt_of_le_of_ne hle3 (h23 hx2 hx3).symm
      have hle1' : ‖e1‖ < ‖x2‖ := he1.trans_le hm'.le
      have hle2' : ‖e2‖ < ‖x2‖ := by
        by_cases hx3 : x3 = 0
        · rw [he2' hx3, norm_zero]; exact hpos
        · exact (he2 hx3).trans hl3
      have hrest : ‖x1 + x3 + e1 + e2‖ < ‖x2‖ :=
        ultra_add_lt (ultra_add_lt (ultra_add_lt hl1 hl3) hle1') hle2'
      have e : x1 + x2 + x3 + e1 + e2 = x2 + (x1 + x3 + e1 + e2) := by ring
      rw [e] at hsum
      have := ultra_norm_add_of_lt hrest
      rw [hsum, norm_zero] at this
      linarith
  · -- `x₃` is largest
    have hle1 : ‖x1‖ ≤ ‖x3‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hm.le
    have hle2 : ‖x2‖ ≤ ‖x3‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hm.le
    have hx3 : x3 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hle1
      linarith
    have hpos : 0 < ‖x3‖ := norm_pos_iff.mpr hx3
    have hl1 : ‖x1‖ < ‖x3‖ := lt_of_le_of_ne hle1 (h13 hx3)
    have hl2 : ‖x2‖ < ‖x3‖ := by
      by_cases hx2 : x2 = 0
      · rw [hx2, norm_zero]; exact hpos
      · exact lt_of_le_of_ne hle2 (h23 hx2 hx3)
    have hle1' : ‖e1‖ < ‖x3‖ := he1.trans_le (max_le hl1.le hl2.le)
    have hrest : ‖x1 + x2 + e1 + e2‖ < ‖x3‖ :=
      ultra_add_lt (ultra_add_lt (ultra_add_lt hl1 hl2) hle1') (he2 hx3)
    have e : x1 + x2 + x3 + e1 + e2 = x3 + (x1 + x2 + e1 + e2) := by ring
    rw [e] at hsum
    have := ultra_norm_add_of_lt hrest
    rw [hsum, norm_zero] at this
    linarith

/-! ## The chart is empty -/

/-- **Section 11.21.** No nonunit place has `0 < α < 2s` with `u`, `u + w`, `w` nonintegral. -/
theorem chart1_absurd {s : ℕ} {u w : ℝ} {h v U τ : C7} (sB sC r : ℚ_[7])
    (hh : ‖h‖ = (7 : ℝ) ^ (-(s : ℝ))) (hτ : ‖τ‖ ≤ 1) (hvw : ‖v‖ = (7 : ℝ) ^ (-w))
    (hz : ‖h * v * U‖ = (7 : ℝ) ^ (-u)) (hw : 0 < w) (hα0 : 0 < u - w) (hα2 : u - w < 2 * s)
    (hu : ∀ k : ℤ, u ≠ k) (hupw : ∀ k : ℤ, u + w ≠ k) (hwk : ∀ k : ℤ, w ≠ k)
    (heq : Pfree v U h (1 + (τ - 1) * v) (U * (1 + (τ - 1) * v) - h) (ιQ sB) (ιQ sC) -
      ιQ r * h * v * (U * (1 + (τ - 1) * v) - h) ^ 3 = 0) : False := by
  have hU : U ≠ 0 := by
    rintro rfl
    rw [mul_zero, norm_zero] at hz
    linarith [rpow7_pos (-u)]
  have hE := chart1_eq v U h τ (ιQ sB) (ιQ sC) (ιQ r) hU heq
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = u - w := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : C7, t = h * U := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : C7, R = h / U := ⟨_, rfl⟩
  rw [← htdef, ← hRdef] at hE
  have hα0' : 0 < α := by rw [hαdef]; exact hα0
  have hα2' : α < 2 * (s : ℝ) := by rw [hαdef]; exact hα2
  -- the valuations of `t` and `R`
  have hpw : 0 < (7 : ℝ) ^ (-w) := rpow7_pos _
  have ht : ‖t‖ = (7 : ℝ) ^ (-α) := by
    have e1 : ‖h * v * U‖ = (7 : ℝ) ^ (-w) * ‖t‖ := by
      rw [htdef, norm_mul, norm_mul, norm_mul, hvw]
      ring
    have e2 : (7 : ℝ) ^ (-w) * 7 ^ (-α) = 7 ^ (-u) := by
      rw [rpow7_mul]
      congr 1
      rw [hαdef]
      ring
    exact mul_left_cancel₀ hpw.ne' (e1.symm.trans (hz.trans e2.symm))
  have hR : ‖R‖ = (7 : ℝ) ^ (-(2 * (s : ℝ) - α)) := by
    have e0 : R * t = h ^ 2 := by
      rw [hRdef, htdef]
      field_simp
    have e1 : ‖R‖ * ‖t‖ = ‖h‖ ^ 2 := by rw [← norm_mul, ← norm_pow, e0]
    rw [hh, ht, rpow7_npow] at e1
    have e2 : (7 : ℝ) ^ (-(2 * (s : ℝ) - α)) * 7 ^ (-α) = 7 ^ (-(((2 : ℕ) : ℝ) * s)) := by
      rw [rpow7_mul]
      congr 1
      push_cast
      ring
    exact mul_right_cancel₀ (rpow7_pos _).ne' (e1.trans e2.symm)
  have hv1 : ‖v‖ < 1 := by rw [hvw]; exact rpow7_lt_one hw
  have hR1 : ‖R‖ < 1 := by rw [hR]; exact rpow7_lt_one (by linarith)
  -- the shifts and the scalar
  obtain ⟨b0, hB, hB', hB0⟩ := exists_val7 sB
  obtain ⟨c0, hC, hC', hC0⟩ := exists_val7 sC
  obtain ⟨r0, -, hr', -⟩ := exists_val7 r
  -- the five summands
  obtain ⟨p1, hp1def⟩ : ∃ p : C7, p = 12 * ιQ sB ^ 2 - 1 := ⟨_, rfl⟩
  obtain ⟨p2, hp2def⟩ : ∃ p : C7, p = 12 * t * v ^ 2 * ιQ sC ^ 2 := ⟨_, rfl⟩
  obtain ⟨p3, hp3def⟩ : ∃ p : C7, p = -(24 * ιQ r * t * v) := ⟨_, rfl⟩
  obtain ⟨e1, he1def⟩ : ∃ e : C7, e = E24 h t R v τ (ιQ sB) (ιQ sC) := ⟨_, rfl⟩
  obtain ⟨e2, he2def⟩ : ∃ e : C7, e = p3 * ((1 + (τ - 1) * v - R) ^ 3 - 1) := ⟨_, rfl⟩
  have hsum : p1 + p2 + p3 + e1 + e2 = 0 := by
    rw [he2def, hp1def, hp2def, hp3def, he1def]
    linear_combination hE
  -- norms of the principal terms
  have hFB : ‖p1‖ = max 1 ((7 : ℝ) ^ (-(2 * (b0 : ℝ)))) := by
    rw [hp1def, norm_twelve_sq_sub_one]
    by_cases hsB : sB = 0
    · rw [hsB, map_zero, norm_zero, hB0 hsB]
      norm_num
    · rw [hB' hsB, rpow7_npow]
      norm_num
  have hA : ‖p1‖ = (7 : ℝ) ^ (-((min 0 (2 * b0) : ℤ) : ℝ)) := by
    rw [hFB, show ((min 0 (2 * b0) : ℤ) : ℝ) = min 0 (2 * (b0 : ℝ)) by simp, rpow7_min,
      neg_zero, Real.rpow_zero]
  have hp1pos : 1 ≤ ‖p1‖ := by rw [hFB]; exact le_max_left _ _
  have hn2 : sC ≠ 0 → ‖p2‖ = (7 : ℝ) ^ (-(u + w + 2 * (c0 : ℝ))) := by
    intro hsC
    rw [hp2def, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, C7.norm_twelve, one_mul, ht,
      hvw, hC' hsC, rpow7_npow, rpow7_npow, rpow7_mul, rpow7_mul]
    congr 1
    rw [hαdef]
    push_cast
    ring
  have hn3 : r ≠ 0 → ‖p3‖ = (7 : ℝ) ^ (-(u + (r0 : ℝ))) := by
    intro hr0
    rw [hp3def, norm_neg, norm_mul, norm_mul, norm_mul, C7.norm_24, one_mul, hr' hr0, ht, hvw,
      rpow7_mul, rpow7_mul]
    congr 1
    rw [hαdef]
    ring
  -- the error terms
  have he1 : ‖e1‖ < max ‖p1‖ ‖p2‖ := by
    have hlt := norm_E24_lt (h := h) (t := t) (R := R) (v := v) (τ := τ) (B := ιQ sB)
      (C := ιQ sC) (s := s) (α := α) (w := w) (b0 := b0) (c0 := c0) hα0' hα2' hw hh ht hR hvw
      hτ hB hC
    rw [← he1def] at hlt
    refine hlt.trans_le ?_
    rw [rpow7_min, rpow7_min, neg_zero, Real.rpow_zero]
    refine max_le (max_le (hp1pos.trans (le_max_left _ _)) ?_) ?_
    · exact ((le_max_right _ _).trans hFB.symm.le).trans (le_max_left _ _)
    · by_cases hsC : sC = 0
      · rw [hC0 hsC]
        refine le_trans (le_of_lt ?_) (hp1pos.trans (le_max_left _ _))
        exact rpow7_lt_one (by push_cast; linarith)
      · rw [hn2 hsC]
        refine le_trans (le_of_eq ?_) (le_max_right _ _)
        congr 1
        rw [hαdef]
        ring
  have hθ : ‖(1 + (τ - 1) * v - R) ^ 3 - 1‖ < 1 := by
    have hsmall : ‖(1 + (τ - 1) * v - R) - 1‖ < 1 := by
      have e : (1 + (τ - 1) * v - R) - 1 = (τ - 1) * v + -R := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul]
        have hτ1 : ‖τ - 1‖ ≤ 1 := by
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le hτ (le_of_eq (by rw [norm_neg, norm_one])))
        calc ‖τ - 1‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hτ1 (norm_nonneg _)
          _ < 1 := by rw [one_mul]; exact hv1
      · rw [norm_neg]
        exact hR1
    exact (norm_pow_sub_one_le hsmall 3).trans_lt hsmall
  have he2 : p3 ≠ 0 → ‖e2‖ < ‖p3‖ := by
    intro hp3
    rw [he2def, norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hp3) hθ
  have he2' : p3 = 0 → e2 = 0 := by
    intro hp3
    rw [he2def, hp3, zero_mul]
  -- pairwise different norms
  have hsC_of : p2 ≠ 0 → sC ≠ 0 := by
    intro hne hsC
    apply hne
    rw [hp2def, hsC, map_zero]
    ring
  have hr_of : p3 ≠ 0 → r ≠ 0 := by
    intro hne hr0
    apply hne
    rw [hp3def, hr0, map_zero]
    ring
  have h12 : p2 ≠ 0 → ‖p1‖ ≠ ‖p2‖ := by
    intro hne heq'
    rw [hA, hn2 (hsC_of hne)] at heq'
    have := rpow7_inj heq'
    exact hupw (min 0 (2 * b0) - 2 * c0) (by push_cast at this ⊢; linarith)
  have h13 : p3 ≠ 0 → ‖p1‖ ≠ ‖p3‖ := by
    intro hne heq'
    rw [hA, hn3 (hr_of hne)] at heq'
    have := rpow7_inj heq'
    exact hu (min 0 (2 * b0) - r0) (by push_cast at this ⊢; linarith)
  have h23 : p2 ≠ 0 → p3 ≠ 0 → ‖p2‖ ≠ ‖p3‖ := by
    intro hne2 hne3 heq'
    rw [hn2 (hsC_of hne2), hn3 (hr_of hne3)] at heq'
    have := rpow7_inj heq'
    exact hwk (r0 - 2 * c0) (by push_cast at this ⊢; linarith)
  have hp10 : p1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hp1pos
    linarith
  exact sum_ne_zero_of_unique hp10 h12 h13 h23 he1 he2 he2' hsum

end NahmDR.Chart1
