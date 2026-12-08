import NahmDR.TData
import NahmDR.UPlace

/-!
# The integral determinant boundary: the point estimate

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma
`canx:close:lem:det` (`v₇(h) > 0`, `τ ∈ ℤ₇`), first half.

At a point of `ℂ₇` where `H = 1 + X` is a unit, `τ` and `τ - 1` are units, `‖h‖ < 1` and
`0 < ‖D‖ < 1`, suppose `λ₁ = r` and `λ₂ = λ₃ = 0`. Put `W = HC + hB`, `d = ‖D‖`, `b = ‖B‖`,
`ν = ‖W‖`, and `q = τ(τ - 1)`. In the paper's valuations `δ = v(D)`, `k = -v₇(B)`, `κ = -v(V)`,
so `b d² < 1` is `k < 2δ` and `ν d ≤ 1` is `κ ≤ δ`.

**Statement (`tpoint_bounds`).** `1 < ‖B‖`, `‖C‖ < ‖B‖` and `‖2Hr - B²‖ < ‖B‖²`. In particular
`‖r‖ = ‖B‖²` and `H ≡ B²/(2r)` modulo the maximal ideal, the same residue at every such point.

**Proof.** `TData` writes `H^{4j} Ψⱼ` as `∑_ℓ D^ℓ Rⱼ[ℓ]` plus an explicit part, where every term
`c hⁱ τᶠ Bᵘ Wᵛ Hᵉ` of `Rⱼ[ℓ]` has `ℓ ≥ 2u + v`; its norm is at most `d^ℓ ‖h‖ⁱ bᵘ νᵛ`.

* If `b d² < 1` and `ν d ≤ 1`, every remainder term of `Ψ₂, Ψ₃` has norm `< 1` (`caseI_lt`), so
  with `s = DW/(H²q)` (`‖s‖ ≤ 1`) the principal parts give `‖p₂(s)‖ < 1` and `‖p₃(s)‖ < 1`, where
  `p₂ = 15 - 30s + 24s² - 8s³` and `p₃ = 1105 - 2160s + 1800s² - 768s³ + 144s⁴`. But
  `p₃ + 18 s p₂ = 6 + 7(157 - 270s + 180s² - 48s³)` (`p23_absurd`). (In the paper's variable
  `t = -6s` these are `P₂, P₃` and `P₃ - tP₂ ≡ 5`.)
* If `ν d > 1` and `b d < ν`, the term `-H⁸q(DW)³/6` of `H⁸Ψ₂` has norm `(νd)³` and every other
  term is smaller (`caseII_lt`), so `Ψ₂ ≠ 0`.

Hence `b d² ≥ 1` and `ν ≤ b d`, which is `k ≥ max(2δ, κ + δ)`. Then every remainder term of `Ψ₁`
is below `b²d³` (`psi1_lt`), and `H⁴D³r = (remainder) + D³B²H³/2` gives `‖Hr - B²/2‖ < b²`.
Finally `HC = W - hB` with `ν ≤ bd < b` and `‖hB‖ < b`.
-/

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Chart1 NahmDR.Chart2 NahmDR.Excl7
  NahmDR.UPlace NahmDR.Calc NahmDR.QPoly NahmDR.TData

namespace NahmDR.TPoint

/-! ## Real inequalities for one term -/

theorem prod4_lt_one {a b c e : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (h : a < 1 ∨ b < 1 ∨ c < 1 ∨ e < 1) : a * b * c * e < 1 := by
  have hab : a * b ≤ 1 := mul_le_one₀ ha1 hb0 hb1
  have habc : a * b * c ≤ 1 := mul_le_one₀ hab hc0 hc1
  rcases h with h | h | h | h
  · have hbce : b * c * e ≤ 1 := mul_le_one₀ (mul_le_one₀ hb1 hc0 hc1) he0 he1
    calc a * b * c * e = a * (b * c * e) := by ring
      _ < 1 := mul_lt_one_of_nonneg_of_lt_one_left ha0 h hbce
  · have hace : a * (c * e) ≤ 1 := mul_le_one₀ ha1 (mul_nonneg hc0 he0) (mul_le_one₀ hc1 he0 he1)
    calc a * b * c * e = b * (a * (c * e)) := by ring
      _ < 1 := mul_lt_one_of_nonneg_of_lt_one_left hb0 h hace
  · calc a * b * c * e = c * (a * b * e) := by ring
      _ < 1 := mul_lt_one_of_nonneg_of_lt_one_left hc0 h (mul_le_one₀ hab he0 he1)
  · exact mul_lt_one_of_nonneg_of_lt_one_right habc he0 h

/-- **Case `k < 2δ`, `κ ≤ δ`.** A non-principal term with `ℓ ≥ 2u + v` has norm `< 1`. -/
theorem caseI_lt {d η b ν : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hb0 : 0 ≤ b) (hν0 : 0 ≤ ν) (hbd : b * d ^ 2 < 1) (hνd : ν * d ≤ 1) {l i u v : ℕ}
    (hl : 2 * u + v ≤ l) (hnp : ¬ (i = 0 ∧ u = 0 ∧ l = v)) :
    d ^ l * η ^ i * b ^ u * ν ^ v < 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = 2 * u + v + k := ⟨l - (2 * u + v), by omega⟩
  have e : d ^ (2 * u + v + k) * η ^ i * b ^ u * ν ^ v =
      (b * d ^ 2) ^ u * (ν * d) ^ v * d ^ k * η ^ i := by ring
  rw [e]
  have h1 : 0 ≤ b * d ^ 2 := by positivity
  have h2 : 0 ≤ ν * d := by positivity
  refine prod4_lt_one (pow_nonneg h1 u) (pow_le_one₀ h1 hbd.le) (pow_nonneg h2 v)
    (pow_le_one₀ h2 hνd) (pow_nonneg hd0 k) (pow_le_one₀ hd0 hd1.le) (pow_nonneg hη0 i)
    (pow_le_one₀ hη0 hη1.le) ?_
  by_cases hi : i = 0
  · by_cases hu : u = 0
    · right; right; left
      have hk : k ≠ 0 := by
        rintro rfl
        exact hnp ⟨hi, hu, by omega⟩
      exact pow_lt_one₀ hd0 hd1 hk
    · left
      exact pow_lt_one₀ h1 hbd hu
  · right; right; right
    exact pow_lt_one₀ hη0 hη1 hi

/-- **Case `κ > δ`, `k < κ + δ`.** A non-principal term with `ℓ ≥ 2u + v` and `u + v ≤ 3` has
norm `< (νd)³`. -/
theorem caseII_lt {d η b ν : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hb0 : 0 ≤ b) (hA : 1 < ν * d) (hbν : b * d < ν) {l i u v : ℕ} (hl : 2 * u + v ≤ l)
    (huv : u + v ≤ 3) (hnp : ¬ (i = 0 ∧ u = 0 ∧ l = v)) :
    d ^ l * η ^ i * b ^ u * ν ^ v < (ν * d) ^ 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = 2 * u + v + k := ⟨l - (2 * u + v), by omega⟩
  have e : d ^ (2 * u + v + k) * η ^ i * b ^ u * ν ^ v =
      (b * d ^ 2) ^ u * (ν * d) ^ v * (d ^ k * η ^ i) := by ring
  rw [e]
  have hA0 : 0 < ν * d := by linarith
  have h1 : 0 ≤ b * d ^ 2 := by positivity
  have hbA : b * d ^ 2 < ν * d := by
    have := mul_lt_mul_of_pos_right hbν hd0
    nlinarith
  have hQ0 : 0 ≤ d ^ k * η ^ i := by positivity
  have hQ1 : d ^ k * η ^ i ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ hd0.le hd1.le) (pow_nonneg hη0 i) (pow_le_one₀ hη0 hη1.le)
  have hAuv : (ν * d) ^ (u + v) ≤ (ν * d) ^ 3 := pow_le_pow_right₀ hA.le huv
  by_cases hu : u = 0
  · subst hu
    have hQ : d ^ k * η ^ i < 1 := by
      by_cases hi : i = 0
      · have hk : k ≠ 0 := by
          rintro rfl
          exact hnp ⟨hi, rfl, by omega⟩
        subst hi
        rw [pow_zero, mul_one]
        exact pow_lt_one₀ hd0.le hd1 hk
      · exact mul_lt_one_of_nonneg_of_lt_one_right (pow_le_one₀ hd0.le hd1.le) (pow_nonneg hη0 i)
          (pow_lt_one₀ hη0 hη1 hi)
    rw [pow_zero, one_mul]
    have hAv : (ν * d) ^ v ≤ (ν * d) ^ 3 := by simpa using hAuv
    have h3 : 0 < (ν * d) ^ 3 := by positivity
    calc (ν * d) ^ v * (d ^ k * η ^ i) ≤ (ν * d) ^ 3 * (d ^ k * η ^ i) :=
          mul_le_mul_of_nonneg_right hAv hQ0
      _ < (ν * d) ^ 3 * 1 := mul_lt_mul_of_pos_left hQ h3
      _ = (ν * d) ^ 3 := mul_one _
  · have hlt : (b * d ^ 2) ^ u < (ν * d) ^ u := pow_lt_pow_left₀ hbA h1 hu
    calc (b * d ^ 2) ^ u * (ν * d) ^ v * (d ^ k * η ^ i) ≤ (b * d ^ 2) ^ u * (ν * d) ^ v :=
          mul_le_of_le_one_right (by positivity) hQ1
      _ < (ν * d) ^ u * (ν * d) ^ v := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = (ν * d) ^ (u + v) := (pow_add _ u v).symm
      _ ≤ (ν * d) ^ 3 := hAuv

/-- **After the two cases.** If `b d² ≥ 1` and `ν ≤ b d`, a term with `ℓ ≥ 2u + v`, `u ≤ 1` and
`u + v ≤ 2` has norm `< b² d³`. -/
theorem psi1_lt {d η b ν : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hν0 : 0 ≤ ν) (hb : 1 ≤ b * d ^ 2) (hν : ν ≤ b * d) {l i u v : ℕ} (hl : 2 * u + v ≤ l)
    (huv : u + v ≤ 2) : d ^ l * η ^ i * b ^ u * ν ^ v < b ^ 2 * d ^ 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = 2 * u + v + k := ⟨l - (2 * u + v), by omega⟩
  have hb0 : 0 < b := by
    by_contra hb'
    push_neg at hb'
    nlinarith [pow_pos hd0 2]
  have hB1 : 1 ≤ b * d ^ 2 := hb
  calc d ^ (2 * u + v + k) * η ^ i * b ^ u * ν ^ v
      ≤ d ^ (2 * u + v) * 1 * b ^ u * (b * d) ^ v := by
        have hdk : d ^ (2 * u + v + k) ≤ d ^ (2 * u + v) :=
          pow_le_pow_of_le_one hd0.le hd1.le (by omega)
        have hηi : η ^ i ≤ 1 := pow_le_one₀ hη0 hη1
        have hνv : ν ^ v ≤ (b * d) ^ v := pow_le_pow_left₀ hν0 hν v
        gcongr
    _ = (b * d ^ 2) ^ (u + v) := by ring
    _ ≤ (b * d ^ 2) ^ 2 := pow_le_pow_right₀ hB1 huv
    _ = b ^ 2 * d ^ 3 * d := by ring
    _ < b ^ 2 * d ^ 3 * 1 := mul_lt_mul_of_pos_left hd1 (by positivity)
    _ = b ^ 2 * d ^ 3 := mul_one _

/-! ## Norms of the stored terms -/

/-- What the Boolean check `termOK` says. -/
theorem termOK_spec {j l : ℕ} {t : Mon × ℚ} (h : termOK j l t = true) :
    ¬ 7 ∣ t.2.den ∧ t.1.getD 1 0 ≤ 4 ∧ t.1.getD 3 0 ≤ 20 ∧
      2 * t.1.getD 6 0 + t.1.getD 1 0 ≤ l ∧
      (j = 1 → t.1.getD 6 0 ≤ 1 ∧ t.1.getD 6 0 + t.1.getD 1 0 ≤ 2) ∧
      (j ≠ 1 → ¬ (t.1.getD 4 0 = 0 ∧ t.1.getD 6 0 = 0 ∧ l = t.1.getD 1 0)) ∧
      (j = 2 → t.1.getD 6 0 + t.1.getD 1 0 ≤ 3) := by
  unfold termOK at h
  split_ifs at h with hj
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨h1, h2, h3, h4, fun _ => h5, fun h' => absurd hj h', fun h' => by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩ := h
    refine ⟨h1, h2, h3, h4, fun h' => absurd h' hj, fun _ => h5, fun h' => ?_⟩
    rcases h6 with h6 | h6
    · exact absurd h' h6
    · exact h6

theorem norm_ratCast_le_one {c : ℚ} (hc : ¬ 7 ∣ c.den) : ‖algebraMap ℚ C7 c‖ ≤ 1 := by
  rw [algebraMap_F, ← map_ratCast ιQ, norm_ιQ]
  exact Padic.norm_rat_le_one hc

/-- The norm of one stored term after substitution, times `x^ℓ`. -/
theorem norm_term_le {w : ℕ → C7} {x : C7} (hτ : ‖w 5‖ ≤ 1) (hH : ‖1 + w 2‖ = 1) {c : ℚ}
    (hc : ¬ 7 ∣ c.den) (l i f u v e : ℕ) :
    ‖x ^ l * (algebraMap ℚ C7 c * (w 4 ^ i * w 5 ^ f * w 6 ^ u) *
        (eval w Wq ^ v * (1 + w 2) ^ e))‖ ≤
      ‖x‖ ^ l * ‖w 4‖ ^ i * ‖w 6‖ ^ u * ‖eval w Wq‖ ^ v := by
  have hc1 := norm_ratCast_le_one hc
  have hf : ‖w 5‖ ^ f ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ
  have hcf : ‖algebraMap ℚ C7 c‖ * ‖w 5‖ ^ f ≤ 1 := mul_le_one₀ hc1 (by positivity) hf
  simp only [norm_mul, norm_pow, hH, one_pow, mul_one]
  calc _ = (‖x‖ ^ l * ‖w 4‖ ^ i * ‖w 6‖ ^ u * ‖eval w Wq‖ ^ v) *
          (‖algebraMap ℚ C7 c‖ * ‖w 5‖ ^ f) := by ring
    _ ≤ (‖x‖ ^ l * ‖w 4‖ ^ i * ‖w 6‖ ^ u * ‖eval w Wq‖ ^ v) * 1 := by gcongr
    _ = _ := mul_one _

theorem list_sum_mul_left {α : Type*} (L : List α) (a : C7) (f : α → C7) :
    (L.map fun t => a * f t).sum = a * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons t L ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, mul_add]

/-- **The remainder is small when every term is.** -/
theorem norm_hval_lt {w : ℕ → C7} {x : C7} {M : ℝ} (hM : 0 < M) (j : ℕ)
    (hterm : ∀ l t, termOK j l t = true →
      ‖x ^ l * (algebraMap ℚ C7 t.2 *
        (w 4 ^ t.1.getD 4 0 * w 5 ^ t.1.getD 5 0 * w 6 ^ t.1.getD 6 0) *
        (eval w Wq ^ t.1.getD 1 0 * (1 + w 2) ^ t.1.getD 3 0))‖ < M) :
    ∀ (R : List QPoly) (n : ℕ), listOK j n R = true →
      ‖x ^ n * hval x ((R.map subWH).map (eval w))‖ < M
  | [], n, _ => by simpa [hval] using hM
  | g :: R, n, hok => by
    simp only [listOK, Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨hg, hR⟩ := hok
    have ih := norm_hval_lt hM j hterm R (n + 1) hR
    have hrange : ∀ t ∈ g, t.1.getD 1 0 ≤ 4 ∧ t.1.getD 3 0 ≤ 20 := fun t ht => by
      obtain ⟨-, h2, h3, -⟩ := termOK_spec (hg t ht)
      exact ⟨h2, h3⟩
    rw [List.map_cons, List.map_cons, hval, mul_add]
    have e2 : x ^ n * (x * hval x ((R.map subWH).map (eval w))) =
        x ^ (n + 1) * hval x ((R.map subWH).map (eval w)) := by ring
    rw [e2]
    refine (C7.isNonarchimedean _ _).trans_lt (max_lt ?_ ih)
    rw [eval_subWH w g hrange, ← list_sum_mul_left]
    exact norm_list_sum_lt2 hM fun t ht => hterm n t (hg t ht)

/-! ## The principal parts -/

theorem norm_int_le_one (z : ℤ) : ‖(z : C7)‖ ≤ 1 := by
  have h := norm_ratCast_le_one (c := (z : ℚ)) (by simp)
  rwa [algebraMap_F, Rat.cast_intCast] at h

theorem norm_nat_le_one (n : ℕ) : ‖(n : C7)‖ ≤ 1 := by
  have h := norm_ratCast_le_one (c := (n : ℚ)) (by simp)
  rwa [algebraMap_F, Rat.cast_natCast] at h

/-- `p₂(s)` and `p₃(s)` cannot both be small on the closed unit disc. -/
theorem p23_absurd {s : C7} (hs : ‖s‖ ≤ 1)
    (h2 : ‖15 - 30 * s + 24 * s ^ 2 - 8 * s ^ 3‖ < 1)
    (h3 : ‖1105 - 2160 * s + 1800 * s ^ 2 - 768 * s ^ 3 + 144 * s ^ 4‖ < 1) : False := by
  have hk : ∀ (z : ℤ) (n : ℕ), ‖(z : C7) * s ^ n‖ ≤ 1 := fun z n => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (norm_int_le_one z) (by positivity) (pow_le_one₀ (norm_nonneg _) hs)
  have hQ : ‖((157 : ℤ) : C7) * s ^ 0 + ((-270 : ℤ) : C7) * s ^ 1 + ((180 : ℤ) : C7) * s ^ 2 +
      ((-48 : ℤ) : C7) * s ^ 3‖ ≤ 1 :=
    ultra_add_le (ultra_add_le (ultra_add_le (hk _ _) (hk _ _)) (hk _ _)) (hk _ _)
  have h7Q : ‖(7 : C7) * (((157 : ℤ) : C7) * s ^ 0 + ((-270 : ℤ) : C7) * s ^ 1 +
      ((180 : ℤ) : C7) * s ^ 2 + ((-48 : ℤ) : C7) * s ^ 3)‖ < 1 := by
    rw [norm_mul, C7.norm_seven]
    calc (7 : ℝ)⁻¹ * _ ≤ 7⁻¹ * 1 := by gcongr
      _ < 1 := by norm_num
  have h18 : ‖(18 : C7) * s * (15 - 30 * s + 24 * s ^ 2 - 8 * s ^ 3)‖ < 1 := by
    rw [norm_mul, norm_mul]
    have h18' : ‖(18 : C7)‖ ≤ 1 := by
      have := norm_int_le_one 18
      simpa using this
    calc ‖(18 : C7)‖ * ‖s‖ * ‖15 - 30 * s + 24 * s ^ 2 - 8 * s ^ 3‖
        ≤ 1 * 1 * ‖15 - 30 * s + 24 * s ^ 2 - 8 * s ^ 3‖ := by gcongr
      _ < 1 := by rw [one_mul, one_mul]; exact h2
  have e : (6 : C7) = (1105 - 2160 * s + 1800 * s ^ 2 - 768 * s ^ 3 + 144 * s ^ 4) +
      (18 : C7) * s * (15 - 30 * s + 24 * s ^ 2 - 8 * s ^ 3) +
      -((7 : C7) * (((157 : ℤ) : C7) * s ^ 0 + ((-270 : ℤ) : C7) * s ^ 1 +
        ((180 : ℤ) : C7) * s ^ 2 + ((-48 : ℤ) : C7) * s ^ 3)) := by
    push_cast
    ring
  have h6 : ‖(6 : C7)‖ < 1 := by
    rw [e]
    refine (C7.isNonarchimedean _ _).trans_lt (max_lt ?_ ?_)
    · exact (C7.isNonarchimedean _ _).trans_lt (max_lt h3 h18)
    · rwa [norm_neg]
  have h6' : ‖(6 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 6) (by decide)
  linarith

/-! ## The point -/

theorem wU_apply {X Y h τ B C : C7} :
    wU X Y h τ B C 2 = X ∧ wU X Y h τ B C 3 = Y ∧ wU X Y h τ B C 4 = h ∧
      wU X Y h τ B C 5 = τ ∧ wU X Y h τ B C 6 = B ∧ wU X Y h τ B C 7 = C := by
  simp [wU]

section Point

variable {w : ℕ → C7} {X Y h τ B C : C7}

/-- `Ψ₁, Ψ₂` from the calculator at a point. -/
theorem ev_canPsi (w2 : w 2 = X) (w3 : w 3 = Y) (w4 : w 4 = h) (w5 : w 5 = τ) (w6 : w 6 = B)
    (w7 : w 7 = C) (hD : hessDet 1 (-h) τ X Y ≠ 0) {j : ℕ} (hj : j ≤ 2) :
    eval w (get UData.canPsi j) = Psi 1 (-h) τ B C X Y j := by
  have e1 : eval w (const 8 1) = 1 := by simp [eval_const]
  have e2 : eval w (neg (var 8 4)) = -h := by simp [eval_neg, eval_var, w4]
  have hD' : hessDet (eval w (const 8 1)) (eval w (neg (var 8 4))) (eval w (var 8 5))
      (eval w (var 8 2)) (eval w (var 8 3)) ≠ 0 := by
    simp only [e1, e2, eval_var, w2, w3, w5]
    exact hD
  have hc := PsiL_correct w 8 (const 8 1) (neg (var 8 4)) (var 8 5) (var 8 6) (var 8 7)
    (var 8 2) (var 8 3) (by decide) (by decide) (by decide) (by decide) 2 UData.can_degAll hD' hj
  simp only [e1, e2, eval_var, w2, w3, w5, w6, w7] at hc
  exact hc

/-- `Ψ₃` from the calculator at a point. -/
theorem ev_psi3 (w2 : w 2 = X) (w3 : w 3 = Y) (w4 : w 4 = h) (w5 : w 5 = τ) (w6 : w 6 = B)
    (w7 : w 7 = C) (hD : hessDet 1 (-h) τ X Y ≠ 0) :
    eval w psi3B = Psi 1 (-h) τ B C X Y 3 := by
  have e := psi3_eval w (by rw [w2, w3, w4, w5]; exact hD)
  rw [w2, w3, w4, w5, w6, w7] at e
  exact e

/-- The value of `tf R` at a point. -/
theorem ev_tf (w2 : w 2 = X) (w3 : w 3 = Y) (w4 : w 4 = h) (w5 : w 5 = τ) (R : List QPoly) :
    eval w (tf R) = hval (hessDet 1 (-h) τ X Y) ((R.map subWH).map (eval w)) := by
  rw [tf, eval_hornerL]
  congr 1
  rw [Dq, eval_hessQ]
  simp [eval_const, eval_neg, eval_var, w2, w3, w4, w5]


theorem eval_eq_of_sub_nil {w : ℕ → C7} {a b : QPoly} (h : sub a b = []) :
    eval w a = eval w b := by
  have := congrArg (eval w) h
  rwa [eval_sub, eval_nil, sub_eq_zero] at this

/-- **The three boundary forms at a point.** -/
theorem forms (w2 : w 2 = X) (w3 : w 3 = Y) (w4 : w 4 = h) (w5 : w 5 = τ) (w6 : w 6 = B)
    (w7 : w 7 = C) (hD : hessDet 1 (-h) τ X Y ≠ 0) :
    (1 + X) ^ 4 * Psi 1 (-h) τ B C X Y 1 =
        hval (hessDet 1 (-h) τ X Y) ((R1.map subWH).map (eval w)) + eval w S1Q ∧
      (1 + X) ^ 8 * Psi 1 (-h) τ B C X Y 2 =
        hval (hessDet 1 (-h) τ X Y) ((R2.map subWH).map (eval w)) + eval w P2Q ∧
      (1 + X) ^ 12 * Psi 1 (-h) τ B C X Y 3 =
        hval (hessDet 1 (-h) τ X Y) ((R3.map subWH).map (eval w)) + eval w P3Q := by
  obtain ⟨t1, t2, t3⟩ := tid
  have eH : eval w H1 = 1 + X := by rw [eval_H1, w2]
  have k1 := eval_eq_of_sub_nil (w := w) t1
  have k2 := eval_eq_of_sub_nil (w := w) t2
  have k3 := eval_eq_of_sub_nil (w := w) t3
  rw [eval_mul, eval_pow, eH, eval_add, ev_canPsi w2 w3 w4 w5 w6 w7 hD (j := 1) (by norm_num),
    ev_tf w2 w3 w4 w5] at k1
  rw [eval_mul, eval_pow, eH, eval_add, ev_canPsi w2 w3 w4 w5 w6 w7 hD (j := 2) le_rfl,
    ev_tf w2 w3 w4 w5] at k2
  rw [eval_mul, eval_pow, eH, eval_add, ev_psi3 w2 w3 w4 w5 w6 w7 hD, ev_tf w2 w3 w4 w5] at k3
  exact ⟨k1, k2, k3⟩

end Point

/-! ## The explicit parts in closed form -/

section Closed

variable {w : ℕ → C7} {X D W q B : C7}

theorem eval_S1Q (eD : eval w Dq = D) (eH : eval w H1 = 1 + X) (w6 : w 6 = B) :
    eval w S1Q = D ^ 3 * (1 / 2 * (B ^ 2 * (1 + X) ^ 3)) := by
  simp only [S1Q, eval_smul, eval_mul, eval_pow, eD, eH, eval_var, w6, algebraMap_F]
  push_cast
  ring

/-- `(1/48) H⁸ (15H⁶q⁴ - 30H⁴q³(DW) + 24H²q²(DW)² - 8q(DW)³)`. -/
noncomputable def P2c (X D W q : C7) : C7 :=
  (1 + X) ^ 8 / 48 * (15 * ((1 + X) ^ 6 * q ^ 4) - 30 * ((1 + X) ^ 4 * q ^ 3) * (D * W) +
    24 * ((1 + X) ^ 2 * q ^ 2) * (D * W) ^ 2 - 8 * q * (D * W) ^ 3)

/-- `(1/1152) H¹³q² (1105H⁸q⁴ - 2160H⁶q³(DW) + 1800H⁴q²(DW)² - 768H²q(DW)³ + 144(DW)⁴)`. -/
noncomputable def P3c (X D W q : C7) : C7 :=
  (1 + X) ^ 13 * q ^ 2 / 1152 * (1105 * ((1 + X) ^ 8 * q ^ 4) -
    2160 * ((1 + X) ^ 6 * q ^ 3) * (D * W) + 1800 * ((1 + X) ^ 4 * q ^ 2) * (D * W) ^ 2 -
    768 * ((1 + X) ^ 2 * q) * (D * W) ^ 3 + 144 * (D * W) ^ 4)

theorem eval_P2Q (eD : eval w Dq = D) (eW : eval w Wq = W) (eH : eval w H1 = 1 + X)
    (eQ : eval w qq = q) : eval w P2Q = P2c X D W q := by
  simp only [P2Q, eval_smul, eval_mul, eval_pow, eval_hornerL, List.map_cons, List.map_nil,
    eD, eW, eH, eQ, hval, algebraMap_F]
  rw [P2c]
  push_cast
  ring

set_option maxHeartbeats 800000 in
theorem eval_P3Q (eD : eval w Dq = D) (eW : eval w Wq = W) (eH : eval w H1 = 1 + X)
    (eQ : eval w qq = q) : eval w P3Q = P3c X D W q := by
  simp only [P3Q, eval_smul, eval_mul, eval_pow, eval_hornerL, List.map_cons, List.map_nil,
    eD, eW, eH, eQ, hval, algebraMap_F, eval_const]
  rw [P3c]
  push_cast
  ring

end Closed

/-! ## The three steps -/

section Steps

variable {X D W q : C7}

theorem norm_unit_of {u : C7} (hu : ‖u‖ = 1) : u ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at hu
  exact zero_ne_one hu

set_option maxHeartbeats 800000 in
/-- **Case `k < 2δ`, `κ ≤ δ`.** -/
theorem caseI_absurd (hH : ‖1 + X‖ = 1) (hq : ‖q‖ = 1) (hνd : ‖W‖ * ‖D‖ ≤ 1) {E2 E3 : C7}
    (hE2 : ‖E2‖ < 1) (hE3 : ‖E3‖ < 1) (k2 : (1 + X) ^ 8 * 0 = E2 + P2c X D W q)
    (k3 : (1 + X) ^ 12 * 0 = E3 + P3c X D W q) : False := by
  have hH0 := norm_unit_of hH
  have hq0 := norm_unit_of hq
  obtain ⟨s, hs⟩ : ∃ s, s = D * W / ((1 + X) ^ 2 * q) := ⟨_, rfl⟩
  have hs1 : ‖s‖ ≤ 1 := by
    rw [hs]
    simp only [norm_div, norm_mul, norm_pow, hH, hq, one_pow, one_mul, div_one]
    calc ‖D‖ * ‖W‖ = ‖W‖ * ‖D‖ := mul_comm _ _
      _ ≤ 1 := hνd
  have hDW : D * W = s * ((1 + X) ^ 2 * q) := by
    rw [hs, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hH0) hq0)]
  have eP2 : P2c X D W q = ((1 + X) ^ 14 * q ^ 4 / 48) * (15 - 30 * s + 24 * s ^ 2 - 8 * s ^ 3) := by
    rw [P2c, hDW]
    ring
  have eP3 : P3c X D W q = ((1 + X) ^ 21 * q ^ 6 / 1152) *
      (1105 - 2160 * s + 1800 * s ^ 2 - 768 * s ^ 3 + 144 * s ^ 4) := by
    rw [P3c, hDW]
    ring
  have h48 : ‖(48 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 48) (by decide)
  have h1152 : ‖(1152 : C7)‖ = 1 := by
    simpa using C7.norm_natCast_eq_one (N := 1152) (by decide)
  have hU2 : ‖(1 + X) ^ 14 * q ^ 4 / 48‖ = 1 := by
    simp only [norm_div, norm_mul, norm_pow, hH, hq, one_pow, one_mul, h48, div_one]
  have hU3 : ‖(1 + X) ^ 21 * q ^ 6 / 1152‖ = 1 := by
    simp only [norm_div, norm_mul, norm_pow, hH, hq, one_pow, one_mul, h1152, div_one]
  rw [eP2] at k2
  rw [eP3] at k3
  have q2 : ‖15 - 30 * s + 24 * s ^ 2 - 8 * s ^ 3‖ < 1 := by
    have e : ((1 + X) ^ 14 * q ^ 4 / 48) * (15 - 30 * s + 24 * s ^ 2 - 8 * s ^ 3) = -E2 := by
      linear_combination -k2
    have := congrArg norm e
    rw [norm_mul, hU2, one_mul, norm_neg] at this
    rw [this]
    exact hE2
  have q3 : ‖1105 - 2160 * s + 1800 * s ^ 2 - 768 * s ^ 3 + 144 * s ^ 4‖ < 1 := by
    have e : ((1 + X) ^ 21 * q ^ 6 / 1152) *
        (1105 - 2160 * s + 1800 * s ^ 2 - 768 * s ^ 3 + 144 * s ^ 4) = -E3 := by
      linear_combination -k3
    have := congrArg norm e
    rw [norm_mul, hU3, one_mul, norm_neg] at this
    rw [this]
    exact hE3
  exact p23_absurd hs1 q2 q3

set_option maxHeartbeats 800000 in
/-- **Case `κ > δ`, `k < κ + δ`.** -/
theorem caseII_absurd (hH : ‖1 + X‖ = 1) (hq : ‖q‖ = 1) (hA : 1 < ‖W‖ * ‖D‖) {E2 : C7}
    (hE2 : ‖E2‖ < (‖W‖ * ‖D‖) ^ 3) (k2 : (1 + X) ^ 8 * 0 = E2 + P2c X D W q) : False := by
  have hA0 : 0 < ‖W‖ * ‖D‖ := by linarith
  have h6 : ‖(6 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 6) (by decide)
  have h48 : ‖(48 : C7)‖ = 1 := by simpa using C7.norm_natCast_eq_one (N := 48) (by decide)
  have hDW : ‖D * W‖ = ‖W‖ * ‖D‖ := by rw [norm_mul, mul_comm]
  have hc : ∀ (n a b : ℕ), ‖(n : C7) * ((1 + X) ^ a * q ^ b)‖ ≤ 1 := fun n a b => by
    simp only [norm_mul, norm_pow, hH, hq, one_pow, mul_one]
    exact norm_nat_le_one n
  have h15 : ‖(15 : C7) * ((1 + X) ^ 6 * q ^ 4)‖ ≤ 1 := by simpa using hc 15 6 4
  have h30 : ‖(30 : C7) * ((1 + X) ^ 4 * q ^ 3)‖ ≤ 1 := by simpa using hc 30 4 3
  have h24 : ‖(24 : C7) * ((1 + X) ^ 2 * q ^ 2)‖ ≤ 1 := by simpa using hc 24 2 2
  -- the leading term and the rest
  have e : P2c X D W q = -((1 + X) ^ 8 * q * (D * W) ^ 3 / 6) +
      (1 + X) ^ 8 / 48 * (15 * ((1 + X) ^ 6 * q ^ 4) - 30 * ((1 + X) ^ 4 * q ^ 3) * (D * W) +
        24 * ((1 + X) ^ 2 * q ^ 2) * (D * W) ^ 2) := by
    rw [P2c]
    ring
  rw [e] at k2
  have hA3 : ‖-((1 + X) ^ 8 * q * (D * W) ^ 3 / 6)‖ = (‖W‖ * ‖D‖) ^ 3 := by
    simp only [norm_neg, norm_div, norm_mul, norm_pow, hH, hq, one_pow, one_mul, h6, div_one]
    ring
  have hrest : ‖(1 + X) ^ 8 / 48 * (15 * ((1 + X) ^ 6 * q ^ 4) -
      30 * ((1 + X) ^ 4 * q ^ 3) * (D * W) + 24 * ((1 + X) ^ 2 * q ^ 2) * (D * W) ^ 2) + E2‖ <
      (‖W‖ * ‖D‖) ^ 3 := by
    refine (C7.isNonarchimedean _ _).trans_lt (max_lt ?_ hE2)
    have hH48 : ‖(1 + X) ^ 8 / 48‖ = 1 := by
      simp only [norm_div, norm_pow, hH, one_pow, h48, div_one]
    rw [norm_mul, hH48, one_mul, sub_eq_add_neg]
    have hA1 : 1 ≤ (‖W‖ * ‖D‖) ^ 2 := one_le_pow₀ hA.le
    have hA2 : ‖W‖ * ‖D‖ ≤ (‖W‖ * ‖D‖) ^ 2 := by nlinarith
    have t1 : ‖(15 : C7) * ((1 + X) ^ 6 * q ^ 4)‖ ≤ (‖W‖ * ‖D‖) ^ 2 := h15.trans hA1
    have t2 : ‖-(30 * ((1 + X) ^ 4 * q ^ 3) * (D * W))‖ ≤ (‖W‖ * ‖D‖) ^ 2 := by
      rw [norm_neg, norm_mul, hDW]
      calc ‖(30 : C7) * ((1 + X) ^ 4 * q ^ 3)‖ * (‖W‖ * ‖D‖) ≤ 1 * (‖W‖ * ‖D‖) := by gcongr
        _ ≤ (‖W‖ * ‖D‖) ^ 2 := by rw [one_mul]; exact hA2
    have t3 : ‖24 * ((1 + X) ^ 2 * q ^ 2) * (D * W) ^ 2‖ ≤ (‖W‖ * ‖D‖) ^ 2 := by
      rw [norm_mul, norm_pow, hDW]
      calc ‖(24 : C7) * ((1 + X) ^ 2 * q ^ 2)‖ * (‖W‖ * ‖D‖) ^ 2 ≤ 1 * (‖W‖ * ‖D‖) ^ 2 := by
            gcongr
        _ = (‖W‖ * ‖D‖) ^ 2 := one_mul _
    calc _ ≤ (‖W‖ * ‖D‖) ^ 2 := ultra_add_le (ultra_add_le t1 t2) t3
      _ < (‖W‖ * ‖D‖) ^ 3 := pow_lt_pow_right₀ hA (by norm_num)
  have hne := add_ne_zero_of_norm_lt hA3 hrest
  apply hne
  linear_combination -k2

/-- **`Ψ₁` once `k ≥ max(2δ, κ + δ)`.** -/
theorem psi1_final {B r : C7} (hH : ‖1 + X‖ = 1) (hd0 : 0 < ‖D‖) {E1 : C7}
    (hE1 : ‖E1‖ < ‖B‖ ^ 2 * ‖D‖ ^ 3)
    (k1 : (1 + X) ^ 4 * (D ^ 3 * r) = E1 + D ^ 3 * (1 / 2 * (B ^ 2 * (1 + X) ^ 3))) :
    ‖2 * (1 + X) * r - B ^ 2‖ < ‖B‖ ^ 2 := by
  have key : D ^ 3 * (1 + X) ^ 3 * ((1 + X) * r - B ^ 2 / 2) = E1 := by linear_combination k1
  have hkey : ‖D‖ ^ 3 * ‖(1 + X) * r - B ^ 2 / 2‖ < ‖D‖ ^ 3 * ‖B‖ ^ 2 := by
    have := congrArg norm key
    simp only [norm_mul, norm_pow, hH, one_pow, mul_one] at this
    rw [this]
    linarith [hE1]
  have hmain : ‖(1 + X) * r - B ^ 2 / 2‖ < ‖B‖ ^ 2 :=
    lt_of_mul_lt_mul_left hkey (pow_pos hd0 3).le
  have e : 2 * (1 + X) * r - B ^ 2 = 2 * ((1 + X) * r - B ^ 2 / 2) := by ring
  rw [e, norm_mul, C7.norm_two, one_mul]
  exact hmain

end Steps

/-! ## The remainders -/

section Rem

variable {w : ℕ → C7} {h τ B W D : C7}

theorem term_bound (w4 : w 4 = h) (w5 : w 5 = τ) (w6 : w 6 = B) (eW : eval w Wq = W)
    (hτ : ‖τ‖ = 1) (hHw : ‖1 + w 2‖ = 1) {j l : ℕ} {t : Mon × ℚ} (ht : termOK j l t = true) :
    ‖D ^ l * (algebraMap ℚ C7 t.2 *
      (w 4 ^ t.1.getD 4 0 * w 5 ^ t.1.getD 5 0 * w 6 ^ t.1.getD 6 0) *
      (eval w Wq ^ t.1.getD 1 0 * (1 + w 2) ^ t.1.getD 3 0))‖ ≤
    ‖D‖ ^ l * ‖h‖ ^ t.1.getD 4 0 * ‖B‖ ^ t.1.getD 6 0 * ‖W‖ ^ t.1.getD 1 0 := by
  have hτw : ‖w 5‖ ≤ 1 := by rw [w5, hτ]
  have e := norm_term_le (x := D) hτw hHw (termOK_spec ht).1 l (t.1.getD 4 0) (t.1.getD 5 0)
    (t.1.getD 6 0) (t.1.getD 1 0) (t.1.getD 3 0)
  rw [show ‖w 4‖ = ‖h‖ by rw [w4], show ‖w 6‖ = ‖B‖ by rw [w6],
    show ‖eval w Wq‖ = ‖W‖ by rw [eW]] at e
  exact e

theorem rem_caseI (w4 : w 4 = h) (w5 : w 5 = τ) (w6 : w 6 = B) (eW : eval w Wq = W)
    (hτ : ‖τ‖ = 1) (hHw : ‖1 + w 2‖ = 1) (hh : ‖h‖ < 1) (hD : ‖D‖ < 1)
    (hbd : ‖B‖ * ‖D‖ ^ 2 < 1) (hνd : ‖W‖ * ‖D‖ ≤ 1) {j : ℕ} (hj : j ≠ 1) (R : List QPoly)
    (hR : listOK j 0 R = true) : ‖hval D ((R.map subWH).map (eval w))‖ < 1 := by
  have := norm_hval_lt (x := D) (w := w) one_pos j (fun l t ht => by
    obtain ⟨-, -, -, h4, -, h6, -⟩ := termOK_spec ht
    exact (term_bound w4 w5 w6 eW hτ hHw ht).trans_lt (caseI_lt (norm_nonneg _) hD
      (norm_nonneg _) hh (norm_nonneg _) (norm_nonneg _) hbd hνd h4 (h6 hj))) R 0 hR
  rwa [pow_zero, one_mul] at this

theorem rem_caseII (w4 : w 4 = h) (w5 : w 5 = τ) (w6 : w 6 = B) (eW : eval w Wq = W)
    (hτ : ‖τ‖ = 1) (hHw : ‖1 + w 2‖ = 1) (hh : ‖h‖ < 1) (hd0 : 0 < ‖D‖) (hD : ‖D‖ < 1)
    (hA : 1 < ‖W‖ * ‖D‖) (hbν : ‖B‖ * ‖D‖ < ‖W‖) (R : List QPoly) (hR : listOK 2 0 R = true) :
    ‖hval D ((R.map subWH).map (eval w))‖ < (‖W‖ * ‖D‖) ^ 3 := by
  have hA0 : 0 < ‖W‖ * ‖D‖ := by linarith
  have := norm_hval_lt (x := D) (w := w) (pow_pos hA0 3) 2 (fun l t ht => by
    obtain ⟨-, -, -, h4, -, h6, h7⟩ := termOK_spec ht
    exact (term_bound w4 w5 w6 eW hτ hHw ht).trans_lt (caseII_lt hd0 hD (norm_nonneg _) hh
      (norm_nonneg _) hA hbν h4 (h7 rfl) (h6 (by norm_num)))) R 0 hR
  rwa [pow_zero, one_mul] at this

theorem rem_psi1 (w4 : w 4 = h) (w5 : w 5 = τ) (w6 : w 6 = B) (eW : eval w Wq = W)
    (hτ : ‖τ‖ = 1) (hHw : ‖1 + w 2‖ = 1) (hh : ‖h‖ < 1) (hd0 : 0 < ‖D‖) (hD : ‖D‖ < 1)
    (hb0 : 0 < ‖B‖) (hbd2 : 1 ≤ ‖B‖ * ‖D‖ ^ 2) (hνb : ‖W‖ ≤ ‖B‖ * ‖D‖) (R : List QPoly)
    (hR : listOK 1 0 R = true) :
    ‖hval D ((R.map subWH).map (eval w))‖ < ‖B‖ ^ 2 * ‖D‖ ^ 3 := by
  have := norm_hval_lt (x := D) (w := w) (mul_pos (pow_pos hb0 2) (pow_pos hd0 3)) 1
    (fun l t ht => by
      obtain ⟨-, -, -, h4, h5, -, -⟩ := termOK_spec ht
      exact (term_bound w4 w5 w6 eW hτ hHw ht).trans_lt (psi1_lt hd0 hD (norm_nonneg _) hh.le
        (norm_nonneg _) hbd2 hνb h4 (h5 rfl).2)) R 0 hR
  rwa [pow_zero, one_mul] at this

end Rem

set_option maxHeartbeats 800000 in
/-- **The point estimate at an integral determinant boundary place.** -/
theorem tpoint_bounds {X Y h τ B C r : C7} (hH : ‖1 + X‖ = 1) (hτ : ‖τ‖ = 1) (hτ1 : ‖τ - 1‖ = 1)
    (hh : ‖h‖ < 1) (hD0 : hessDet 1 (-h) τ X Y ≠ 0) (hD : ‖hessDet 1 (-h) τ X Y‖ < 1)
    (h1 : lam 1 (-h) τ B C X Y 1 = r) (h2 : lam 1 (-h) τ B C X Y 2 = 0)
    (h3 : lam 1 (-h) τ B C X Y 3 = 0) :
    1 < ‖B‖ ∧ ‖C‖ < ‖B‖ ∧ ‖2 * (1 + X) * r - B ^ 2‖ < ‖B‖ ^ 2 := by
  obtain ⟨w, w2, w3, w4, w5, w6, w7⟩ : ∃ w : ℕ → C7, w 2 = X ∧ w 3 = Y ∧ w 4 = h ∧ w 5 = τ ∧
      w 6 = B ∧ w 7 = C := ⟨wU X Y h τ B C, wU_apply⟩
  obtain ⟨k1, k2, k3⟩ := forms w2 w3 w4 w5 w6 w7 hD0
  have p1 : Psi 1 (-h) τ B C X Y 1 = hessDet 1 (-h) τ X Y ^ 3 * r := by simp only [Psi, h1]
  have p2 : Psi 1 (-h) τ B C X Y 2 = 0 := by simp only [Psi, h2, mul_zero]
  have p3 : Psi 1 (-h) τ B C X Y 3 = 0 := by simp only [Psi, h3, mul_zero]
  rw [p1] at k1
  rw [p2] at k2
  rw [p3] at k3
  have eH : eval w H1 = 1 + X := by rw [eval_H1, w2]
  have eD : eval w Dq = hessDet 1 (-h) τ X Y := by
    rw [Dq, eval_hessQ]
    simp [eval_const, eval_neg, eval_var, w2, w3, w4, w5]
  have eW : eval w Wq = (1 + X) * C + h * B := by rw [eval_Wq, w2, w4, w6, w7]
  have eQ : eval w qq = τ * (τ - 1) := by rw [eval_qq, w5]
  rw [eval_S1Q eD eH w6] at k1
  rw [eval_P2Q eD eW eH eQ] at k2
  rw [eval_P3Q eD eW eH eQ] at k3
  -- name `D`, `W`, `q`
  obtain ⟨D, hDdef⟩ : ∃ D, hessDet 1 (-h) τ X Y = D := ⟨_, rfl⟩
  rw [hDdef] at hD0 hD k1 k2 k3
  obtain ⟨W, hWdef⟩ : ∃ W, (1 + X) * C + h * B = W := ⟨_, rfl⟩
  rw [hWdef] at eW k2 k3
  obtain ⟨q, hqdef⟩ : ∃ q, τ * (τ - 1) = q := ⟨_, rfl⟩
  rw [hqdef] at k2 k3
  have hq : ‖q‖ = 1 := by rw [← hqdef, norm_mul, hτ, hτ1, one_mul]
  have hd0 : 0 < ‖D‖ := norm_pos_iff.mpr hD0
  have hHw : ‖1 + w 2‖ = 1 := by rw [w2, hH]
  obtain ⟨r1, r2, r3⟩ := rok
  -- the two cases are impossible
  have hI : ¬ (‖B‖ * ‖D‖ ^ 2 < 1 ∧ ‖W‖ * ‖D‖ ≤ 1) := by
    rintro ⟨hbd, hνd⟩
    exact caseI_absurd hH hq hνd
      (rem_caseI w4 w5 w6 eW hτ hHw hh hD hbd hνd (j := 2) (by norm_num) R2 r2)
      (rem_caseI w4 w5 w6 eW hτ hHw hh hD hbd hνd (j := 3) (by norm_num) R3 r3) k2 k3
  have hII : ¬ (1 < ‖W‖ * ‖D‖ ∧ ‖B‖ * ‖D‖ < ‖W‖) := by
    rintro ⟨hA, hbν⟩
    exact caseII_absurd hH hq hA (rem_caseII w4 w5 w6 eW hτ hHw hh hd0 hD hA hbν R2 r2) k2
  -- so `k ≥ 2δ` and `k ≥ κ + δ`
  have hbd2 : 1 ≤ ‖B‖ * ‖D‖ ^ 2 := by
    by_contra hlt
    push_neg at hlt
    by_cases hνd : ‖W‖ * ‖D‖ ≤ 1
    · exact hI ⟨hlt, hνd⟩
    · push_neg at hνd
      refine hII ⟨hνd, ?_⟩
      have : ‖B‖ * ‖D‖ * ‖D‖ < ‖W‖ * ‖D‖ := by nlinarith
      exact lt_of_mul_lt_mul_right this hd0.le
  have hνb : ‖W‖ ≤ ‖B‖ * ‖D‖ := by
    by_contra hlt
    push_neg at hlt
    refine hII ⟨?_, hlt⟩
    have : ‖B‖ * ‖D‖ * ‖D‖ < ‖W‖ * ‖D‖ := mul_lt_mul_of_pos_right hlt hd0
    nlinarith
  have hb0 : 0 < ‖B‖ := by
    by_contra hb'
    push_neg at hb'
    nlinarith [pow_pos hd0 2]
  refine ⟨?_, ?_, psi1_final hH hd0
    (rem_psi1 w4 w5 w6 eW hτ hHw hh hd0 hD hb0 hbd2 hνb R1 r1) k1⟩
  · have hd2 : ‖D‖ ^ 2 < 1 := pow_lt_one₀ hd0.le hD (by norm_num)
    have : ‖B‖ * ‖D‖ ^ 2 < ‖B‖ := by nlinarith
    linarith
  · have e : (1 + X) * C = W - h * B := by rw [← hWdef]; ring
    have hC : ‖C‖ = ‖W - h * B‖ := by rw [← e, norm_mul, hH, one_mul]
    rw [hC, sub_eq_add_neg]
    refine (C7.isNonarchimedean _ _).trans_lt ?_
    rw [norm_neg, norm_mul]
    refine max_lt ?_ ?_
    · calc ‖W‖ ≤ ‖B‖ * ‖D‖ := hνb
        _ < ‖B‖ * 1 := mul_lt_mul_of_pos_left hD hb0
        _ = ‖B‖ := mul_one _
    · calc ‖h‖ * ‖B‖ < 1 * ‖B‖ := mul_lt_mul_of_pos_right hh hb0
        _ = ‖B‖ := one_mul _

end NahmDR.TPoint
