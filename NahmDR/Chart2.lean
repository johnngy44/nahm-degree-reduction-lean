import NahmDR.Chart2Data
import NahmDR.Chart1

/-!
# Section 11.22: the second outer chart `α > 2s` is empty

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.22.

Setting: `‖h‖ = 7^{-s}` with `s ≥ 1`, `‖v‖ = 7^{-w}`, `‖h v U‖ = ‖z‖ = 7^{-u}`, `u − w > 2s`, and
`u − 2w`, `u − w`, `u`, `u + w`, `w` not integers (Section 11.20, second case of
`Depth11.depth_cases`). Then `Z = U/h` has valuation `ζ = u − w − 2s > 0`.

**Errors.** A monomial `hⁱ Zˡ vⁿ τᵈ Jᵃ Cᶜ` of `24 h⁴ E` (`i` shifted by 4) has valuation

  `i s + ℓ ζ + n w + a j₀ + c c₀ = comb + gain`,
  `gain = s(i − 4 + δ) + ζ(ℓ − (c + δ)/2) + w(n − c) > 0`,   `δ = max(0, 4 − i)`,

where `comb` is a convex combination of `4s`, `4s + 2j₀`, `2s + ζ` and `4s + ζ + 2w + 2c₀` with
weights `(2 − a − δ − c)/2`, `a/2`, `δ/2`, `c/2` (`exponent2_gt`). So `‖24 h⁴ E‖` is below the
largest of `‖h⁴(12J² − 1)‖`, `‖3h²Z‖`, `‖12h⁴Zv²C²‖` (`norm_G24_lt`). The cross term
`−12h³ZvC` has the average valuation of the last two, which differ, so it is below their
maximum. The correction `24h⁴ρv((1 − ZL)³ − 1)` is below `‖24h⁴ρv‖`.

**Principal terms.** Their valuations are `min(4s, 4s + 2j₀) ∈ ℤ`, `u − w`,
`2s + u + w + 2c₀` and `4s + w + v₇(ρ)`, pairwise different by the nonintegrality, so one of
them is strictly largest in norm and the equation cannot sum to zero (`sum4_ne_zero`).
-/

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Shift11
  NahmDR.Chart1

namespace NahmDR.Chart2

/-! ## The exponent inequality -/

/-- **The convex-hull certificate.** A monomial passing `Mono2.ok` has valuation strictly above
`min(4s, 4s + 2j₀, 2s + ζ, 4s + ζ + 2w + 2c₀)`, for all real `j₀, c₀`. -/
theorem exponent2_gt (m : Mono2) (hm : m.ok = true) {s ζ w j0 c0 : ℝ} (hs : 0 < s)
    (hζ : 0 < ζ) (hw : 0 < w) :
    min (min (min (4 * s) (4 * s + 2 * j0)) (2 * s + ζ)) (4 * s + ζ + 2 * w + 2 * c0) <
      m.i * s + m.l * ζ + m.n * w + m.a * j0 + m.c * c0 := by
  simp only [Mono2.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨hac, hcl⟩, hcn⟩, hstr⟩ := hm
  obtain ⟨δn, hδn⟩ : ∃ k : ℕ, k = 4 - m.i := ⟨_, rfl⟩
  rw [← hδn] at hac hcl hstr
  have hi4n : 4 ≤ m.i + δn := by omega
  have hac' : (m.a : ℝ) + m.c + δn ≤ 2 := by exact_mod_cast hac
  have hcl' : (m.c : ℝ) + δn ≤ 2 * m.l := by exact_mod_cast hcl
  have hcn' : (m.c : ℝ) ≤ m.n := by exact_mod_cast hcn
  have hi4 : (4 : ℝ) ≤ m.i + δn := by exact_mod_cast hi4n
  have ha0 : (0 : ℝ) ≤ m.a := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ m.c := Nat.cast_nonneg _
  have hδ0 : (0 : ℝ) ≤ δn := Nat.cast_nonneg _
  set μ := min (min (min (4 * s) (4 * s + 2 * j0)) (2 * s + ζ)) (4 * s + ζ + 2 * w + 2 * c0)
    with hμ
  have hμ1 : μ ≤ 4 * s := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμ2 : μ ≤ 4 * s + 2 * j0 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hμ3 : μ ≤ 2 * s + ζ := (min_le_left _ _).trans (min_le_right _ _)
  have hμ4 : μ ≤ 4 * s + ζ + 2 * w + 2 * c0 := min_le_right _ _
  have hconv : μ ≤ 4 * s - δn * s + m.a * j0 + (δn + m.c) * ζ / 2 + m.c * w + m.c * c0 := by
    have e : 2 * ((4 * s - δn * s + m.a * j0 + (δn + m.c) * ζ / 2 + m.c * w + m.c * c0) - μ) =
        (2 - m.a - δn - m.c) * (4 * s - μ) + m.a * (4 * s + 2 * j0 - μ) +
          δn * (2 * s + ζ - μ) + m.c * (4 * s + ζ + 2 * w + 2 * c0 - μ) := by ring
    have q1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - m.a - δn - m.c)
      (by linarith : (0 : ℝ) ≤ 4 * s - μ)
    have q2 := mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ 4 * s + 2 * j0 - μ)
    have q3 := mul_nonneg hδ0 (by linarith : (0 : ℝ) ≤ 2 * s + ζ - μ)
    have q4 := mul_nonneg hc0 (by linarith : (0 : ℝ) ≤ 4 * s + ζ + 2 * w + 2 * c0 - μ)
    linarith
  have p1 : 0 ≤ s * (m.i - 4 + δn) := mul_nonneg hs.le (by linarith)
  have p2 : 0 ≤ ζ * (m.l - (m.c + δn) / 2) := mul_nonneg hζ.le (by linarith)
  have p3 : 0 ≤ w * (m.n - m.c) := mul_nonneg hw.le (by linarith)
  have hgain : 0 < s * (m.i - 4 + δn) + ζ * (m.l - (m.c + δn) / 2) + w * (m.n - m.c) := by
    rcases hstr with (h | h) | h
    · have h' : (4 : ℝ) < m.i := by exact_mod_cast h
      have := mul_pos hs (by linarith : (0 : ℝ) < m.i - 4 + δn)
      linarith
    · have h' : (m.c : ℝ) + δn < 2 * m.l := by exact_mod_cast h
      have := mul_pos hζ (by linarith : (0 : ℝ) < m.l - (m.c + δn) / 2)
      linarith
    · have h' : (m.c : ℝ) < m.n := by exact_mod_cast h
      have := mul_pos hw (by linarith : (0 : ℝ) < m.n - m.c)
      linarith
  have key : (m.i : ℝ) * s + m.l * ζ + m.n * w + m.a * j0 + m.c * c0 =
      (4 * s - δn * s + m.a * j0 + (δn + m.c) * ζ / 2 + m.c * w + m.c * c0) +
        (s * (m.i - 4 + δn) + ζ * (m.l - (m.c + δn) / 2) + w * (m.n - m.c)) := by
    ring
  rw [key]
  linarith

/-! ## Norms of monomials -/

theorem C7.norm_three : ‖(3 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 3) (by decide)

theorem norm_mono2_le (m : Mono2) {h Z v τ J C : C7} {s ζ w j0 c0 : ℝ}
    (hh : ‖h‖ = (7 : ℝ) ^ (-s)) (hZ : ‖Z‖ = (7 : ℝ) ^ (-ζ)) (hv : ‖v‖ = (7 : ℝ) ^ (-w))
    (hτ : ‖τ‖ ≤ 1) (hJ : ‖J‖ ≤ (7 : ℝ) ^ (-j0)) (hC : ‖C‖ ≤ (7 : ℝ) ^ (-c0)) :
    ‖m.eval h Z v τ J C‖ ≤
      (7 : ℝ) ^ (-(m.i * s + m.l * ζ + m.n * w + m.a * j0 + m.c * c0)) := by
  have hk := C7.norm_intCast_le_one m.k
  have hτd : ‖τ‖ ^ m.d ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ
  rw [Mono2.eval]
  simp only [norm_mul, norm_pow]
  rw [hh, hZ, hv]
  calc ‖(m.k : C7)‖ * ((7 : ℝ) ^ (-s)) ^ m.i * ((7 : ℝ) ^ (-ζ)) ^ m.l *
        ((7 : ℝ) ^ (-w)) ^ m.n * ‖τ‖ ^ m.d * ‖J‖ ^ m.a * ‖C‖ ^ m.c
      ≤ 1 * ((7 : ℝ) ^ (-s)) ^ m.i * ((7 : ℝ) ^ (-ζ)) ^ m.l *
        ((7 : ℝ) ^ (-w)) ^ m.n * 1 * ((7 : ℝ) ^ (-j0)) ^ m.a * ((7 : ℝ) ^ (-c0)) ^ m.c := by
        gcongr
    _ = (7 : ℝ) ^ (-(m.i * s)) * 7 ^ (-(m.l * ζ)) * 7 ^ (-(m.n * w)) *
        7 ^ (-(m.a * j0)) * 7 ^ (-(m.c * c0)) := by
      rw [rpow7_npow, rpow7_npow, rpow7_npow, rpow7_npow, rpow7_npow]
      ring
    _ = _ := by rw [rpow7_mul, rpow7_mul, rpow7_mul, rpow7_mul]

theorem norm_list_sum_lt2 {α : Type*} {L : List α} {f : α → C7} {M : ℝ} (hM : 0 < M)
    (h : ∀ m ∈ L, ‖f m‖ < M) : ‖(L.map f).sum‖ < M := by
  revert h
  induction L with
  | nil => intro _; simpa using hM
  | cons m L ih =>
    intro h
    rw [List.map_cons, List.sum_cons]
    exact ultra_add_lt (h m (by simp)) (ih fun m' hm' => h m' (by simp [hm']))

/-- `‖24 h⁴ E‖ < 7^{-min(4s, 4s + 2j₀, 2s + ζ, 4s + ζ + 2w + 2c₀)}`. -/
theorem norm_G24_lt {h Z v τ J C : C7} {s ζ w j0 c0 : ℝ} (hs : 0 < s) (hζ : 0 < ζ)
    (hw : 0 < w) (hh : ‖h‖ = (7 : ℝ) ^ (-s)) (hZ : ‖Z‖ = (7 : ℝ) ^ (-ζ))
    (hv : ‖v‖ = (7 : ℝ) ^ (-w)) (hτ : ‖τ‖ ≤ 1) (hJ : ‖J‖ ≤ (7 : ℝ) ^ (-j0))
    (hC : ‖C‖ ≤ (7 : ℝ) ^ (-c0)) :
    ‖G24 h Z v τ J C‖ < (7 : ℝ) ^ (-(min (min (min (4 * s) (4 * s + 2 * j0)) (2 * s + ζ))
      (4 * s + ζ + 2 * w + 2 * c0))) := by
  unfold G24
  refine norm_list_sum_lt2 (rpow7_pos _) fun m hm => ?_
  have hok : m.ok = true := List.all_eq_true.mp Gcert_ok m hm
  exact (norm_mono2_le m hh hZ hv hτ hJ hC).trans_lt
    (rpow7_lt_rpow7.mpr (exponent2_gt m hok hs hζ hw))

/-! ## One of four principal terms is strictly largest -/

theorem norm_lt_of_le_of_ne' {x : C7} {M : ℝ} (hM : 0 < M) (hle : ‖x‖ ≤ M)
    (hne : x ≠ 0 → ‖x‖ ≠ M) : ‖x‖ < M := by
  by_cases hx : x = 0
  · rw [hx, norm_zero]; exact hM
  · exact lt_of_le_of_ne hle (hne hx)

theorem add_ne_zero_of_norm_lt {x y : C7} {M : ℝ} (hx : ‖x‖ = M) (hy : ‖y‖ < M) :
    x + y ≠ 0 := by
  intro h0
  have h := ultra_norm_add_of_lt (hy.trans_eq hx.symm)
  rw [h0, norm_zero] at h
  linarith [norm_nonneg y]

/-- Four principal terms with pairwise different nonzero norms, `x₁ ≠ 0`, an error below
`max(‖x₁‖, ‖x₂‖, ‖x₃‖)` and a second error below `‖x₄‖` (zero when `x₄ = 0`) cannot sum to
zero. -/
theorem sum4_ne_zero {x1 x2 x3 x4 e e3 : C7} (h1 : x1 ≠ 0)
    (h12 : x1 ≠ 0 → x2 ≠ 0 → ‖x1‖ ≠ ‖x2‖) (h13 : x1 ≠ 0 → x3 ≠ 0 → ‖x1‖ ≠ ‖x3‖)
    (h14 : x1 ≠ 0 → x4 ≠ 0 → ‖x1‖ ≠ ‖x4‖) (h23 : x2 ≠ 0 → x3 ≠ 0 → ‖x2‖ ≠ ‖x3‖)
    (h24 : x2 ≠ 0 → x4 ≠ 0 → ‖x2‖ ≠ ‖x4‖) (h34 : x3 ≠ 0 → x4 ≠ 0 → ‖x3‖ ≠ ‖x4‖)
    (he : ‖e‖ < max (max ‖x1‖ ‖x2‖) ‖x3‖) (he3 : x4 ≠ 0 → ‖e3‖ < ‖x4‖)
    (he3' : x4 = 0 → e3 = 0) :
    x1 + x2 + x3 + x4 + e + e3 ≠ 0 := by
  intro hsum
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (max (max ‖x1‖ ‖x2‖) ‖x3‖) ‖x4‖ := ⟨_, rfl⟩
  have hl1 : ‖x1‖ ≤ M := by
    rw [hM]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hl2 : ‖x2‖ ≤ M := by
    rw [hM]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hl3 : ‖x3‖ ≤ M := by
    rw [hM]; exact le_max_of_le_left (le_max_right _ _)
  have hl4 : ‖x4‖ ≤ M := by
    rw [hM]; exact le_max_right _ _
  have hMpos : 0 < M := (norm_pos_iff.mpr h1).trans_le hl1
  have hE : ‖e‖ < M := he.trans_le (by rw [hM]; exact le_max_left _ _)
  have hE3 : ‖e3‖ < M := by
    by_cases hx4 : x4 = 0
    · rw [he3' hx4, norm_zero]; exact hMpos
    · exact (he3 hx4).trans_le hl4
  have hk : ‖x1‖ = M ∨ ‖x2‖ = M ∨ ‖x3‖ = M ∨ ‖x4‖ = M := by
    rcases max_choice (max (max ‖x1‖ ‖x2‖) ‖x3‖) ‖x4‖ with h | h
    · rcases max_choice (max ‖x1‖ ‖x2‖) ‖x3‖ with h' | h'
      · rcases max_choice ‖x1‖ ‖x2‖ with h'' | h''
        · exact Or.inl (by rw [hM, h, h', h''])
        · exact Or.inr (Or.inl (by rw [hM, h, h', h'']))
      · exact Or.inr (Or.inr (Or.inl (by rw [hM, h, h'])))
    · exact Or.inr (Or.inr (Or.inr (by rw [hM, h])))
  rcases hk with hk | hk | hk | hk
  · have s2 : ‖x2‖ < M :=
      norm_lt_of_le_of_ne' hMpos hl2 fun hx2 he' => h12 h1 hx2 (hk.trans he'.symm)
    have s3 : ‖x3‖ < M :=
      norm_lt_of_le_of_ne' hMpos hl3 fun hx3 he' => h13 h1 hx3 (hk.trans he'.symm)
    have s4 : ‖x4‖ < M :=
      norm_lt_of_le_of_ne' hMpos hl4 fun hx4 he' => h14 h1 hx4 (hk.trans he'.symm)
    exact add_ne_zero_of_norm_lt hk
      (ultra_add_lt (ultra_add_lt (ultra_add_lt (ultra_add_lt s2 s3) s4) hE) hE3)
      (by linear_combination hsum)
  · have hx2 : x2 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hk
      linarith
    have s1 : ‖x1‖ < M :=
      norm_lt_of_le_of_ne' hMpos hl1 fun hx1 he' => h12 hx1 hx2 (he'.trans hk.symm)
    have s3 : ‖x3‖ < M :=
      norm_lt_of_le_of_ne' hMpos hl3 fun hx3 he' => h23 hx2 hx3 (hk.trans he'.symm)
    have s4 : ‖x4‖ < M :=
      norm_lt_of_le_of_ne' hMpos hl4 fun hx4 he' => h24 hx2 hx4 (hk.trans he'.symm)
    exact add_ne_zero_of_norm_lt hk
      (ultra_add_lt (ultra_add_lt (ultra_add_lt (ultra_add_lt s1 s3) s4) hE) hE3)
      (by linear_combination hsum)
  · have hx3 : x3 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hk
      linarith
    have s1 : ‖x1‖ < M :=
      norm_lt_of_le_of_ne' hMpos hl1 fun hx1 he' => h13 hx1 hx3 (he'.trans hk.symm)
    have s2 : ‖x2‖ < M :=
      norm_lt_of_le_of_ne' hMpos hl2 fun hx2 he' => h23 hx2 hx3 (he'.trans hk.symm)
    have s4 : ‖x4‖ < M :=
      norm_lt_of_le_of_ne' hMpos hl4 fun hx4 he' => h34 hx3 hx4 (hk.trans he'.symm)
    exact add_ne_zero_of_norm_lt hk
      (ultra_add_lt (ultra_add_lt (ultra_add_lt (ultra_add_lt s1 s2) s4) hE) hE3)
      (by linear_combination hsum)
  · have hx4 : x4 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hk
      linarith
    have s1 : ‖x1‖ < M :=
      norm_lt_of_le_of_ne' hMpos hl1 fun hx1 he' => h14 hx1 hx4 (he'.trans hk.symm)
    have s2 : ‖x2‖ < M :=
      norm_lt_of_le_of_ne' hMpos hl2 fun hx2 he' => h24 hx2 hx4 (he'.trans hk.symm)
    have s3 : ‖x3‖ < M :=
      norm_lt_of_le_of_ne' hMpos hl3 fun hx3 he' => h34 hx3 hx4 (he'.trans hk.symm)
    exact add_ne_zero_of_norm_lt hk
      (ultra_add_lt (ultra_add_lt (ultra_add_lt (ultra_add_lt s1 s2) s3) hE) hE3)
      (by linear_combination hsum)

/-! ## The chart is empty -/

/-- **Section 11.22.** No nonunit place has `α = u − w > 2s` with `u − 2w`, `u − w`, `u`,
`u + w`, `w` nonintegral. Here `h = ιQ h₀` and `τ = ιQ τ₀` come from `ℚ₇`, so that the
rescaled shift `J = (B − 1/2)/h + 1/2` and `ρ = r + q₀` lie in `ℚ₇` and have integral
valuations. -/
theorem chart2_absurd {s : ℕ} {u w : ℝ} {h v U τ : C7} (h0 τ0 sB sC r : ℚ_[7])
    (hh0 : h = ιQ h0) (hτ0 : τ = ιQ τ0) (hs : 1 ≤ s)
    (hh : ‖h‖ = (7 : ℝ) ^ (-(s : ℝ))) (hτ : ‖τ0‖ ≤ 1) (hvw : ‖v‖ = (7 : ℝ) ^ (-w))
    (hz : ‖h * v * U‖ = (7 : ℝ) ^ (-u)) (hw : 0 < w) (hα : 2 * (s : ℝ) < u - w)
    (hu2w : ∀ k : ℤ, u - 2 * w ≠ k) (humw : ∀ k : ℤ, u - w ≠ k) (hu : ∀ k : ℤ, u ≠ k)
    (hupw : ∀ k : ℤ, u + w ≠ k) (hwk : ∀ k : ℤ, w ≠ k)
    (heq : Pfree v U h (1 + (τ - 1) * v) (U * (1 + (τ - 1) * v) - h) (ιQ sB) (ιQ sC) -
      ιQ r * h * v * (U * (1 + (τ - 1) * v) - h) ^ 3 = 0) : False := by
  have hhne : h ≠ 0 := by
    intro h0'
    rw [h0', norm_zero] at hh
    linarith [rpow7_pos (-(s : ℝ))]
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  -- the chart coordinate `Z = U/h`
  obtain ⟨Z, hZdef⟩ : ∃ Z : C7, Z = U / h := ⟨_, rfl⟩
  have hUZ : U = h * Z := by
    have := (eq_div_iff hhne).mp hZdef
    linear_combination (-1 : C7) * this
  rw [hUZ] at heq hz
  -- the rescaled shift `J`
  obtain ⟨J0, hJ0def⟩ : ∃ J0 : ℚ_[7], J0 = (sB - 1 / 2) / h0 + 1 / 2 := ⟨_, rfl⟩
  have hJform : ιQ J0 = (ιQ sB - 1 / 2) / h + 1 / 2 := by
    simp only [hJ0def, map_add, map_div₀, map_sub, map_one, map_ofNat, hh0]
  have hBJ : ιQ sB = 1 / 2 + h * (ιQ J0 - 1 / 2) := by
    have hX : (ιQ sB - 1 / 2) / h * h = ιQ sB - 1 / 2 := (eq_div_iff hhne).mp rfl
    rw [hJform]
    linear_combination (-1 : C7) * hX
  rw [hBJ] at heq
  have hE := chart2_eq v h τ (ιQ J0) (ιQ sC) Z (ιQ r) heq
  -- the scalar `ρ = r + q₀`
  obtain ⟨ρ0, hρdef⟩ : ∃ ρ0 : ℚ_[7], ρ0 = r + q0 τ0 J0 sC := ⟨_, rfl⟩
  have hρ : ιQ ρ0 = ιQ r + q0 τ (ιQ J0) (ιQ sC) := by
    rw [hρdef, map_add, map_q0, hτ0]
  -- the valuation of `Z`
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℝ, ζ = u - w - 2 * s := ⟨_, rfl⟩
  have hζ : 0 < ζ := by rw [hζdef]; linarith
  have hZ : ‖Z‖ = (7 : ℝ) ^ (-ζ) := by
    have hA : (0 : ℝ) < (7 : ℝ) ^ (-(s : ℝ)) * 7 ^ (-(s : ℝ)) * 7 ^ (-w) := by positivity
    have e1 : ‖h * v * (h * Z)‖ = ((7 : ℝ) ^ (-(s : ℝ)) * 7 ^ (-(s : ℝ)) * 7 ^ (-w)) * ‖Z‖ := by
      simp only [norm_mul]
      rw [hh, hvw]
      ring
    have e2 : ((7 : ℝ) ^ (-(s : ℝ)) * 7 ^ (-(s : ℝ)) * 7 ^ (-w)) * 7 ^ (-ζ) = 7 ^ (-u) := by
      rw [rpow7_mul, rpow7_mul, rpow7_mul]
      congr 1
      rw [hζdef]
      ring
    exact mul_left_cancel₀ hA.ne' (e1.symm.trans (hz.trans e2.symm))
  have hv1 : ‖v‖ < 1 := by rw [hvw]; exact rpow7_lt_one hw
  have hZ1 : ‖Z‖ < 1 := by rw [hZ]; exact rpow7_lt_one hζ
  have hτ' : ‖τ‖ ≤ 1 := by rw [hτ0, norm_ιQ]; exact hτ
  -- powers
  have hh2 : ‖h‖ ^ 2 = (7 : ℝ) ^ (-(2 * (s : ℝ))) := by rw [hh, rpow7_npow]; norm_num
  have hh3 : ‖h‖ ^ 3 = (7 : ℝ) ^ (-(3 * (s : ℝ))) := by rw [hh, rpow7_npow]; norm_num
  have hh4 : ‖h‖ ^ 4 = (7 : ℝ) ^ (-(4 * (s : ℝ))) := by rw [hh, rpow7_npow]; norm_num
  have hv2 : ‖v‖ ^ 2 = (7 : ℝ) ^ (-(2 * w)) := by rw [hvw, rpow7_npow]; norm_num
  -- the shifts and the scalar
  obtain ⟨j0, hJ, hJ', hJ00⟩ := exists_val7 J0
  obtain ⟨c0, hC, hC', hC0⟩ := exists_val7 sC
  obtain ⟨r0, -, hr', -⟩ := exists_val7 ρ0
  have hC2 : sC ≠ 0 → ‖ιQ sC‖ ^ 2 = (7 : ℝ) ^ (-(2 * (c0 : ℝ))) := fun hsC => by
    rw [hC' hsC, rpow7_npow]; norm_num
  -- the summands
  obtain ⟨x1, hx1⟩ : ∃ x : C7, x = h ^ 4 * (12 * ιQ J0 ^ 2 - 1) := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x : C7, x = 3 * h ^ 2 * Z := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x : C7, x = 12 * h ^ 4 * Z * v ^ 2 * ιQ sC ^ 2 := ⟨_, rfl⟩
  obtain ⟨x4, hx4⟩ : ∃ x : C7, x = 24 * h ^ 4 * ιQ ρ0 * v := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ x : C7, x = G24 h Z v τ (ιQ J0) (ιQ sC) := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ x : C7, x = -(12 * h ^ 3 * Z * v * ιQ sC) := ⟨_, rfl⟩
  obtain ⟨e3, he3⟩ : ∃ x : C7, x = x4 * ((1 - Z * (1 + (τ - 1) * v)) ^ 3 - 1) := ⟨_, rfl⟩
  have hsum : x1 + x2 + x3 + x4 + (g + e2) + e3 = 0 := by
    rw [he3, hx1, hx2, hx3, hx4, hg, he2, hρ]
    linear_combination hE
  -- norms of the principal terms
  have hFJ : ‖12 * ιQ J0 ^ 2 - 1‖ = max 1 ((7 : ℝ) ^ (-(2 * (j0 : ℝ)))) := by
    rw [norm_twelve_sq_sub_one]
    by_cases hJz : J0 = 0
    · rw [hJz, map_zero, norm_zero, hJ00 hJz]
      norm_num
    · rw [hJ' hJz, rpow7_npow]
      norm_num
  have hn1 : ‖x1‖ = (7 : ℝ) ^ (-(min (4 * (s : ℝ)) (4 * s + 2 * j0))) := by
    rw [hx1, norm_mul, norm_pow, hh4, hFJ, mul_max_of_nonneg _ _ (rpow7_pos _).le, mul_one,
      rpow7_mul, rpow7_min]
  have hx1pos : 0 < ‖x1‖ := by rw [hn1]; exact rpow7_pos _
  have hx1ne : x1 ≠ 0 := norm_pos_iff.mp hx1pos
  have hn2 : ‖x2‖ = (7 : ℝ) ^ (-(u - w)) := by
    rw [hx2, norm_mul, norm_mul, norm_pow, C7.norm_three, one_mul, hh2, hZ, rpow7_mul]
    congr 1
    rw [hζdef]
    ring
  have hn3 : sC ≠ 0 → ‖x3‖ = (7 : ℝ) ^ (-(2 * (s : ℝ) + u + w + 2 * c0)) := fun hsC => by
    simp only [hx3, norm_mul, norm_pow]
    rw [C7.norm_twelve, one_mul, hh4, hZ, hv2, hC2 hsC, rpow7_mul, rpow7_mul, rpow7_mul]
    congr 1
    rw [hζdef]
    ring
  have hn4 : ρ0 ≠ 0 → ‖x4‖ = (7 : ℝ) ^ (-(w + 4 * (s : ℝ) + r0)) := fun hρ0 => by
    simp only [hx4, norm_mul, norm_pow]
    rw [C7.norm_24, one_mul, hh4, hr' hρ0, hvw, rpow7_mul, rpow7_mul]
    congr 1
    ring
  have hne2 : sC ≠ 0 → ‖e2‖ = (7 : ℝ) ^ (-((s : ℝ) + u + c0)) := fun hsC => by
    simp only [he2, norm_neg, norm_mul, norm_pow]
    rw [C7.norm_twelve, one_mul, hh3, hZ, hvw, hC' hsC, rpow7_mul, rpow7_mul, rpow7_mul]
    congr 1
    rw [hζdef]
    ring
  -- the error terms
  have h2' : (7 : ℝ) ^ (-(2 * (s : ℝ) + ζ)) = ‖x2‖ := by
    rw [hn2]
    congr 1
    rw [hζdef]
    ring
  have hM3 : max (max ‖x1‖ ‖x2‖) ((7 : ℝ) ^ (-(4 * (s : ℝ) + ζ + 2 * w + 2 * c0))) ≤
      max (max ‖x1‖ ‖x2‖) ‖x3‖ := by
    by_cases hsC : sC = 0
    · refine max_le (le_max_left _ _) ?_
      have hle : (7 : ℝ) ^ (-(4 * (s : ℝ) + ζ + 2 * w + 2 * c0)) ≤ ‖x2‖ := by
        rw [hn2, hC0 hsC]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      exact hle.trans ((le_max_right _ _).trans (le_max_left _ _))
    · refine le_of_eq ?_
      rw [show (4 * (s : ℝ) + ζ + 2 * w + 2 * c0) = 2 * s + u + w + 2 * c0 by rw [hζdef]; ring,
        ← hn3 hsC]
  have hgb : ‖g‖ < max (max ‖x1‖ ‖x2‖) ‖x3‖ := by
    have hG := norm_G24_lt (h := h) (Z := Z) (v := v) (τ := τ) (J := ιQ J0) (C := ιQ sC)
      (s := s) (ζ := ζ) (w := w) (j0 := j0) (c0 := c0) hs' hζ hw hh hZ hvw hτ' hJ hC
    rw [← hg, rpow7_min, rpow7_min, ← hn1, h2'] at hG
    exact hG.trans_le hM3
  have he2b : ‖e2‖ < max (max ‖x1‖ ‖x2‖) ‖x3‖ := by
    by_cases hsC : sC = 0
    · rw [he2, hsC, map_zero, mul_zero, neg_zero, norm_zero]
      exact hx1pos.trans_le (le_max_of_le_left (le_max_left _ _))
    · have hne : u - w ≠ 2 * s + u + w + 2 * c0 := fun h' =>
        hwk (-(s : ℤ) - c0) (by push_cast; linarith)
      rw [hne2 hsC]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hl : (7 : ℝ) ^ (-((s : ℝ) + u + c0)) < ‖x2‖ := by
          rw [hn2]
          exact rpow7_lt_rpow7.mpr (by linarith)
        exact hl.trans_le (le_max_of_le_left (le_max_right _ _))
      · have hl : (7 : ℝ) ^ (-((s : ℝ) + u + c0)) < ‖x3‖ := by
          rw [hn3 hsC]
          exact rpow7_lt_rpow7.mpr (by linarith)
        exact hl.trans_le (le_max_right _ _)
  have hτ1 : ‖τ - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hτ' (le_of_eq (by rw [norm_neg, norm_one])))
  have hy : ‖(τ - 1) * v‖ < 1 := by
    rw [norm_mul]
    calc ‖τ - 1‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hτ1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hv1
  have hL : ‖1 + (τ - 1) * v‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_of_eq norm_one) hy.le)
  have hθ : ‖(1 - Z * (1 + (τ - 1) * v)) ^ 3 - 1‖ < 1 := by
    have hsmall : ‖(1 - Z * (1 + (τ - 1) * v)) - 1‖ < 1 := by
      rw [show (1 - Z * (1 + (τ - 1) * v)) - 1 = -(Z * (1 + (τ - 1) * v)) by ring, norm_neg,
        norm_mul]
      calc ‖Z‖ * ‖1 + (τ - 1) * v‖ ≤ ‖Z‖ * 1 := mul_le_mul_of_nonneg_left hL (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hZ1
    exact (norm_pow_sub_one_le hsmall 3).trans_lt hsmall
  have he3b : x4 ≠ 0 → ‖e3‖ < ‖x4‖ := fun hx4ne => by
    rw [he3, norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hx4ne) hθ
  have he3z : x4 = 0 → e3 = 0 := fun hx4z => by rw [he3, hx4z, zero_mul]
  -- pairwise different norms
  have hsC_of : x3 ≠ 0 → sC ≠ 0 := by
    intro hne hsC
    apply hne
    rw [hx3, hsC, map_zero]
    ring
  have hρ_of : x4 ≠ 0 → ρ0 ≠ 0 := by
    intro hne hρ0
    apply hne
    rw [hx4, hρ0, map_zero]
    ring
  have h12 : x1 ≠ 0 → x2 ≠ 0 → ‖x1‖ ≠ ‖x2‖ := by
    intro _ _ heq'
    rw [hn1, hn2] at heq'
    have := rpow7_inj heq'
    exact humw (min (4 * (s : ℤ)) (4 * s + 2 * j0)) (by push_cast; linarith)
  have h13 : x1 ≠ 0 → x3 ≠ 0 → ‖x1‖ ≠ ‖x3‖ := by
    intro _ hne heq'
    rw [hn1, hn3 (hsC_of hne)] at heq'
    have := rpow7_inj heq'
    exact hupw (min (4 * (s : ℤ)) (4 * s + 2 * j0) - 2 * s - 2 * c0) (by push_cast; linarith)
  have h14 : x1 ≠ 0 → x4 ≠ 0 → ‖x1‖ ≠ ‖x4‖ := by
    intro _ hne heq'
    rw [hn1, hn4 (hρ_of hne)] at heq'
    have := rpow7_inj heq'
    exact hwk (min (4 * (s : ℤ)) (4 * s + 2 * j0) - 4 * s - r0) (by push_cast; linarith)
  have h23 : x2 ≠ 0 → x3 ≠ 0 → ‖x2‖ ≠ ‖x3‖ := by
    intro _ hne heq'
    rw [hn2, hn3 (hsC_of hne)] at heq'
    have := rpow7_inj heq'
    exact hwk (-(s : ℤ) - c0) (by push_cast; linarith)
  have h24 : x2 ≠ 0 → x4 ≠ 0 → ‖x2‖ ≠ ‖x4‖ := by
    intro _ hne heq'
    rw [hn2, hn4 (hρ_of hne)] at heq'
    have := rpow7_inj heq'
    exact hu2w (4 * s + r0) (by push_cast; linarith)
  have h34 : x3 ≠ 0 → x4 ≠ 0 → ‖x3‖ ≠ ‖x4‖ := by
    intro hne3 hne4 heq'
    rw [hn3 (hsC_of hne3), hn4 (hρ_of hne4)] at heq'
    have := rpow7_inj heq'
    exact hu (2 * s + r0 - 2 * c0) (by push_cast; linarith)
  exact sum4_ne_zero hx1ne h12 h13 h14 h23 h24 h34 (ultra_add_lt hgb he2b) he3b he3z hsum

end NahmDR.Chart2
