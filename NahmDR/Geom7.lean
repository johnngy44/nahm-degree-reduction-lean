import NahmDR.Disc7

/-!
# Geometric decay and the norm estimates of Lemma 11.11

Tools for the proof of Lemma 11.11 (Section 11.15 of arXiv:2611.12868).

* `geomRing θ`: series over `O7` with `‖aₙ‖ ≤ θⁿ`, a subring. For `θ < 1` its members have
  coefficients tending to zero (`null_of_mem_geomRing`); `X · g` keeps that property
  (`null_X_mul`). `U(c t)` lies in it when `θ⁶ ≥ 7‖c‖⁶` (`Useries_mem_geomRing`).
* `exists_norm_btwn`: the norms of `ℂ₇` are dense, `a < ‖c‖ < b`. This is the choice of the
  radius `7^{-ρ}` strictly between the nonunit points and `7^{-1/6}`.
* `norm_FB_ge`: `‖B²/2 - 1/24‖ ≥ max(1, ‖B‖²)` for `B ∈ ℚ₇`, because `3` is not a square
  modulo `7`.
* `norm_ge_seven_of_one_lt`: a `7`-adic number of norm `> 1` has norm `≥ 7`.
* `lt_of_sq_eq`: the AM-GM step for the mixed shift term.
-/

open PowerSeries Filter Topology

namespace NahmDR.Gauss7

open NahmDR.Strassmann NahmDR.Branch7

/-- `ℂ₇` has characteristic zero. -/
instance : CharZero C7 :=
  ⟨fun m n hmn => by
    have h : ιQ (m : ℚ_[7]) = ιQ (n : ℚ_[7]) := by rw [map_natCast, map_natCast]; exact hmn
    exact Nat.cast_injective (ιQ.injective h)⟩

theorem C7.norm_two : ‖(2 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 2) (by decide)

theorem C7.norm_twelve : ‖(12 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 12) (by decide)

theorem C7.norm_24 : ‖(24 : C7)‖ = 1 := by
  simpa using C7.norm_natCast_eq_one (N := 24) (by decide)

theorem C7.norm_seven : ‖(7 : C7)‖ = 7⁻¹ := by
  have h : ‖((7 : ℕ) : ℚ_[7])‖ = ((7 : ℝ) ^ padicValNat 7 7)⁻¹ := by
    rw [← norm_natCast_inv 7 (by norm_num), inv_inv]
  have e : (7 : C7) = ιQ (7 : ℚ_[7]) := (map_ofNat ιQ 7).symm
  have e' : ((7 : ℕ) : ℚ_[7]) = 7 := by norm_num
  rw [e, norm_ιQ, ← e', h]
  simp

theorem ultra_add_lt {x y : C7} {M : ℝ} (hx : ‖x‖ < M) (hy : ‖y‖ < M) : ‖x + y‖ < M :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

theorem norm_lt_one_of_seven {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) : ‖c‖ < 1 := by
  by_contra hge
  push_neg at hge
  have : 1 ≤ ‖c‖ ^ 6 := one_le_pow₀ hge
  linarith

/-! ## Series with geometric decay -/

/-- Series over `O7` with `‖aₙ‖ ≤ θⁿ` for every `n`. -/
noncomputable def geomRing {θ : ℝ} (hθ : 0 ≤ θ) : Subring (PowerSeries O7) where
  carrier := {g | ∀ n, ‖((coeff n g : O7) : C7)‖ ≤ θ ^ n}
  mul_mem' {f g} hf hg n := by
    have hf' : ∀ k, ‖((coeff k f : O7) : C7)‖ ≤ θ ^ k := hf
    have hg' : ∀ k, ‖((coeff k g : O7) : C7)‖ ≤ θ ^ k := hg
    show ‖((coeff n (f * g) : O7) : C7)‖ ≤ θ ^ n
    have e : ((coeff n (f * g) : O7) : C7) =
        ∑ p ∈ Finset.antidiagonal n, ((coeff p.1 f : O7) : C7) * ((coeff p.2 g : O7) : C7) := by
      rw [coeff_mul]
      exact (map_sum O7.subtype _ _).trans (Finset.sum_congr rfl fun p _ => map_mul O7.subtype _ _)
    rw [e]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hθ n) fun p hp => ?_
    rw [norm_mul, ← Finset.mem_antidiagonal.mp hp, pow_add]
    exact mul_le_mul (hf' p.1) (hg' p.2) (norm_nonneg _) (pow_nonneg hθ _)
  one_mem' n := by
    show ‖((coeff n (1 : PowerSeries O7) : O7) : C7)‖ ≤ θ ^ n
    rw [coeff_one]
    split_ifs with h
    · subst h
      simp
    · simp only [ZeroMemClass.coe_zero, norm_zero]
      exact pow_nonneg hθ n
  add_mem' {f g} hf hg n := by
    have hf' : ‖((coeff n f : O7) : C7)‖ ≤ θ ^ n := hf n
    have hg' : ‖((coeff n g : O7) : C7)‖ ≤ θ ^ n := hg n
    show ‖((coeff n (f + g) : O7) : C7)‖ ≤ θ ^ n
    rw [map_add, AddMemClass.coe_add]
    exact (C7.isNonarchimedean _ _).trans (max_le hf' hg')
  zero_mem' n := by
    show ‖((coeff n (0 : PowerSeries O7) : O7) : C7)‖ ≤ θ ^ n
    simp only [map_zero, ZeroMemClass.coe_zero, norm_zero]
    exact pow_nonneg hθ n
  neg_mem' {f} hf n := by
    have hf' : ‖((coeff n f : O7) : C7)‖ ≤ θ ^ n := hf n
    show ‖((coeff n (-f) : O7) : C7)‖ ≤ θ ^ n
    rw [map_neg]
    show ‖-((coeff n f : O7) : C7)‖ ≤ θ ^ n
    rw [norm_neg]
    exact hf'

theorem mem_geomRing {θ : ℝ} (hθ : 0 ≤ θ) {g : PowerSeries O7} :
    g ∈ geomRing hθ ↔ ∀ n, ‖((coeff n g : O7) : C7)‖ ≤ θ ^ n := Iff.rfl

theorem null_of_mem_geomRing {θ : ℝ} {hθ : 0 ≤ θ} (hθ1 : θ < 1) {g : PowerSeries O7}
    (hg : g ∈ geomRing hθ) : StrassmannC.Null fun n => ((coeff n g : O7) : C7) := by
  unfold StrassmannC.Null
  exact squeeze_zero (fun _ => norm_nonneg _) ((mem_geomRing hθ).mp hg)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ1)

theorem null_X_mul {g : PowerSeries O7}
    (hg : StrassmannC.Null fun n => ((coeff n g : O7) : C7)) :
    StrassmannC.Null fun n => ((coeff n (X * g) : O7) : C7) := by
  unfold StrassmannC.Null at hg ⊢
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [coeff_succ_X_mul] using hg

theorem C_mem_geomRing {θ : ℝ} (hθ : 0 ≤ θ) (a : O7) : C a ∈ geomRing hθ := by
  rw [mem_geomRing]
  intro n
  rw [coeff_C]
  split_ifs with h
  · subst h
    rw [pow_zero]
    exact mem_O7.mp a.2
  · simp only [ZeroMemClass.coe_zero, norm_zero]
    exact pow_nonneg hθ n

theorem CX_mem_geomRing {θ : ℝ} (hθ : 0 ≤ θ) (a : O7) (ha : ‖(a : C7)‖ ≤ θ) :
    C a * X ∈ geomRing hθ := by
  rw [mem_geomRing]
  intro n
  rw [coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h
    rw [mul_one, pow_one]
    exact ha
  · rw [mul_zero]
    simp only [ZeroMemClass.coe_zero, norm_zero]
    exact pow_nonneg hθ n

/-- `U(c t)` has `‖uₙ cⁿ‖ ≤ θⁿ` as soon as `θ⁶ ≥ 7‖c‖⁶`, since `7^{v₇(n+1)} ≤ 7^{n/6}`. -/
theorem Useries_mem_geomRing (h : ℤ_[7]) {c : C7} (hc : 7 * ‖c‖ ^ 6 < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθc : 7 * ‖c‖ ^ 6 ≤ θ ^ 6) : Useries h hc ∈ geomRing hθ := by
  rw [mem_geomRing]
  intro n
  rw [Useries, coeff_mk]
  show ‖ιQ (uCoeff h n) * c ^ n‖ ≤ θ ^ n
  rw [norm_mul, norm_pow, norm_ιQ]
  have h1 : ‖uCoeff h n‖ * ‖c‖ ^ n ≤ (7 : ℝ) ^ padicValNat 7 (n + 1) * ‖c‖ ^ n :=
    mul_le_mul_of_nonneg_right (norm_uCoeff_le h n) (pow_nonneg (norm_nonneg _) n)
  refine h1.trans ?_
  have h2 : ((7 : ℝ) ^ padicValNat 7 (n + 1) * ‖c‖ ^ n) ^ 6 ≤ (θ ^ n) ^ 6 := by
    calc ((7 : ℝ) ^ padicValNat 7 (n + 1) * ‖c‖ ^ n) ^ 6
        = (7 : ℝ) ^ (6 * padicValNat 7 (n + 1)) * ‖c‖ ^ (6 * n) := by ring
      _ ≤ (7 : ℝ) ^ n * ‖c‖ ^ (6 * n) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (six_mul_padicValNat_le n)) (by positivity)
      _ = (7 * ‖c‖ ^ 6) ^ n := by ring
      _ ≤ (θ ^ 6) ^ n := pow_le_pow_left₀ (by positivity) hθc n
      _ = (θ ^ n) ^ 6 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (pow_nonneg hθ n) (by norm_num)).mp h2

/-! ## Sequences tending to zero, and their sums -/

theorem null_add {f g : ℕ → C7} (hf : StrassmannC.Null f) (hg : StrassmannC.Null g) :
    StrassmannC.Null fun n => f n + g n := by
  unfold StrassmannC.Null at *
  have h := hf.add hg
  rw [add_zero] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_add_le _ _) h

theorem null_mul_left (κ : C7) {f : ℕ → C7} (hf : StrassmannC.Null f) :
    StrassmannC.Null fun n => κ * f n := by
  unfold StrassmannC.Null at *
  have h := hf.const_mul ‖κ‖
  rw [mul_zero] at h
  simpa only [norm_mul] using h

theorem null_of_eventually_zero {f : ℕ → C7} (N : ℕ) (hf : ∀ n, N ≤ n → f n = 0) :
    StrassmannC.Null f := by
  unfold StrassmannC.Null
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [hf n hn, norm_zero]

theorem hasSum_ev {g : ℕ → C7} (hg : StrassmannC.Null g) {x : C7} (hx : ‖x‖ ≤ 1) :
    HasSum (fun n => g n * x ^ n) (StrassmannC.ev g x) :=
  (hg.term hx).summable.hasSum

/-! ## Evaluation at constants and at `X` -/

theorem evO_C (a : O7) {t : O7} (ht : ‖(t : C7)‖ < 1) : evO t ht (C a) = a := by
  rw [evO, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C, RingHom.id_apply]

theorem evO_X {t : O7} (ht : ‖(t : C7)‖ < 1) : evO t ht X = t := by
  rw [evO, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

/-! ## Real roots and the density of `|ℂ₇^×|` -/

theorem exists_sixth_root (x : ℝ) (hx : 0 ≤ x) : ∃ y : ℝ, 0 ≤ y ∧ y ^ 6 = x :=
  ⟨x ^ ((6 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg hx _, Real.rpow_inv_natCast_pow hx (by norm_num)⟩

/-- **The value group of `ℂ₇` is dense.** For `0 < a < b` there is `c` with `a < ‖c‖ < b`:
take `ρ ∈ ℚ` with `7^ρ ∈ (a, b)` and a root `z` of `z^q = 7^{-p}` in `ℚ̄₇`, `ρ = p/q`. -/
theorem exists_norm_btwn {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ c : C7, a < ‖c‖ ∧ ‖c‖ < b := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 7) ha hab)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((7 : PadicAlgCl 7) ^ (-ρ.num)) ρ.den_pos
  have hcq : ‖ιA z‖ ^ ρ.den = (7 : ℝ) ^ ρ.num := by
    rw [← norm_pow, ← map_pow, hz, map_zpow₀, map_ofNat, norm_zpow, C7.norm_seven, inv_zpow',
      neg_neg]
  have hq : ρ.den ≠ 0 := ρ.den_nz
  have hc : ‖ιA z‖ = (7 : ℝ) ^ (ρ : ℝ) := by
    calc ‖ιA z‖ = (‖ιA z‖ ^ ρ.den) ^ ((ρ.den : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (norm_nonneg _) hq).symm
      _ = ((7 : ℝ) ^ ρ.num) ^ ((ρ.den : ℝ)⁻¹) := by rw [hcq]
      _ = (7 : ℝ) ^ ((ρ.num : ℝ) * (ρ.den : ℝ)⁻¹) := by
          rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
      _ = (7 : ℝ) ^ (ρ : ℝ) := by rw [Rat.cast_def, div_eq_mul_inv]
  refine ⟨ιA z, ?_, ?_⟩
  · calc a = (7 : ℝ) ^ Real.logb 7 a := (Real.rpow_logb (by norm_num) (by norm_num) ha).symm
      _ < (7 : ℝ) ^ (ρ : ℝ) := (Real.rpow_lt_rpow_left_iff (by norm_num)).mpr h1
      _ = ‖ιA z‖ := hc.symm
  · calc ‖ιA z‖ = (7 : ℝ) ^ (ρ : ℝ) := hc
      _ < (7 : ℝ) ^ Real.logb 7 b := (Real.rpow_lt_rpow_left_iff (by norm_num)).mpr h2
      _ = b := Real.rpow_logb (by norm_num) (by norm_num) hb

/-! ## The norm estimates -/

/-- `F_B = B²/2 - 1/24 = (12B² - 1)/24` has norm at least `max(1, ‖B‖²)`: for `‖B‖ ≤ 1` the
reduction `12 B̄² - 1` is nonzero because `3` is not a square modulo `7`. -/
theorem norm_FB_ge (B : ℚ_[7]) :
    1 ≤ ‖ιQ B ^ 2 / 2 - 1 / 24‖ ∧ ‖ιQ B‖ ^ 2 ≤ ‖ιQ B ^ 2 / 2 - 1 / 24‖ := by
  have e : ιQ B ^ 2 / 2 - 1 / 24 = (12 * ιQ B ^ 2 - 1) / 24 := by ring
  rw [e, norm_div, C7.norm_24, div_one]
  rcases le_or_gt ‖ιQ B‖ 1 with hle | hgt
  · have hB : ‖B‖ ≤ 1 := by rwa [norm_ιQ] at hle
    set z : ℤ_[7] := ⟨B, hB⟩
    have e2 : 12 * ιQ B ^ 2 - 1 = ιC (12 * z ^ 2 - 1) := by
      rw [map_sub, map_mul, map_pow, map_ofNat, map_one]
      rfl
    have hu : ‖(12 * z ^ 2 - 1 : ℤ_[7])‖ = 1 := by
      by_contra hne
      have hlt : ‖(12 * z ^ 2 - 1 : ℤ_[7])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne
      have hmem : (12 * z ^ 2 - 1 : ℤ_[7]) ∈ IsLocalRing.maximalIdeal ℤ_[7] :=
        (IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.mem_nonunits.mpr hlt)
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_mul, map_pow, map_ofNat,
        map_one] at hmem
      have key : ∀ w : ZMod 7, 12 * w ^ 2 - 1 ≠ 0 := by decide
      exact key _ hmem
    have h1 : ‖12 * ιQ B ^ 2 - 1‖ = 1 := by rw [e2, norm_ιC, hu]
    rw [h1]
    exact ⟨le_rfl, pow_le_one₀ (norm_nonneg _) hle⟩
  · have hpow : 1 < ‖ιQ B‖ ^ 2 := one_lt_pow₀ hgt (by norm_num)
    have hne : ‖12 * ιQ B ^ 2‖ ≠ ‖(-1 : C7)‖ := by
      rw [norm_mul, C7.norm_twelve, one_mul, norm_pow, norm_neg, norm_one]
      exact hpow.ne'
    have h1 : ‖12 * ιQ B ^ 2 - 1‖ = ‖ιQ B‖ ^ 2 := by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_mul,
        C7.norm_twelve, one_mul, norm_pow, norm_neg, norm_one]
      exact max_eq_left hpow.le
    rw [h1]
    exact ⟨hpow.le, le_rfl⟩

/-- A `7`-adic number of norm `> 1` has norm `≥ 7`. -/
theorem norm_ge_seven_of_one_lt {q : ℚ_[7]} (hq : 1 < ‖q‖) : 7 ≤ ‖q‖ := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    norm_num at hq
  rw [Padic.norm_eq_zpow_neg_valuation hq0] at hq ⊢
  have hk : 0 < -q.valuation := by
    by_contra hk
    push_neg at hk
    have := zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ ((7 : ℕ) : ℝ)) hk
    linarith
  calc (7 : ℝ) = ((7 : ℕ) : ℝ) ^ (1 : ℤ) := by norm_num
    _ ≤ ((7 : ℕ) : ℝ) ^ (-q.valuation) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- `‖κ s‖ < M` when `‖κ‖ ≤ M`, `M > 0` and `‖s‖ < 1`. -/
theorem ultra_mul_lt_of_small {κ s : C7} {M : ℝ} (hκ : ‖κ‖ ≤ M) (hM : 0 < M) (hs : ‖s‖ < 1) :
    ‖κ * s‖ < M := by
  rw [norm_mul]
  rcases (norm_nonneg κ).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact hM
  · exact (mul_lt_of_lt_one_right hpos hs).trans_le hκ

/-- `‖κ s‖ < M` when `‖κ‖ < M` and `‖s‖ ≤ 1`. -/
theorem ultra_mul_lt_of_le_one {κ s : C7} {M : ℝ} (hκ : ‖κ‖ < M) (hs : ‖s‖ ≤ 1) :
    ‖κ * s‖ < M := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hs).trans_lt hκ

/-- **AM-GM for the mixed term.** If `x² = y z w` with `y, z ≤ M` and `0 ≤ w < 1`, then `x < M`. -/
theorem lt_of_sq_eq {x y z w M : ℝ} (hx : 0 ≤ x) (hz0 : 0 ≤ z) (hM : 0 < M)
    (hy : y ≤ M) (hz : z ≤ M) (hw0 : 0 ≤ w) (hw : w < 1) (h : x ^ 2 = y * z * w) : x < M := by
  have h2 : y * z ≤ M * M := mul_le_mul hy hz hz0 hM.le
  have h3 : y * z * w ≤ M * M * w := mul_le_mul_of_nonneg_right h2 hw0
  have h4 : M * M * w < M * M := mul_lt_of_lt_one_right (mul_pos hM hM) hw
  have h5 : x ^ 2 < M ^ 2 := by
    rw [h, sq]
    exact h3.trans_lt h4
  exact (pow_lt_pow_iff_left₀ hx hM.le (by norm_num)).mp h5

end NahmDR.Gauss7
