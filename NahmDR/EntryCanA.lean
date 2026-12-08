import NahmDR.EntryData
import NahmDR.Pair23
import NahmDR.Val7

/-!
# Entry (Section 19.2): the canonical datum

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.2. A
canonical datum has the matrix `A_c = (1, -h; -h, τ)` with `h = M/N > 0`, `τ = n/d`, `h ≠ 1`,
`τ ≠ 1`, `τ ≠ h²`.

* `can_eqs`: the squared signed equations `(1 - x)^{2N} y^{2M} = x^{2N}`,
  `(1 - y)^{2Nd} x^{2Md} = y^{2nN}` (the form used by the rows `E1b.n`, `E1b.neg`).
* `can_F1`, `can_casts`: the same equations with the common denominator `2Nd` (the form used by
  the rows `E1b.u` and `R3`).
* `can_units`: (19.4): `X` and `y` are global units, `1 + X`, `1 - y` and `1/x` are integral
  (`Entry.canon_units`).
* `can_local_units`: if `h` is a `7`-adic unit, all four letters are units at every place above
  `7`. With `u = |1 + X|`, `t = |1 - y|`: the second equation gives `t^N = u^M`; if `u < 1`, the
  first one reads `(1 - w)^{2M} = (1 - z)^{2N}` with `|w| = t`, `|z| = u` and unit exponents, so
  `t = u` (`Val7.zpow_unit`), and `u^N = u^M` contradicts `h ≠ 1`.
* `norm_ratC`, `rat_pole`, `norm_mul_nat`: norms of rational numbers in `ℂ₇`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Entry

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap

/-! ## Norms of rational numbers -/

/-- The norm of a rational number in `ℂ₇` is its `7`-adic norm. -/
theorem norm_ratC (q : ℚ) : ‖(q : C7)‖ = ‖(q : ℚ_[7])‖ := by
  rw [← map_ratCast ιQ q, norm_ιQ]

/-- A rational number with a pole at `7` has norm at least `7`. -/
theorem rat_pole {q : ℚ} (h : 1 < ‖(q : C7)‖) : 7 ≤ ‖(q : C7)‖ := by
  have hpos : 0 < ‖(q : C7)‖ := lt_trans zero_lt_one h
  have hlt : ‖((q : C7))⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ h
  have hle := Pair23.rat_seventh (Lemma223.isRat_rat q).inv hlt
  rw [norm_inv] at hle
  have h1 : ‖(q : C7)‖ * ‖(q : C7)‖⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  have h2 : ‖(q : C7)‖ * ‖(q : C7)‖⁻¹ ≤ ‖(q : C7)‖ * (1 / 7) :=
    mul_le_mul_of_nonneg_left hle hpos.le
  linarith

/-- `|h| |N| = |M|` for `h N = M`. -/
theorem norm_mul_nat {h : ℚ} {M N : ℕ} (hhN : h * N = M) :
    ‖(h : C7)‖ * ‖(N : C7)‖ = ‖(M : C7)‖ := by
  have e : (h : C7) * (N : C7) = (M : C7) := by
    have h1 := congrArg (fun q : ℚ => (q : C7)) hhN
    simp only [Rat.cast_mul, Rat.cast_natCast] at h1
    exact h1
  rw [← norm_mul, e]

/-- `|τ| |d| = |n|` for `τ d = n`. -/
theorem norm_mul_int {τ : ℚ} {d : ℕ} {n : ℤ} (hτd : τ * d = n) :
    ‖(τ : C7)‖ * ‖(d : C7)‖ = ‖(n : C7)‖ := by
  have e : (τ : C7) * (d : C7) = (n : C7) := by
    have h1 := congrArg (fun q : ℚ => (q : C7)) hτd
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h1
    exact h1
  rw [← norm_mul, e]

/-- A natural number divisible by `7` is small. -/
theorem small_of_dvd {n : ℕ} (h : 7 ∣ n) : ‖(n : C7)‖ < 1 :=
  Pair23.small_nat (Nat.mod_eq_zero_of_dvd h)

/-- A natural number prime to `7` is a unit. -/
theorem unit_of_not_dvd {n : ℕ} (h : ¬ 7 ∣ n) : ‖(n : C7)‖ = 1 :=
  C7.norm_natCast_eq_one ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr h)

variable {K : Type*} [Field K] [CharZero K]

/-! ## The equations of a canonical datum -/

/-- **The squared signed equations of a canonical datum** `(1, -h; -h, τ)`, `h N = M`,
`τ d = n`. -/
theorem can_eqs {ρ : K →+* ℝ} {h τ B C r : ℚ} {x y : K} (E : EData ρ 1 (-h) τ B C r x y)
    {M N d : ℕ} {n : ℤ} (hhN : h * N = M) (hτd : τ * d = n) :
    (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N) ∧
      (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N) := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr E.hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr E.hy1.symm
  have hhR : (h : ℝ) * (N : ℝ) = (M : ℝ) := by
    have h1 := congrArg (fun q : ℚ => (q : ℝ)) hhN
    simp only [Rat.cast_mul, Rat.cast_natCast] at h1
    exact h1
  have hτR : (τ : ℝ) * (d : ℝ) = (n : ℝ) := by
    have h1 := congrArg (fun q : ℚ => (q : ℝ)) hτd
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h1
    exact h1
  have L1 : lg ρ (1 - x) = lg ρ x + -(h : ℝ) * lg ρ y := by
    have h1 := E.L1
    rw [Rat.cast_one, Rat.cast_neg] at h1
    linear_combination h1
  have L2 : lg ρ (1 - y) = -(h : ℝ) * lg ρ x + (τ : ℝ) * lg ρ y := by
    have h1 := E.L2
    rw [Rat.cast_neg] at h1
    linear_combination h1
  -- the first equation
  have e1 : (((N : ℕ) : ℤ) : ℝ) * lg ρ (1 - x) =
      (((N : ℕ) : ℤ) : ℝ) * lg ρ x + ((-((M : ℕ) : ℤ) : ℤ) : ℝ) * lg ρ y := by
    push_cast
    linear_combination (N : ℝ) * L1 - (lg ρ y) * hhR
  have k1 := mon_eq ρ h1x E.hx0 E.hy0 e1
  -- the second equation
  have e2 : (((N * d : ℕ) : ℤ) : ℝ) * lg ρ (1 - y) =
      ((-((M * d : ℕ) : ℤ) : ℤ) : ℝ) * lg ρ x + ((n * ((N : ℕ) : ℤ) : ℤ) : ℝ) * lg ρ y := by
    push_cast
    linear_combination ((N : ℝ) * (d : ℝ)) * L2 - ((d : ℝ) * lg ρ x) * hhR +
      ((N : ℝ) * lg ρ y) * hτR
  have k2 := mon_eq ρ h1y E.hx0 E.hy0 e2
  refine ⟨?_, ?_⟩
  · have k1' : (1 - x) ^ (2 * N) = x ^ (2 * N) * y ^ (2 * (-((M : ℕ) : ℤ))) := by
      rw [← zpow_natCast (1 - x) (2 * N), ← zpow_natCast x (2 * N), Nat.cast_mul 2 N,
        Nat.cast_ofNat]
      exact k1
    have e0 : (2 * (-((M : ℕ) : ℤ)) + ((2 * M : ℕ) : ℤ)) = 0 := by
      first
        | (push_cast; ring)
        | push_cast
    rw [k1', mul_assoc, ← zpow_natCast y (2 * M), ← zpow_add₀ E.hy0, e0, zpow_zero, mul_one]
  · have a1 : (2 * ((N * d : ℕ) : ℤ)) = ((2 * N * d : ℕ) : ℤ) := by
      first
        | (push_cast; ring)
        | push_cast
    have a2 : (2 * (-((M * d : ℕ) : ℤ))) = -((2 * M * d : ℕ) : ℤ) := by
      first
        | (push_cast; ring)
        | push_cast
    have a3 : (2 * (n * ((N : ℕ) : ℤ))) = 2 * n * N := by ring
    rw [a1, a2, a3, zpow_natCast, zpow_neg, zpow_natCast] at k2
    rw [k2, mul_comm ((x ^ (2 * M * d))⁻¹), mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ E.hx0),
      mul_one]

/-- **The equations with the common denominator `2Nd`.** -/
theorem can_F1 {x y : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0) {M N d : ℕ} {n : ℤ}
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N)) :
    (1 - x) ^ (2 * N * d) = x ^ (((2 * N * d : ℕ) : ℤ)) * y ^ (-((2 * M * d : ℕ) : ℤ)) ∧
      (1 - y) ^ (2 * N * d) = x ^ (-((2 * M * d : ℕ) : ℤ)) * y ^ (2 * n * N) := by
  refine ⟨?_, ?_⟩
  · have e : (1 - x) ^ (2 * N * d) * y ^ (2 * M * d) = x ^ (2 * N * d) := by
      rw [pow_mul (1 - x) (2 * N) d, pow_mul y (2 * M) d, pow_mul x (2 * N) d, ← mul_pow, E1]
    rw [zpow_neg, zpow_natCast, zpow_natCast, ← e, mul_assoc ((1 - x) ^ (2 * N * d)),
      mul_inv_cancel₀ (pow_ne_zero _ hy0), mul_one]
  · rw [zpow_neg, zpow_natCast, ← E2, mul_comm ((1 - y) ^ (2 * N * d)), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hx0), one_mul]

/-- The exponents `2Nd (1, -h, τ)`. -/
theorem can_casts {h τ : ℚ} {M N d : ℕ} {n : ℤ} (hhN : h * N = M) (hτd : τ * d = n) :
    (1 : ℚ) * ((2 * N * d : ℕ) : ℚ) = ((((2 * N * d : ℕ) : ℤ)) : ℚ) ∧
      (-h) * ((2 * N * d : ℕ) : ℚ) = ((-((2 * M * d : ℕ) : ℤ) : ℤ) : ℚ) ∧
      τ * ((2 * N * d : ℕ) : ℚ) = ((2 * n * N : ℤ) : ℚ) := by
  refine ⟨?_, ?_, ?_⟩
  · first
      | (push_cast; ring)
      | push_cast
  · push_cast
    linear_combination (-2 * (d : ℚ)) * hhN
  · push_cast
    linear_combination (2 * (N : ℚ)) * hτd

/-! ## The global units -/

/-- **(19.4)** for a canonical datum: `X` and `y` are global units, `1 + X`, `1 - y`, `1/x` are
integral. Here `n ≠ d` is `τ ≠ 1` and `n N² ≠ M² d` is `τ ≠ h²`. -/
theorem can_units {K : Type*} [Field K] [NumberField K] {M N d : ℕ} {n : ℤ} (hN : 0 < N)
    (hM : 0 < M) (hd : 0 < d) {x y : K} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hnd : n ≠ d) (hτh : n * (N : ℤ) ^ 2 ≠ (M : ℤ) ^ 2 * d) :
    Thm221.IsGlobalUnit (x / (1 - x)) ∧ Thm221.IsGlobalUnit y ∧
      IsIntegral ℤ (1 + x / (1 - x)) ∧ IsIntegral ℤ (1 - y) ∧ IsIntegral ℤ x⁻¹ := by
  obtain ⟨N1, N2⟩ := can_F1 hx0 hy0 E1 E2
  have hNz : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hdz : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hm : 0 < 2 * N * d := Nat.mul_pos (Nat.mul_pos (by norm_num) hN) hd
  have hβ : -((2 * M * d : ℕ) : ℤ) < 0 := by
    have h1 : (0 : ℤ) < ((2 * M * d : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by norm_num) hM) hd
    exact neg_neg_of_pos h1
  have hδ : (2 * n * N : ℤ) ≠ ((2 * N * d : ℕ) : ℤ) := by
    intro h
    apply hnd
    push_cast at h
    have h2 : (2 * (N : ℤ)) * (n - d) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exfalso
      omega
    · exact sub_eq_zero.mp h3
  have hdet : ((2 * N * d : ℕ) : ℤ) * (2 * n * N) ≠ (-((2 * M * d : ℕ) : ℤ)) ^ 2 := by
    intro h
    apply hτh
    push_cast at h
    have h2 : (4 * (d : ℤ)) * (n * (N : ℤ) ^ 2 - (M : ℤ) ^ 2 * d) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exfalso
      omega
    · exact sub_eq_zero.mp h3
  exact canon_units hm hx0 hy0 hx1 hy1 N1 N2 hβ hδ hdet

/-! ## The local units for a `7`-adic unit `h` -/

/-- **All four letters are units above `7`** when `h = M/N` is a `7`-adic unit and `h ≠ 1`
(Section 19.2). -/
theorem can_local_units [FiniteDimensional ℚ K] {M N d : ℕ} {n : ℤ} (hM7 : Nat.Coprime 7 M)
    (hN7 : Nat.Coprime 7 N) (hMN : M ≠ N) (hNpos : 0 < N) (hdpos : 0 < d) {x y : K}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gy : Thm221.IsGlobalUnit y)
    (i1X : IsIntegral ℤ (1 + x / (1 - x))) (i1y : IsIntegral ℤ (1 - y))
    (σ : K →ₐ[ℚ] PadicAlgCl 7) :
    ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have h1X : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have nX : ‖emb σ (x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX σ
  have ny : ‖emb σ y‖ = 1 := Thm221.unit_norm_emb gy σ
  have ule : ‖emb σ (1 + x / (1 - x))‖ ≤ 1 := Thm221.norm_emb_le_one i1X σ
  have tle : ‖emb σ (1 - y)‖ ≤ 1 := Thm221.norm_emb_le_one i1y σ
  have hM0 : M ≠ 0 := by
    intro h0
    rw [h0] at hM7
    exact absurd hM7 (by decide)
  -- the two images and their norms
  obtain ⟨z, hz⟩ : ∃ z : C7, z = emb σ (1 + x / (1 - x)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : C7, w = emb σ (1 - y) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ‖z‖ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖w‖ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ‖emb σ (1 - x)‖ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact norm_nonneg _
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact norm_nonneg _
  have hule : u ≤ 1 := by
    rw [hu, hz]
    exact ule
  have htle : t ≤ 1 := by
    rw [ht, hw]
    exact tle
  have huc : u * c = 1 := by
    rw [hu, hz, hc, ← norm_mul, ← RingHom.map_mul (emb σ), h1X, RingHom.map_one (emb σ),
      norm_one]
  have hxc : ‖emb σ x‖ = c := by
    have e : emb σ (x / (1 - x)) * emb σ (1 - x) = emb σ x := by
      rw [← RingHom.map_mul (emb σ), hXx]
    have e2 := congrArg norm e
    rw [norm_mul, nX, one_mul] at e2
    rw [hc]
    exact e2.symm
  -- the second equation: `t^N = u^M`
  have hA0 : t ^ (2 * N * d) * c ^ (2 * M * d) = 1 := by
    have e := congrArg (fun k : K => ‖emb σ k‖) E2
    simp only [map_mul, map_pow, map_zpow₀, norm_mul, norm_pow, norm_zpow] at e
    rw [ny, one_zpow, hxc, ← hw, ← ht] at e
    exact e
  have hA1 : t ^ (2 * N * d) = u ^ (2 * M * d) := by
    have h1 : u ^ (2 * M * d) * c ^ (2 * M * d) = 1 := by rw [← mul_pow, huc, one_pow]
    calc t ^ (2 * N * d) = t ^ (2 * N * d) * (u ^ (2 * M * d) * c ^ (2 * M * d)) := by
          rw [h1, mul_one]
      _ = t ^ (2 * N * d) * c ^ (2 * M * d) * u ^ (2 * M * d) := by ring
      _ = u ^ (2 * M * d) := by rw [hA0, one_mul]
  have hA : t ^ N = u ^ M := by
    have h2 : (t ^ N) ^ (2 * d) = (u ^ M) ^ (2 * d) := by
      have e1 : N * (2 * d) = 2 * N * d := by ring
      have e2 : M * (2 * d) = 2 * M * d := by ring
      rw [← pow_mul, ← pow_mul, e1, e2]
      exact hA1
    have hd2 : 2 * d ≠ 0 := by omega
    exact (pow_left_inj₀ (pow_nonneg ht0 N) (pow_nonneg hu0 M) hd2).mp h2
  -- `u = 1`
  have hu1 : u = 1 := by
    by_contra hne
    have hlt : u < 1 := lt_of_le_of_ne hule hne
    have hupos : 0 < u := by
      rcases hu0.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h, zero_mul] at huc
        exact zero_ne_one huc
    have htlt : t < 1 := by
      by_contra hge
      have ht1 : t = 1 := le_antisymm htle (not_lt.mp hge)
      have hA' := hA
      rw [ht1, one_pow] at hA'
      have h3 := pow_lt_one₀ hu0 hlt hM0
      linarith
    -- the first equation: `(1 - w)^{2M} = (1 - z)^{2N}`
    have e : y ^ (2 * M) = (x / (1 - x)) ^ (2 * N) := by
      apply mul_right_cancel₀ (pow_ne_zero (2 * N) h1x)
      rw [← mul_pow, hXx, mul_comm (y ^ (2 * M)), E1]
    have hy' : emb σ y = 1 + -w := by
      rw [hw, RingHom.map_sub (emb σ), RingHom.map_one (emb σ)]
      ring
    have hX' : emb σ (x / (1 - x)) = -(1 + -z) := by
      rw [hz, RingHom.map_add (emb σ), RingHom.map_one (emb σ)]
      ring
    have eC : (1 + -w) ^ (((2 * M : ℕ)) : ℤ) = (1 + -z) ^ (((2 * N : ℕ)) : ℤ) := by
      rw [zpow_natCast, zpow_natCast]
      have e2 := congrArg (emb σ) e
      rw [RingHom.map_pow (emb σ), RingHom.map_pow (emb σ), hy', hX',
        Even.neg_pow (show Even (2 * N) from ⟨N, by ring⟩)] at e2
      exact e2
    have nM : ‖((((2 * M : ℕ)) : ℤ) : C7)‖ = 1 := by
      rw [Int.cast_natCast]
      exact C7.norm_natCast_eq_one (Nat.Coprime.mul_right (by decide) hM7)
    have nN : ‖((((2 * N : ℕ)) : ℤ) : C7)‖ = 1 := by
      rw [Int.cast_natCast]
      exact C7.norm_natCast_eq_one (Nat.Coprime.mul_right (by decide) hN7)
    have hw1 : ‖-w‖ < 1 := by
      rw [norm_neg, ← ht]
      exact htlt
    have hz1 : ‖-z‖ < 1 := by
      rw [norm_neg, ← hu]
      exact hlt
    have r1 : ‖(1 + -w) ^ (((2 * M : ℕ)) : ℤ) - 1‖ = ‖-w‖ := Val7.zpow_unit hw1 nM
    have r2 : ‖(1 + -z) ^ (((2 * N : ℕ)) : ℤ) - 1‖ = ‖-z‖ := Val7.zpow_unit hz1 nN
    rw [eC, r2, norm_neg, norm_neg, ← hu, ← ht] at r1
    -- `r1 : u = t`
    have hA' := hA
    rw [← r1] at hA'
    exact hMN ((pow_right_inj₀ hupos hne).mp hA').symm
  have ht1 : t = 1 := by
    have hA' := hA
    rw [hu1, one_pow] at hA'
    exact (pow_eq_one_iff_of_nonneg ht0 hNpos.ne').mp hA'
  have hc1 : c = 1 := by
    have h := huc
    rw [hu1, one_mul] at h
    exact h
  refine ⟨?_, ?_, ny, ?_⟩
  · rw [hxc, hc1]
  · rw [← hc, hc1]
  · rw [← hw, ← ht, ht1]

end NahmDR.Entry
