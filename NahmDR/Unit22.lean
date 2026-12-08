import NahmDR.ProdExtra
import NahmDR.Ncap
import NahmDR.Geom7

/-!
# Uniqueness of the lift at a determinant-unit point

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 22.4 and the
proof of Lemma 22.3: "A rational support point on `D ≠ 0` has actual Nahm local length one."

Let `A = (a b; b d)` have rational entries with common denominator `m` prime to `7`,
`a = α/m`, `b = β/m`, `d = δ/m`. The Nahm equations are

  `(1 - x)^m = x^α y^β`,  `(1 - y)^m = x^β y^δ`.

`unit_unique`: two solutions in `ℂ₇` with `x, 1 - x, y, 1 - y` units, congruent to each other,
are equal if `D = (a + X)(d + Y) - b²` is a unit at one of them (`X = x/(1 - x)`,
`Y = y/(1 - y)`). Proof: write `x' = x(1 + s)`, `y' = y(1 + t)`. Then
`1 - x' = (1 - x)(1 - Xs)`, and dividing the equations gives

  `(1 - Xs)^m = (1 + s)^α (1 + t)^β`,  `(1 - Yt)^m = (1 + s)^β (1 + t)^δ`.

To first order these are `(α + mX)s + βt = 0`, `βs + (δ + mY)t = 0`, with errors at most
`ε² = max(‖s‖, ‖t‖)²`. The determinant of this system is `m²D`, a unit, so `ε ≤ ε²` and `ε = 0`.

`unit_embeddings_le_one`: for `K = ℚ(x, y)`, if all determinant-unit places of `K` in `ℂ₇` have
the same residues of `X` and `Y`, there is at most one of them.
-/

noncomputable section

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra NahmDR.ProdExtra NahmDR.Ncap

namespace NahmDR.Unit22

/-! ## Norms -/

theorem nmul_le {x y : C7} {A B : ℝ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) : ‖x * y‖ ≤ A * B := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg y) ((norm_nonneg x).trans hx)

theorem nsub_le {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact nle_add hx (by rw [norm_neg]; exact hy)

/-! ## The linear part of an equation -/

/-- First order of a product of two binomial powers. -/
theorem two_zpow {s t : C7} {ε : ℝ} (hs : ‖s‖ ≤ ε) (ht : ‖t‖ ≤ ε) (hε : ε < 1) (p q : ℤ) :
    ∃ R : C7, ‖R‖ ≤ ε ^ 2 ∧
      (1 + s) ^ p * (1 + t) ^ q = 1 + (p : C7) * s + (q : C7) * t + R := by
  have hε0 : 0 ≤ ε := (norm_nonneg s).trans hs
  have hε2 : ε ^ 2 ≤ ε := by
    calc ε ^ 2 = ε * ε := sq ε
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hε.le hε0
      _ = ε := mul_one ε
  obtain ⟨S, hS, eS⟩ := binom_zpow (lt_of_le_of_lt hs hε) p
  obtain ⟨T, hT, eT⟩ := binom_zpow (lt_of_le_of_lt ht hε) q
  obtain ⟨V, hV⟩ : ∃ V : C7, V = (1 + t) ^ q := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : C7, W = (1 + s) ^ p := ⟨_, rfl⟩
  rw [← hV] at eT
  rw [← hW] at eS
  rw [← hV, ← hW]
  have n1 : ‖t ^ 2 * T‖ ≤ ε ^ 2 := by
    have e : t ^ 2 * T = t * t * T := by ring
    rw [e]
    calc ‖t * t * T‖ ≤ ε * ε * 1 := nmul_le (nmul_le ht ht) hT
      _ = ε ^ 2 := by ring
  have n2 : ‖(q : C7) * t + t ^ 2 * T‖ ≤ ε := by
    refine nle_add ?_ (n1.trans hε2)
    calc ‖(q : C7) * t‖ ≤ 1 * ε := nmul_le (norm_int_le q) ht
      _ = ε := one_mul ε
  have n3 : ‖(p : C7) * s * ((q : C7) * t + t ^ 2 * T)‖ ≤ ε ^ 2 := by
    calc ‖(p : C7) * s * ((q : C7) * t + t ^ 2 * T)‖ ≤ 1 * ε * ε :=
          nmul_le (nmul_le (norm_int_le p) hs) n2
      _ = ε ^ 2 := by ring
  have nV : ‖V‖ ≤ 1 := by
    rw [eT, add_assoc]
    exact nle_add (le_of_eq norm_one) (n2.trans hε.le)
  have n4 : ‖s ^ 2 * S * V‖ ≤ ε ^ 2 := by
    have e : s ^ 2 * S * V = s * s * S * V := by ring
    rw [e]
    calc ‖s * s * S * V‖ ≤ ε * ε * 1 * 1 := nmul_le (nmul_le (nmul_le hs hs) hS) nV
      _ = ε ^ 2 := by ring
  refine ⟨t ^ 2 * T + (p : C7) * s * ((q : C7) * t + t ^ 2 * T) + s ^ 2 * S * V,
    nle_add (nle_add n1 n3) n4, ?_⟩
  linear_combination V * eS + (1 + (p : C7) * s) * eT

/-- **The linear part of one Nahm equation between two nearby points.** -/
theorem lin_eq {m : ℕ} {p q : ℤ} {X s t : C7} {ε : ℝ} (hX : ‖X‖ ≤ 1) (hs : ‖s‖ ≤ ε)
    (ht : ‖t‖ ≤ ε) (hε : ε < 1) (h : (1 + -(X * s)) ^ m = (1 + s) ^ p * (1 + t) ^ q) :
    ‖((p : C7) + m * X) * s + (q : C7) * t‖ ≤ ε ^ 2 := by
  have hXs : ‖-(X * s)‖ ≤ ε := by
    rw [norm_neg]
    calc ‖X * s‖ ≤ 1 * ε := nmul_le hX hs
      _ = ε := one_mul ε
  obtain ⟨S, hS, eS⟩ := binom_zpow (lt_of_le_of_lt hXs hε) (m : ℤ)
  rw [zpow_natCast, Int.cast_natCast] at eS
  obtain ⟨R, hR, eR⟩ := two_zpow hs ht hε p q
  obtain ⟨Q, hQ⟩ : ∃ Q : C7, Q = (1 + s) ^ p * (1 + t) ^ q := ⟨_, rfl⟩
  rw [← hQ] at eR h
  obtain ⟨P, hP⟩ : ∃ P : C7, P = (1 + -(X * s)) ^ m := ⟨_, rfl⟩
  rw [← hP] at eS h
  have e : ((p : C7) + m * X) * s + (q : C7) * t = -(X * s) * -(X * s) * S - R := by
    linear_combination eS - eR - h
  rw [e]
  refine nsub_le ?_ hR
  calc ‖-(X * s) * -(X * s) * S‖ ≤ ε * ε * 1 := nmul_le (nmul_le hXs hXs) hS
    _ = ε ^ 2 := by ring

/-- Cramer's rule for a system with unit determinant and small right-hand sides. -/
theorem cramer_small {A Bc Dd s t : C7} {ε : ℝ} (hA : ‖A‖ ≤ 1) (hB : ‖Bc‖ ≤ 1)
    (hD : ‖Dd‖ ≤ 1) (hΔ : ‖A * Dd - Bc ^ 2‖ = 1) (h1 : ‖A * s + Bc * t‖ ≤ ε ^ 2)
    (h2 : ‖Dd * t + Bc * s‖ ≤ ε ^ 2) : ‖s‖ ≤ ε ^ 2 ∧ ‖t‖ ≤ ε ^ 2 := by
  have es : (A * Dd - Bc ^ 2) * s = Dd * (A * s + Bc * t) - Bc * (Dd * t + Bc * s) := by ring
  have et : (A * Dd - Bc ^ 2) * t = A * (Dd * t + Bc * s) - Bc * (A * s + Bc * t) := by ring
  have ns : ‖s‖ = ‖(A * Dd - Bc ^ 2) * s‖ := by rw [norm_mul, hΔ, one_mul]
  have nt : ‖t‖ = ‖(A * Dd - Bc ^ 2) * t‖ := by rw [norm_mul, hΔ, one_mul]
  have b1 : ∀ c z : C7, ‖c‖ ≤ 1 → ‖z‖ ≤ ε ^ 2 → ‖c * z‖ ≤ ε ^ 2 := by
    intro c z hc hz
    calc ‖c * z‖ ≤ 1 * ε ^ 2 := nmul_le hc hz
      _ = ε ^ 2 := one_mul _
  refine ⟨?_, ?_⟩
  · rw [ns, es]
    exact nsub_le (b1 _ _ hD h1) (b1 _ _ hB h2)
  · rw [nt, et]
    exact nsub_le (b1 _ _ hA h2) (b1 _ _ hB h1)

/-! ## Uniqueness in a residue disc -/

/-- **Two congruent solutions of the Nahm equations at a determinant-unit point are equal.** -/
theorem unit_unique {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {a b d x y x' y' X Y : C7}
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (hx : ‖x‖ = 1) (h1x : ‖1 - x‖ = 1) (hy : ‖y‖ = 1) (h1y : ‖1 - y‖ = 1)
    (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (E1' : (1 - x') ^ m = x' ^ α * y' ^ β) (E2' : (1 - y') ^ m = x' ^ β * y' ^ δ)
    (hD : ‖hessDet a b d X Y‖ = 1) (hxx : ‖x' - x‖ < 1) (hyy : ‖y' - y‖ < 1) :
    x' = x ∧ y' = y := by
  have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
  have h1x0 : 1 - x ≠ 0 := fun h => by rw [h, norm_zero] at h1x; exact zero_ne_one h1x
  have h1y0 : 1 - y ≠ 0 := fun h => by rw [h, norm_zero] at h1y; exact zero_ne_one h1y
  have nX : ‖X‖ = 1 := by
    have e := congrArg norm hXx
    rwa [norm_mul, h1x, mul_one, hx] at e
  have nY : ‖Y‖ = 1 := by
    have e := congrArg norm hYy
    rwa [norm_mul, h1y, mul_one, hy] at e
  have nm : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  -- the deviations
  obtain ⟨s, hs⟩ : ∃ s : C7, s = (x' - x) / x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : C7, t = (y' - y) / y := ⟨_, rfl⟩
  have hsx : s * x = x' - x := by
    rw [hs]
    exact div_mul_cancel₀ _ hx0
  have hty : t * y = y' - y := by
    rw [ht]
    exact div_mul_cancel₀ _ hy0
  have ns : ‖s‖ = ‖x' - x‖ := by rw [hs, norm_div, hx, div_one]
  have nt : ‖t‖ = ‖y' - y‖ := by rw [ht, norm_div, hy, div_one]
  have ex' : x' = x * (1 + s) := by linear_combination (-1 : C7) * hsx
  have ey' : y' = y * (1 + t) := by linear_combination (-1 : C7) * hty
  have e1x : 1 - x' = (1 - x) * (1 + -(X * s)) := by linear_combination hsx + s * hXx
  have e1y : 1 - y' = (1 - y) * (1 + -(Y * t)) := by linear_combination hty + t * hYy
  -- the equations between the deviations
  have k1 : (1 + -(X * s)) ^ m = (1 + s) ^ α * (1 + t) ^ β := by
    have h : (1 - x) ^ m * (1 + -(X * s)) ^ m =
        (1 - x) ^ m * ((1 + s) ^ α * (1 + t) ^ β) := by
      calc (1 - x) ^ m * (1 + -(X * s)) ^ m = (1 - x') ^ m := by rw [e1x, mul_pow]
        _ = (x * (1 + s)) ^ α * (y * (1 + t)) ^ β := by rw [E1', ← ex', ← ey']
        _ = x ^ α * (1 + s) ^ α * (y ^ β * (1 + t) ^ β) := by rw [mul_zpow, mul_zpow]
        _ = x ^ α * y ^ β * ((1 + s) ^ α * (1 + t) ^ β) := mul_mul_mul_comm _ _ _ _
        _ = (1 - x) ^ m * ((1 + s) ^ α * (1 + t) ^ β) := by rw [E1]
    exact mul_left_cancel₀ (pow_ne_zero m h1x0) h
  have k2 : (1 + -(Y * t)) ^ m = (1 + t) ^ δ * (1 + s) ^ β := by
    have h : (1 - y) ^ m * (1 + -(Y * t)) ^ m =
        (1 - y) ^ m * ((1 + t) ^ δ * (1 + s) ^ β) := by
      calc (1 - y) ^ m * (1 + -(Y * t)) ^ m = (1 - y') ^ m := by rw [e1y, mul_pow]
        _ = (x * (1 + s)) ^ β * (y * (1 + t)) ^ δ := by rw [E2', ← ex', ← ey']
        _ = x ^ β * (1 + s) ^ β * (y ^ δ * (1 + t) ^ δ) := by rw [mul_zpow, mul_zpow]
        _ = x ^ β * y ^ δ * ((1 + s) ^ β * (1 + t) ^ δ) := mul_mul_mul_comm _ _ _ _
        _ = x ^ β * y ^ δ * ((1 + t) ^ δ * (1 + s) ^ β) := by
          rw [mul_comm ((1 + s) ^ β) ((1 + t) ^ δ)]
        _ = (1 - y) ^ m * ((1 + t) ^ δ * (1 + s) ^ β) := by rw [E2]
    exact mul_left_cancel₀ (pow_ne_zero m h1y0) h
  -- the size of the deviations
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = max ‖s‖ ‖t‖ := ⟨_, rfl⟩
  have hsε : ‖s‖ ≤ ε := by
    rw [hεdef]
    exact le_max_left _ _
  have htε : ‖t‖ ≤ ε := by
    rw [hεdef]
    exact le_max_right _ _
  have hε1 : ε < 1 := by
    rw [hεdef]
    refine max_lt ?_ ?_
    · rw [ns]
      exact hxx
    · rw [nt]
      exact hyy
  have hε0 : 0 ≤ ε := (norm_nonneg s).trans hsε
  have l1 := lin_eq (m := m) nX.le hsε htε hε1 k1
  have l2 := lin_eq (m := m) nY.le htε hsε hε1 k2
  -- the determinant
  have hmX : ‖(m : C7) * X‖ ≤ 1 := le_of_eq (by rw [norm_mul, nm, nX, mul_one])
  have hmY : ‖(m : C7) * Y‖ ≤ 1 := le_of_eq (by rw [norm_mul, nm, nY, mul_one])
  have hA : ‖(α : C7) + m * X‖ ≤ 1 := nle_add (norm_int_le α) hmX
  have hDd : ‖(δ : C7) + m * Y‖ ≤ 1 := nle_add (norm_int_le δ) hmY
  have eΔ : ((α : C7) + m * X) * ((δ : C7) + m * Y) - (β : C7) ^ 2 =
      (m : C7) ^ 2 * hessDet a b d X Y := by
    rw [← ha, ← hb, ← hd, hessDet]
    ring
  have hΔ : ‖((α : C7) + m * X) * ((δ : C7) + m * Y) - (β : C7) ^ 2‖ = 1 := by
    rw [eΔ, norm_mul, norm_pow, nm, one_pow, one_mul]
    exact hD
  obtain ⟨cs, ct⟩ := cramer_small hA (norm_int_le β) hDd hΔ l1 l2
  have hεle : ε ≤ ε ^ 2 := by
    have h := max_le cs ct
    rwa [← hεdef] at h
  have hε00 : ε = 0 := by
    by_contra hne
    have hpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hne)
    have hlt : ε ^ 2 < ε := by
      calc ε ^ 2 = ε * ε := sq ε
        _ < ε * 1 := mul_lt_mul_of_pos_left hε1 hpos
        _ = ε := mul_one ε
    exact absurd hεle (not_le.mpr hlt)
  have hs0 : s = 0 := by
    have h := hsε
    rw [hε00] at h
    exact norm_le_zero_iff.mp h
  have ht0 : t = 0 := by
    have h := htε
    rw [hε00] at h
    exact norm_le_zero_iff.mp h
  refine ⟨?_, ?_⟩
  · rw [ex', hs0, add_zero, mul_one]
  · rw [ey', ht0, add_zero, mul_one]

/-! ## Over embeddings -/

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **At most one determinant-unit place when they all have the same residues**, for a matrix
that is integral at `7`. The residue hypothesis `hres` is what the residue census supplies. -/
theorem unit_embeddings_le_one {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (aq bq dq : ℚ)
    (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hres : ∀ σ σ' : K →ₐ[ℚ] PadicAlgCl 7,
      (‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
        ‖emb σ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1) →
      (‖emb σ' x‖ = 1 ∧ ‖emb σ' (1 - x)‖ = 1 ∧ ‖emb σ' y‖ = 1 ∧ ‖emb σ' (1 - y)‖ = 1 ∧
        ‖emb σ' (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1) →
      ‖emb σ (x / (1 - x)) - emb σ' (x / (1 - x))‖ < 1 ∧
        ‖emb σ (y / (1 - y)) - emb σ' (y / (1 - y))‖ < 1) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ = 1).card ≤
      1 := by
  classical
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have haC : (aq : C7) * m = α := by
    have h := congrArg (fun q : ℚ => (q : C7)) haq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbC : (bq : C7) * m = β := by
    have h := congrArg (fun q : ℚ => (q : C7)) hbq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdC : (dq : C7) * m = δ := by
    have h := congrArg (fun q : ℚ => (q : C7)) hdq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  -- the equations at an embedding
  have tr : ∀ ρ : K →ₐ[ℚ] PadicAlgCl 7,
      emb ρ (x / (1 - x)) * (1 - emb ρ x) = emb ρ x ∧
      emb ρ (y / (1 - y)) * (1 - emb ρ y) = emb ρ y ∧
      (1 - emb ρ x) ^ m = emb ρ x ^ α * emb ρ y ^ β ∧
      (1 - emb ρ y) ^ m = emb ρ x ^ β * emb ρ y ^ δ ∧
      emb ρ (1 - x) = 1 - emb ρ x ∧ emb ρ (1 - y) = 1 - emb ρ y ∧
      emb ρ (hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y))) =
        hessDet (aq : C7) (bq : C7) (dq : C7) (emb ρ (x / (1 - x)))
          (emb ρ (y / (1 - y))) := by
    intro ρ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have e := congrArg (emb ρ) hXx
      rwa [map_mul (emb ρ), map_sub (emb ρ), map_one (emb ρ)] at e
    · have e := congrArg (emb ρ) hYy
      rwa [map_mul (emb ρ), map_sub (emb ρ), map_one (emb ρ)] at e
    · have e := congrArg (emb ρ) E1
      simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
    · have e := congrArg (emb ρ) E2
      simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
    · rw [map_sub (emb ρ), map_one (emb ρ)]
    · rw [map_sub (emb ρ), map_one (emb ρ)]
    · rw [map_hessDet (emb ρ), map_ratCast (emb ρ), map_ratCast (emb ρ), map_ratCast (emb ρ)]
  rw [Finset.card_le_one]
  intro σ hσ σ' hσ'
  have hU := (Finset.mem_filter.mp hσ).2
  have hU' := (Finset.mem_filter.mp hσ').2
  obtain ⟨rX, rY⟩ := hres σ σ' hU hU'
  obtain ⟨a1, a2, a3, a4, a5⟩ := hU
  obtain ⟨b1, b2, b3, b4, b5⟩ := hU'
  obtain ⟨hX, hY, e1, e2, s1x, s1y, sD⟩ := tr σ
  obtain ⟨hX', hY', e1', e2', s1x', s1y', sD'⟩ := tr σ'
  rw [s1x] at a2
  rw [s1y] at a4
  rw [sD] at a5
  rw [s1x'] at b2
  rw [s1y'] at b4
  -- the residues of `x` and `y`
  have dx : emb σ' x - emb σ x =
      (emb σ' (x / (1 - x)) - emb σ (x / (1 - x))) * (1 - emb σ x) * (1 - emb σ' x) := by
    linear_combination (-(1 - emb σ x)) * hX' + (1 - emb σ' x) * hX
  have dy : emb σ' y - emb σ y =
      (emb σ' (y / (1 - y)) - emb σ (y / (1 - y))) * (1 - emb σ y) * (1 - emb σ' y) := by
    linear_combination (-(1 - emb σ y)) * hY' + (1 - emb σ' y) * hY
  have ndx : ‖emb σ' x - emb σ x‖ < 1 := by
    rw [dx, norm_mul, norm_mul, a2, b2, mul_one, mul_one, norm_sub_rev]
    exact rX
  have ndy : ‖emb σ' y - emb σ y‖ < 1 := by
    rw [dy, norm_mul, norm_mul, a4, b4, mul_one, mul_one, norm_sub_rev]
    exact rY
  obtain ⟨ex, ey⟩ := unit_unique hm haC hbC hdC a1 a2 a3 a4 hX hY e1 e2 e1' e2' a5 ndx ndy
  exact embedding_ext hgen ex.symm ey.symm

end NahmDR.Unit22
