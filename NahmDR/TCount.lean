import NahmDR.TPoint
import NahmDR.Ncap

/-!
# The integral determinant boundary has length at most two: the local count

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma
`canx:close:lem:det` (`v₇(h) > 0`, `τ ∈ ℤ₇`), second half: "the first Nahm equation has a unit
derivative in the regular coordinate; after its elimination the second has a nonzero quadratic
term proportional to `τ̄(τ̄ - 1)`; its local length is two."

**Statement (`tcore`).** Let `7 ∤ N d`, `7 ∣ M`, `‖τ‖ = ‖τ - 1‖ = 1`, `α = 2Nd`, `γ = 2Md` and
`e₁, e₂ ∈ ℕ` with `e₂ = e₁ + ατ`. Let `S ⊂ ℂ₇²` be a finite set of points `(X, y)` with
`X, 1 + X, y, 1 - y` units, all in the residue disc of one of them `(X₀, y₀)`, with
`‖y/(1 - y) + τ‖ < 1` and

  `X^{2N} = y^{2M}`,   `(1 - y)^α X^γ y^{e₁} = y^{e₂} (1 + X)^γ`

(the two signed Nahm equations, the second with `x = X/(1 + X)`). Then `|S| ≤ 2`.

**Proof.** Write `y/y₀ = (1 + u)^N` with `‖u‖ < 1` (the `N`-th root principal branch). The first
equation and uniqueness of `2N`-th roots of principal units give `X/X₀ = (1 + u)^M`. Then the
second equation divided by its value at `(X₀, y₀)` is `F(u) = 0`, where

  `F = (1 - Y₀((1 + u)^N - 1))^α (1 + u)^{Mγ + N e₁} - (1 + u)^{N e₂} (1 + Z₀((1 + u)^M - 1))^γ`

with `Y₀ = y₀/(1 - y₀)` and `Z₀ = X₀/(1 + X₀)`; `F` has coefficients in `𝒪`, `F(0) = 0`, and
with `ε = Y₀ + τ`

  `2 [u²] F = N² α τ (1 - τ) + ε Z + M W`     (`Z`, `W` integral, `coeff_two_Fser`)

so `‖[u²] F‖ = 1`. Strassmann on the disc of the largest `‖u‖` gives at most two values of `u`,
and `u` determines the point.
-/

set_option linter.unusedSectionVars false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Chart1 NahmDR.Excl7
  NahmDR.TPoint

namespace NahmDR.TCount

/-! ## Low coefficients -/

section Coeff

variable {R : Type*} [CommRing R]

theorem coeff_zero_mul' (f g : PowerSeries R) : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, map_mul]

theorem coeff_one_mul' (f g : PowerSeries R) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by exact rfl
  rw [coeff_mul, h1, Finset.sum_insert, Finset.sum_singleton]
  all_goals decide

theorem coeff_two_mul' (f g : PowerSeries R) :
    coeff 2 (f * g) = coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g := by
  have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by exact rfl
  rw [coeff_mul, h2, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  all_goals decide

/-- The low coefficients of a power of a series with constant term `1`. -/
theorem coeff_pow_of_one (u : PowerSeries R) (hu : coeff 0 u = 1) : ∀ n : ℕ,
    coeff 0 (u ^ n) = 1 ∧ coeff 1 (u ^ n) = n * coeff 1 u ∧
      coeff 2 (u ^ n) = n * coeff 2 u + (n.choose 2 : R) * coeff 1 u ^ 2
  | 0 => by simp [coeff_one]
  | n + 1 => by
    obtain ⟨h0, h1, h2⟩ := coeff_pow_of_one u hu n
    rw [pow_succ, coeff_zero_mul', coeff_one_mul', coeff_two_mul', h0, h1, h2, hu]
    refine ⟨by ring, by push_cast; ring, ?_⟩
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    ring

theorem coeff_one_add_X :
    coeff 0 (1 + X : PowerSeries R) = 1 ∧ coeff 1 (1 + X : PowerSeries R) = 1 ∧
      coeff 2 (1 + X : PowerSeries R) = 0 := by
  simp [coeff_one, coeff_X]

theorem coeff_one_add_X_pow (m : ℕ) :
    coeff 0 ((1 + X : PowerSeries R) ^ m) = 1 ∧ coeff 1 ((1 + X : PowerSeries R) ^ m) = m ∧
      coeff 2 ((1 + X : PowerSeries R) ^ m) = (m.choose 2 : R) := by
  obtain ⟨h0, h1, h2⟩ := coeff_one_add_X (R := R)
  obtain ⟨k0, k1, k2⟩ := coeff_pow_of_one (1 + X) h0 m
  rw [h1] at k1 k2
  rw [h2] at k2
  refine ⟨k0, by rw [k1, mul_one], by rw [k2, mul_zero, zero_add, one_pow, mul_one]⟩

theorem coeff_shift (f : PowerSeries R) (a : R) (hf : coeff 0 f = 1) :
    coeff 0 (1 + C a * (f - 1)) = 1 ∧ coeff 1 (1 + C a * (f - 1)) = a * coeff 1 f ∧
      coeff 2 (1 + C a * (f - 1)) = a * coeff 2 f := by
  have hf' : constantCoeff f = 1 := by rwa [← coeff_zero_eq_constantCoeff_apply]
  simp [coeff_C_mul, coeff_one, hf']

/-- The series `F` of the module docstring. -/
noncomputable def Fser (a z : R) (N M α γ e1 e2 : ℕ) : PowerSeries R :=
  (1 + C a * ((1 + X) ^ N - 1)) ^ α * (1 + X) ^ (M * γ) * (1 + X) ^ (N * e1) -
    (1 + X) ^ (N * e2) * (1 + C z * ((1 + X) ^ M - 1)) ^ γ

theorem map_Fser {S : Type*} [CommRing S] (φ : R →+* S) (a z : R) (N M α γ e1 e2 : ℕ) :
    PowerSeries.map φ (Fser a z N M α γ e1 e2) = Fser (φ a) (φ z) N M α γ e1 e2 := by
  simp [Fser, map_sub, map_mul, map_pow, map_add, map_one, map_C, map_X]

/-- The constant and quadratic coefficients of `F`. -/
theorem coeff_Fser (a z : R) (N M α γ e1 e2 : ℕ) :
    coeff 0 (Fser a z N M α γ e1 e2) = 0 ∧
    coeff 2 (Fser a z N M α γ e1 e2) =
      (((N * e1).choose 2 : R) + ((M * γ : ℕ) + α * (a * N)) * ((N * e1 : ℕ) : R) +
        (((M * γ).choose 2 : R) + α * (a * N) * ((M * γ : ℕ) : R) +
          (α * (a * (N.choose 2 : R)) + (α.choose 2 : R) * (a * N) ^ 2))) -
      ((γ * (z * (M.choose 2 : R)) + (γ.choose 2 : R) * (z * M) ^ 2) +
        ((N * e2 : ℕ) : R) * (γ * (z * M)) + ((N * e2).choose 2 : R)) := by
  obtain ⟨n0, n1, n2⟩ := coeff_one_add_X_pow (R := R) N
  obtain ⟨m0, m1, m2⟩ := coeff_one_add_X_pow (R := R) M
  obtain ⟨g0, g1, g2⟩ := coeff_one_add_X_pow (R := R) (M * γ)
  obtain ⟨f0, f1, f2⟩ := coeff_one_add_X_pow (R := R) (N * e1)
  obtain ⟨k0, k1, k2⟩ := coeff_one_add_X_pow (R := R) (N * e2)
  obtain ⟨s0, s1, s2⟩ := coeff_shift ((1 + X) ^ N) a n0
  obtain ⟨t0, t1, t2⟩ := coeff_shift ((1 + X) ^ M) z m0
  rw [n1] at s1
  rw [n2] at s2
  rw [m1] at t1
  rw [m2] at t2
  obtain ⟨p0, p1, p2⟩ := coeff_pow_of_one _ s0 α
  obtain ⟨v0, v1, v2⟩ := coeff_pow_of_one _ t0 γ
  rw [s1] at p1 p2
  rw [s2] at p2
  rw [t1] at v1 v2
  rw [t2] at v2
  refine ⟨?_, ?_⟩
  · rw [Fser, map_sub, coeff_zero_mul', coeff_zero_mul', coeff_zero_mul', p0, g0, f0, k0, v0]
    ring
  · rw [Fser, map_sub, coeff_two_mul', coeff_two_mul', coeff_two_mul', coeff_one_mul',
      coeff_zero_mul', p0, p1, p2, g0, g1, g2, f0, f1, f2, k0, k1, k2, v0, v1, v2]
    ring

end Coeff

/-! ## Evaluation on the open unit disc -/

theorem evO_C (t : O7) (ht : ‖(t : C7)‖ < 1) (a : O7) : evO t ht (C a) = a := by
  rw [evO, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C, RingHom.id_apply]

theorem evO_X (t : O7) (ht : ‖(t : C7)‖ < 1) : evO t ht X = t := by
  rw [evO, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

theorem coe_evO_Fser (a z : O7) (N M α γ e1 e2 : ℕ) (t : O7) (ht : ‖(t : C7)‖ < 1) :
    ((evO t ht (Fser a z N M α γ e1 e2) : O7) : C7) =
      (1 + (a : C7) * ((1 + (t : C7)) ^ N - 1)) ^ α * (1 + (t : C7)) ^ (M * γ) *
          (1 + (t : C7)) ^ (N * e1) -
        (1 + (t : C7)) ^ (N * e2) * (1 + (z : C7) * ((1 + (t : C7)) ^ M - 1)) ^ γ := by
  rw [Fser]
  simp only [map_sub, map_mul, map_pow, map_add, map_one, evO_C, evO_X]
  push_cast
  try ring

/-! ## Strassmann with a unit quadratic coefficient -/

theorem card_le_two (a : ℕ → C7) (ha1 : ∀ n, ‖a n‖ ≤ 1) (ha0 : a 0 = 0) (ha2 : ‖a 2‖ = 1)
    (T : Finset C7) (hT : ∀ t ∈ T, ‖t‖ < 1 ∧ StrassmannC.ev a t = 0) : T.card ≤ 2 := by
  classical
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · rw [hTe, Finset.card_empty]
    norm_num
  obtain ⟨c, hcT, hcmax⟩ := Finset.exists_max_image T (fun t => ‖t‖) hTne
  by_cases hc0 : c = 0
  · have hsub : ∀ t ∈ T, t = 0 := fun t ht => by
      have := hcmax t ht
      rw [hc0, norm_zero] at this
      exact norm_le_zero_iff.mp this
    have : T.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht => by rw [hsub s hs, hsub t ht]
    omega
  have hc1 : ‖c‖ < 1 := (hT c hcT).1
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hnull : StrassmannC.Null fun n => a n * c ^ n := by
    refine StrassmannC.Null.of_le (c := fun n => c ^ n) ?_ fun n => ?_
    · show Filter.Tendsto (fun n => ‖c ^ n‖) Filter.atTop (nhds 0)
      simp only [norm_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hc1
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha1 n)
  have hS : ∀ x ∈ T, ‖x‖ ≤ ‖c‖ ∧ StrassmannC.ev a x = 0 := fun x hx => ⟨hcmax x hx, (hT x hx).2⟩
  have hbig : ∀ n, 3 ≤ n → ‖a n‖ * ‖c‖ ^ n < ‖c‖ ^ 2 := fun n hn =>
    (mul_le_of_le_one_left (by positivity) (ha1 n)).trans_lt
      (pow_lt_pow_right_of_lt_one₀ hcpos hc1 (by omega))
  by_cases h1 : ‖a 1‖ * ‖c‖ ≤ ‖c‖ ^ 2
  · refine card_zeros_C7_le a hc0 hnull 2 (fun n => ?_) (fun n hn => ?_) T hS
    · rw [ha2, one_mul]
      match n with
      | 0 => rw [ha0, norm_zero, zero_mul]; positivity
      | 1 => rw [pow_one]; exact h1
      | 2 => rw [ha2, one_mul]
      | n + 3 => exact (hbig (n + 3) (by omega)).le
    · rw [ha2, one_mul]
      exact hbig n (by omega)
  · push_neg at h1
    have hc1' : ‖a 1‖ * ‖c‖ ^ 1 = ‖a 1‖ * ‖c‖ := by rw [pow_one]
    refine (card_zeros_C7_le a hc0 hnull 1 (fun n => ?_) (fun n hn => ?_) T hS).trans
      (by norm_num)
    · rw [hc1']
      match n with
      | 0 => rw [ha0, norm_zero, zero_mul]; positivity
      | 1 => rw [pow_one]
      | 2 => rw [ha2, one_mul]; exact h1.le
      | n + 3 => exact (hbig (n + 3) (by omega)).le.trans h1.le
    · rw [hc1']
      match n, hn with
      | 0, h => exact absurd h (by norm_num)
      | 1, h => exact absurd h (by norm_num)
      | 2, _ => rw [ha2, one_mul]; exact h1
      | n + 3, _ => exact (hbig (n + 3) (by omega)).trans h1

/-! ## The local count -/

theorem norm_unit {u : C7} (hu : ‖u‖ = 1) : u ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at hu
  exact zero_ne_one hu

/-- `‖[u²] F‖ = 1` from the identity `2 [u²] F = N²ατ(1 - τ) + εZ + MW`. -/
theorem norm_two_coeff {a2 Nc αc γc E1c Mc zc τ ε : C7} (nN : ‖Nc‖ = 1) (nα : ‖αc‖ = 1)
    (nγ : ‖γc‖ ≤ 1) (nE : ‖E1c‖ ≤ 1) (nM : ‖Mc‖ < 1) (nz : ‖zc‖ ≤ 1) (hτ : ‖τ‖ = 1)
    (hτ1 : ‖τ - 1‖ = 1) (hε : ‖ε‖ < 1)
    (key : 2 * a2 = Nc ^ 2 * αc * τ * (1 - τ) +
      ε * (-2 * E1c * Nc ^ 2 * αc + Nc ^ 2 * αc ^ 2 * ε - 2 * Nc ^ 2 * αc ^ 2 * τ -
        Nc ^ 2 * αc * ε + 2 * Nc ^ 2 * αc * τ - Nc ^ 2 * αc + Nc * αc) +
      Mc * (-2 * E1c * Nc * γc * zc + 2 * E1c * Nc * γc - Mc * γc ^ 2 * zc ^ 2 + Mc * γc ^ 2 +
        Mc * γc * zc ^ 2 - Mc * γc * zc - 2 * Nc * αc * ε * γc - 2 * Nc * αc * γc * τ * zc +
        2 * Nc * αc * γc * τ + γc * zc - γc)) : ‖a2‖ = 1 := by
  have hint : ∀ {x : C7}, ‖x‖ ≤ 1 → ∀ {y : C7}, ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun hx _ hy => by
    rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  have hadd : ∀ {x : C7}, ‖x‖ ≤ 1 → ∀ {y : C7}, ‖y‖ ≤ 1 → ‖x + y‖ ≤ 1 := fun hx _ hy =>
    ultra_add_le hx hy
  have hsub : ∀ {x : C7}, ‖x‖ ≤ 1 → ∀ {y : C7}, ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun hx _ hy => by
    rw [sub_eq_add_neg]; exact ultra_add_le hx (by rw [norm_neg]; exact hy)
  have h2c : ‖(2 : C7)‖ ≤ 1 := by rw [C7.norm_two]
  have hm2 : ‖(-2 : C7)‖ ≤ 1 := by rw [norm_neg, C7.norm_two]
  have hτc : ‖τ‖ ≤ 1 := hτ.le
  have hε1 : ‖ε‖ ≤ 1 := hε.le
  have hN1 : ‖Nc‖ ≤ 1 := nN.le
  have hα1 : ‖αc‖ ≤ 1 := nα.le
  have hM1 : ‖Mc‖ ≤ 1 := nM.le
  have hN2 : ‖Nc ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hN1
  have hα2 : ‖αc ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hα1
  have hγ2 : ‖γc ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) nγ
  have hz2 : ‖zc ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) nz
  have hZ : ‖-2 * E1c * Nc ^ 2 * αc + Nc ^ 2 * αc ^ 2 * ε - 2 * Nc ^ 2 * αc ^ 2 * τ -
      Nc ^ 2 * αc * ε + 2 * Nc ^ 2 * αc * τ - Nc ^ 2 * αc + Nc * αc‖ ≤ 1 := by
    refine hadd (hsub (hadd (hsub (hsub (hadd ?_ ?_) ?_) ?_) ?_) ?_) (hint hN1 hα1)
    · exact hint (hint (hint hm2 nE) hN2) hα1
    · exact hint (hint hN2 hα2) hε1
    · exact hint (hint (hint h2c hN2) hα2) hτc
    · exact hint (hint hN2 hα1) hε1
    · exact hint (hint (hint h2c hN2) hα1) hτc
    · exact hint hN2 hα1
  have hW : ‖-2 * E1c * Nc * γc * zc + 2 * E1c * Nc * γc - Mc * γc ^ 2 * zc ^ 2 + Mc * γc ^ 2 +
      Mc * γc * zc ^ 2 - Mc * γc * zc - 2 * Nc * αc * ε * γc - 2 * Nc * αc * γc * τ * zc +
      2 * Nc * αc * γc * τ + γc * zc - γc‖ ≤ 1 := by
    refine hsub (hadd (hadd (hsub (hsub (hsub (hadd (hadd (hsub (hadd ?_ ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) nγ
    · exact hint (hint (hint (hint hm2 nE) hN1) nγ) nz
    · exact hint (hint (hint h2c nE) hN1) nγ
    · exact hint (hint hM1 hγ2) hz2
    · exact hint hM1 hγ2
    · exact hint (hint hM1 nγ) hz2
    · exact hint (hint hM1 nγ) nz
    · exact hint (hint (hint (hint h2c hN1) hα1) hε1) nγ
    · exact hint (hint (hint (hint (hint h2c hN1) hα1) nγ) hτc) nz
    · exact hint (hint (hint (hint h2c hN1) hα1) nγ) hτc
    · exact hint nγ nz
  have h1τ : ‖1 - τ‖ = 1 := by rw [← norm_neg, neg_sub]; exact hτ1
  have hlead : ‖Nc ^ 2 * αc * τ * (1 - τ)‖ = 1 := by
    simp only [norm_mul, norm_pow, nN, nα, hτ, h1τ]
    norm_num
  have hrest : ‖ε * (-2 * E1c * Nc ^ 2 * αc + Nc ^ 2 * αc ^ 2 * ε - 2 * Nc ^ 2 * αc ^ 2 * τ -
        Nc ^ 2 * αc * ε + 2 * Nc ^ 2 * αc * τ - Nc ^ 2 * αc + Nc * αc) +
      Mc * (-2 * E1c * Nc * γc * zc + 2 * E1c * Nc * γc - Mc * γc ^ 2 * zc ^ 2 + Mc * γc ^ 2 +
        Mc * γc * zc ^ 2 - Mc * γc * zc - 2 * Nc * αc * ε * γc - 2 * Nc * αc * γc * τ * zc +
        2 * Nc * αc * γc * τ + γc * zc - γc)‖ < ‖Nc ^ 2 * αc * τ * (1 - τ)‖ := by
    rw [hlead]
    refine (C7.isNonarchimedean _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hZ).trans_lt hε
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hW).trans_lt nM
  have h2a : ‖2 * a2‖ = 1 := by
    rw [key, add_assoc, ultra_norm_add_of_lt hrest, hlead]
  rwa [norm_mul, C7.norm_two, one_mul] at h2a

/-- **At most two boundary points over one residue point.** -/
theorem tcore {N M d e1 e2 : ℕ} (hN : Nat.Coprime 7 N) (hd : Nat.Coprime 7 d) (hM : 7 ∣ M)
    {τ : C7} (hτ : ‖τ‖ = 1) (hτ1 : ‖τ - 1‖ = 1)
    (he : (e2 : C7) = e1 + ((2 * N * d : ℕ) : C7) * τ)
    (S : Finset (C7 × C7)) (X0 y0 : C7) (hp0 : (X0, y0) ∈ S)
    (hS : ∀ p ∈ S, ‖p.1‖ = 1 ∧ ‖1 + p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
      p.1 ^ (2 * N) = p.2 ^ (2 * M) ∧
      (1 - p.2) ^ (2 * N * d) * p.1 ^ (2 * M * d) * p.2 ^ e1 =
        p.2 ^ e2 * (1 + p.1) ^ (2 * M * d) ∧
      ‖p.2 / (1 - p.2) + τ‖ < 1 ∧ ‖p.1 - X0‖ < 1 ∧ ‖p.2 - y0‖ < 1) :
    S.card ≤ 2 := by
  classical
  obtain ⟨nX0, n1X0, ny0, n1y0, E10, E20, hε, -, -⟩ := hS (X0, y0) hp0
  simp only at nX0 n1X0 ny0 n1y0 E10 E20 hε
  have hX00 := norm_unit nX0
  have h1X00 := norm_unit n1X0
  have hy00 := norm_unit ny0
  have h1y00 := norm_unit n1y0
  -- `1/N` in `ℤ₇`
  have hNn : ‖(N : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_natCast]
    exact C7.norm_natCast_eq_one hN
  obtain ⟨uN, huN⟩ : IsUnit (N : ℤ_[7]) := PadicInt.isUnit_iff.mpr hNn
  obtain ⟨hinv, hNinv⟩ : ∃ hinv : ℤ_[7], (N : ℤ_[7]) * hinv = ((1 : ℕ) : ℤ_[7]) :=
    ⟨↑uN⁻¹, by rw [← huN, Units.mul_inv, Nat.cast_one]⟩
  have h2N : ‖((2 * N : ℕ) : C7)‖ = 1 :=
    C7.norm_natCast_eq_one (Nat.Coprime.mul_right (by decide) hN)
  -- the coordinate `u` of a point: `y/y₀ = (1 + u)^N`
  let uval : C7 → C7 := fun y =>
    if h : ‖y / y0 - 1‖ < 1 then
      ((br hinv (ξ := ⟨y / y0 - 1, mem_O7.mpr h.le⟩) h : O7) : C7) - 1
    else 0
  have hu : ∀ p ∈ S, ‖uval p.2‖ < 1 ∧ (1 + uval p.2) ^ N = p.2 / y0 ∧
      (1 + uval p.2) ^ M = p.1 / X0 := by
    intro p hp
    obtain ⟨-, -, -, -, E1, -, -, hXc, hyc⟩ := hS p hp
    have hξ : ‖p.2 / y0 - 1‖ < 1 := by
      rw [show p.2 / y0 - 1 = (p.2 - y0) / y0 by field_simp, norm_div, ny0, div_one]
      exact hyc
    have hval : uval p.2 =
        ((br hinv (ξ := ⟨p.2 / y0 - 1, mem_O7.mpr hξ.le⟩) hξ : O7) : C7) - 1 := dif_pos hξ
    have hb1 := norm_br_sub_one_lt hinv (ξ := ⟨p.2 / y0 - 1, mem_O7.mpr hξ.le⟩) hξ
    have hbN := br_pow hinv (ξ := ⟨p.2 / y0 - 1, mem_O7.mpr hξ.le⟩) hξ hNinv
    have hbN' : ((br hinv (ξ := ⟨p.2 / y0 - 1, mem_O7.mpr hξ.le⟩) hξ : O7) : C7) ^ N =
        p.2 / y0 := by
      have e := congrArg (fun w : O7 => (w : C7)) hbN
      simp only [SubmonoidClass.coe_pow, pow_one, AddMemClass.coe_add, OneMemClass.coe_one] at e
      rw [e]
      ring
    have h1u : 1 + uval p.2 = ((br hinv (ξ := ⟨p.2 / y0 - 1, mem_O7.mpr hξ.le⟩) hξ : O7) : C7) := by
      rw [hval]
      ring
    have hu1 : ‖uval p.2‖ < 1 := by rw [hval]; exact hb1
    have huN : (1 + uval p.2) ^ N = p.2 / y0 := by rw [h1u]; exact hbN'
    refine ⟨hu1, huN, ?_⟩
    -- `X/X₀ = (1 + u)^M`, by uniqueness of `2N`-th roots of principal units
    have hq1 : ‖p.1 / X0 - 1‖ < 1 := by
      rw [show p.1 / X0 - 1 = (p.1 - X0) / X0 by field_simp, norm_div, nX0, div_one]
      exact hXc
    have hw1 : ‖(1 + uval p.2) - 1‖ < 1 := by simpa using hu1
    have hwM : ‖(1 + uval p.2) ^ M - 1‖ < 1 := (norm_pow_sub_one_le hw1 M).trans_lt hw1
    have hpow : (p.1 / X0) ^ (2 * N) = ((1 + uval p.2) ^ M) ^ (2 * N) := by
      calc (p.1 / X0) ^ (2 * N) = p.1 ^ (2 * N) / X0 ^ (2 * N) := div_pow _ _ _
        _ = p.2 ^ (2 * M) / y0 ^ (2 * M) := by rw [E1, E10]
        _ = (p.2 / y0) ^ (2 * M) := (div_pow _ _ _).symm
        _ = ((1 + uval p.2) ^ N) ^ (2 * M) := by rw [huN]
        _ = ((1 + uval p.2) ^ M) ^ (2 * N) := by ring
    exact (eq_of_pow_eq_pow h2N hq1 hwM hpow).symm
  -- `u` determines the point
  have hinj : Set.InjOn (fun p : C7 × C7 => uval p.2) S := by
    intro p hp q hq hpq
    obtain ⟨-, hpN, hpM⟩ := hu p hp
    obtain ⟨-, hqN, hqM⟩ := hu q hq
    simp only at hpq
    have e2 : p.2 / y0 = q.2 / y0 := by rw [← hpN, ← hqN, hpq]
    have e1 : p.1 / X0 = q.1 / X0 := by rw [← hpM, ← hqM, hpq]
    exact Prod.ext ((div_left_inj' hX00).mp e1) ((div_left_inj' hy00).mp e2)
  -- the series and its coefficients
  obtain ⟨Ao, hAo⟩ : ∃ Ao : O7, (Ao : C7) = -(y0 / (1 - y0)) :=
    ⟨⟨-(y0 / (1 - y0)), mem_O7.mpr (by rw [norm_neg, norm_div, ny0, n1y0, div_one])⟩, rfl⟩
  obtain ⟨Zo, hZo⟩ : ∃ Zo : O7, (Zo : C7) = X0 / (1 + X0) :=
    ⟨⟨X0 / (1 + X0), mem_O7.mpr (by rw [norm_div, nX0, n1X0, div_one])⟩, rfl⟩
  set F := Fser Ao Zo N M (2 * N * d) (2 * M * d) e1 e2 with hF
  let a : ℕ → C7 := fun n => ((coeff n F : O7) : C7)
  have hamap : ∀ n, a n =
      coeff n (Fser (Ao : C7) (Zo : C7) N M (2 * N * d) (2 * M * d) e1 e2) := by
    intro n
    show O7.subtype (coeff n F) = _
    rw [← coeff_map, hF, map_Fser]
    rfl
  obtain ⟨c0, c2⟩ := coeff_Fser (Ao : C7) (Zo : C7) N M (2 * N * d) (2 * M * d) e1 e2
  have ha0 : a 0 = 0 := by rw [hamap, c0]
  have ha1 : ∀ n, ‖a n‖ ≤ 1 := fun n => mem_O7.mp (coeff n F).2
  -- `‖[u²] F‖ = 1`
  have ha2 : ‖a 2‖ = 1 := by
    obtain ⟨ε, hεd⟩ : ∃ ε, y0 / (1 - y0) + τ = ε := ⟨_, rfl⟩
    rw [hεd] at hε
    have hA : (Ao : C7) = τ - ε := by rw [hAo, ← hεd]; ring
    have key : 2 * a 2 = (N : C7) ^ 2 * ((2 * N * d : ℕ) : C7) * τ * (1 - τ) +
        ε * (-2 * (e1 : C7) * (N : C7) ^ 2 * ((2 * N * d : ℕ) : C7) +
          (N : C7) ^ 2 * ((2 * N * d : ℕ) : C7) ^ 2 * ε -
          2 * (N : C7) ^ 2 * ((2 * N * d : ℕ) : C7) ^ 2 * τ -
          (N : C7) ^ 2 * ((2 * N * d : ℕ) : C7) * ε + 2 * (N : C7) ^ 2 * ((2 * N * d : ℕ) : C7) * τ -
          (N : C7) ^ 2 * ((2 * N * d : ℕ) : C7) + (N : C7) * ((2 * N * d : ℕ) : C7)) +
        (M : C7) * (-2 * (e1 : C7) * (N : C7) * ((2 * M * d : ℕ) : C7) * (Zo : C7) +
          2 * (e1 : C7) * (N : C7) * ((2 * M * d : ℕ) : C7) -
          (M : C7) * ((2 * M * d : ℕ) : C7) ^ 2 * (Zo : C7) ^ 2 +
          (M : C7) * ((2 * M * d : ℕ) : C7) ^ 2 +
          (M : C7) * ((2 * M * d : ℕ) : C7) * (Zo : C7) ^ 2 -
          (M : C7) * ((2 * M * d : ℕ) : C7) * (Zo : C7) -
          2 * (N : C7) * ((2 * N * d : ℕ) : C7) * ε * ((2 * M * d : ℕ) : C7) -
          2 * (N : C7) * ((2 * N * d : ℕ) : C7) * ((2 * M * d : ℕ) : C7) * τ * (Zo : C7) +
          2 * (N : C7) * ((2 * N * d : ℕ) : C7) * ((2 * M * d : ℕ) : C7) * τ +
          ((2 * M * d : ℕ) : C7) * (Zo : C7) - ((2 * M * d : ℕ) : C7)) := by
      rw [hamap, c2, hA]
      simp only [Nat.cast_choose_two, Nat.cast_mul]
      rw [he]
      push_cast
      ring
    have hM7 : ‖(M : C7)‖ < 1 := by
      obtain ⟨k, hk⟩ := hM
      rw [hk, Nat.cast_mul, norm_mul, Nat.cast_ofNat, C7.norm_seven]
      calc (7 : ℝ)⁻¹ * ‖(k : C7)‖ ≤ 7⁻¹ * 1 := by gcongr; exact norm_nat_le_one k
        _ < 1 := by norm_num
    exact norm_two_coeff (C7.norm_natCast_eq_one hN)
      (C7.norm_natCast_eq_one (Nat.Coprime.mul_right (Nat.Coprime.mul_right (by decide) hN) hd))
      (norm_nat_le_one _) (norm_nat_le_one _) hM7 (mem_O7.mp Zo.2) hτ hτ1 hε key
  -- every point gives a zero of `F`
  have hzero : ∀ p ∈ S, StrassmannC.ev a (uval p.2) = 0 := by
    intro p hp
    obtain ⟨hu1, huN, huM⟩ := hu p hp
    obtain ⟨-, -, -, -, -, E2, -, -, -⟩ := hS p hp
    have ht : ‖((⟨uval p.2, mem_O7.mpr hu1.le⟩ : O7) : C7)‖ < 1 := hu1
    have hev' : StrassmannC.ev a (uval p.2) =
        ((evO ⟨uval p.2, mem_O7.mpr hu1.le⟩ ht F : O7) : C7) := (coe_evO_eq_ev F ht).symm
    have e0 : ((⟨uval p.2, mem_O7.mpr hu1.le⟩ : O7) : C7) = uval p.2 := rfl
    rw [hev', hF, coe_evO_Fser, e0, pow_mul (1 + uval p.2) M, pow_mul (1 + uval p.2) N,
      pow_mul (1 + uval p.2) N, huN, huM, hAo, hZo]
    have e1' : 1 + -(y0 / (1 - y0)) * (p.2 / y0 - 1) = (1 - p.2) / (1 - y0) := by
      field_simp
      ring
    have e2' : 1 + X0 / (1 + X0) * (p.1 / X0 - 1) = (1 + p.1) / (1 + X0) := by
      field_simp
      ring
    rw [e1', e2', div_pow, div_pow, div_pow, div_pow, div_pow, div_mul_div_comm,
      div_mul_div_comm, div_mul_div_comm, E2, E20, sub_self]
  -- the count
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_two a ha1 ha0 ha2 _ fun t ht => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨(hu p hp).1, hzero p hp⟩

end NahmDR.TCount
