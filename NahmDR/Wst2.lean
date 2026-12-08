import NahmDR.PSAdic
import NahmDR.TCount

/-!
# Local counts in two variables, by Weierstrass preparation and division

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.9:

> When `b = 0` in the residue field and `h` is a unit, `Y = -d` on `D = 0` and
> `V(D) = hY(1 + Y) ≠ 0`, giving length two. … At a rank-zero point `b = h = d + Y = 0`, the two
> equations have independent nonzero quadratic initial forms in the two coordinates. The initial
> ideal contains `(u², v²)`, so the length is at most four.

Let `A = ℤ₇⟦T⟧`, a complete local ring (`PSAdic`), and let `F₁, F₂ ∈ A⟦S⟧` be the two Nahm
equations at an integral base point, as power series in the deviations `s, t`. A solution in the
open unit bidisc of `ℂ₇` is a point `(s, t)` at which the evaluation `ev2 s t : A⟦S⟧ → O₇` kills
`F₁` and `F₂`. Write `g = F₂(0, T) ∈ A` and suppose that `g ≡ c T² + …` modulo `7` with `c` a unit
(`g₀, g₁ ∈ 𝔪`, `g₂ ∉ 𝔪`).

* `count_one`: if `F₁` has `S`-order one modulo the maximal ideal of `A` and `F₁(0, T)` vanishes
  modulo `(7, T³)`, there are at most two solutions.
* `count_two`: if `F₁` has `S`-order two modulo the maximal ideal and `F₁(0, T)`, `∂_S F₁(0, T)`
  vanish modulo `(7, T⁵)`, there are at most four solutions.

**Proof of `count_two`.** Weierstrass preparation gives `F₁ = W₁ U₁` with
`W₁ = S² + p₁ S + p₀` and `U₁` a unit; Weierstrass division gives `F₂ = F₁ q + r₀ + r₁ S`.
Comparing the coefficients of `S⁰` and `S¹`, `p₀, p₁` vanish modulo `(7, T⁵)` and `r₀ ≡ g`.
A solution has `s² + p₁(t) s + p₀(t) = 0` and `r₀(t) + r₁(t) s = 0`, so `t` is a zero of
`N = r₀² - p₁ r₀ r₁ + p₀ r₁² ≡ g²`, which has order four modulo `7` (`order_four`):
`N = W_N U_N` with `W_N` monic of degree four. Over a given `t` there is one `s` if
`r₁(t) ≠ 0`. Otherwise `r₀(t) = r₁(t) = 0`, there are at most two values of `s` (the roots of
`W₁(·, t)`), and `N'(t) = 0` because `N` is a quadratic form in `r₀, r₁`; so `t` is a multiple
root of `W_N`. Summing over `t`, there are at most `deg W_N = 4` solutions.

**Proof of `count_one`.** Now `W₁ = S + p₀` and `F₂ = F₁ q + r₀`: the solutions are determined by
`t`, which is a zero of `r₀ ≡ g`; so there are at most two (`Strassmann.card_roots_O7_le`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open PowerSeries IsLocalRing NahmDR.Strassmann NahmDR.Gauss7

namespace NahmDR.Wst2

/-- Power series in one variable over `ℤ₇`. -/
abbrev A7 : Type := PowerSeries ℤ_[7]

/-! ## Evaluation -/

/-- Evaluation of a series over `ℤ₇` at a point of the open unit disc of `ℂ₇`. -/
def evZ (t : O7) (ht : ‖(t : C7)‖ < 1) : A7 →+* O7 :=
  PowerSeries.eval₂Hom continuous_ιZ (hasEval_O7 ht)

/-- The value does not depend on the proof that the point is in the disc. -/
theorem evZ_apply (t : O7) (ht : ‖(t : C7)‖ < 1) (f : A7) :
    evZ t ht f = PowerSeries.eval₂ ιZ t f := by
  rw [evZ, PowerSeries.coe_eval₂Hom]

theorem evZ_congr {t t' : O7} (ht : ‖(t : C7)‖ < 1) (ht' : ‖(t' : C7)‖ < 1) (e : t = t')
    (f : A7) : evZ t ht f = evZ t' ht' f := by
  rw [evZ_apply, evZ_apply, e]

theorem evZ_C (t : O7) (ht : ‖(t : C7)‖ < 1) (c : ℤ_[7]) : evZ t ht (C c) = ιZ c := by
  rw [evZ, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]

theorem evZ_X (t : O7) (ht : ‖(t : C7)‖ < 1) : evZ t ht X = t := by
  rw [evZ, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

theorem evZ_algebraMap (t : O7) (ht : ‖(t : C7)‖ < 1) (c : ℤ_[7]) :
    evZ t ht (C c) = algebraMap ℤ_[7] O7 c :=
  evZ_C t ht c

/-- The value of a polynomial over `ℤ₇`. -/
theorem evZ_coe (t : O7) (ht : ‖(t : C7)‖ < 1) (P : Polynomial ℤ_[7]) :
    evZ t ht (P : A7) = Polynomial.aeval t P := by
  have h := ringHom_coe (evZ t ht) (evZ_algebraMap t ht) P
  rwa [evZ_X] at h

/-- Evaluation in two variables, `S ↦ s`, `T ↦ t`. -/
def ev2 (s t : O7) (hs : ‖(s : C7)‖ < 1) (ht : ‖(t : C7)‖ < 1) : PowerSeries A7 →+* O7 :=
  (evO s hs).comp (PowerSeries.map (evZ t ht))

theorem ev2_C (s t : O7) (hs : ‖(s : C7)‖ < 1) (ht : ‖(t : C7)‖ < 1) (a : A7) :
    ev2 s t hs ht (C a) = evZ t ht a := by
  rw [ev2, RingHom.comp_apply, PowerSeries.map_C, NahmDR.TCount.evO_C]

theorem ev2_X (s t : O7) (hs : ‖(s : C7)‖ < 1) (ht : ‖(t : C7)‖ < 1) :
    ev2 s t hs ht X = s := by
  rw [ev2, RingHom.comp_apply, PowerSeries.map_X, NahmDR.TCount.evO_X]

/-- The value of a polynomial in `S` over `A`. -/
theorem ev2_coe (s t : O7) (hs : ‖(s : C7)‖ < 1) (ht : ‖(t : C7)‖ < 1) (P : Polynomial A7) :
    ev2 s t hs ht (P : PowerSeries A7) = P.eval₂ (evZ t ht) s := by
  induction P using Polynomial.induction_on with
  | C a => rw [Polynomial.coe_C, ev2_C, Polynomial.eval₂_C]
  | add p q hp hq => rw [Polynomial.coe_add, map_add, hp, hq, Polynomial.eval₂_add]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, Polynomial.coe_mul, map_mul, h, Polynomial.coe_X, ev2_X,
      Polynomial.eval₂_mul_X]

/-! ## Series vanishing modulo `(7, Tⁿ)` -/

/-- The series over `ℤ₇` whose coefficients below `n` are divisible by `7`. -/
def J (n : ℕ) : Ideal A7 where
  carrier := {f | ∀ k < n, coeff k f ∈ maximalIdeal ℤ_[7]}
  add_mem' {f g} hf hg k hk := by
    have h1 : coeff k f ∈ maximalIdeal ℤ_[7] := hf k hk
    have h2 : coeff k g ∈ maximalIdeal ℤ_[7] := hg k hk
    show coeff k (f + g) ∈ maximalIdeal ℤ_[7]
    rw [map_add]
    exact Ideal.add_mem _ h1 h2
  zero_mem' k hk := by
    show coeff k (0 : A7) ∈ maximalIdeal ℤ_[7]
    rw [map_zero]
    exact Ideal.zero_mem _
  smul_mem' c {f} hf k hk := by
    show coeff k (c * f) ∈ maximalIdeal ℤ_[7]
    rw [coeff_mul]
    refine Ideal.sum_mem _ fun p hp => ?_
    have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    have h : coeff p.2 f ∈ maximalIdeal ℤ_[7] := hf p.2 (by omega)
    exact Ideal.mul_mem_left _ _ h

theorem mem_J {n : ℕ} {f : A7} : f ∈ J n ↔ ∀ k < n, coeff k f ∈ maximalIdeal ℤ_[7] := Iff.rfl

theorem mem_max_of_J {n : ℕ} (hn : 0 < n) {f : A7} (hf : f ∈ J n) : f ∈ maximalIdeal A7 := by
  refine PSAdic.mem_maximalIdeal_iff.mpr ?_
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact mem_J.mp hf 0 hn

/-! ## Orders modulo the maximal ideal -/

theorem order_map_eq {R : Type*} [CommRing R] [IsLocalRing R] {F : PowerSeries R} {n : ℕ}
    (hlow : ∀ i < n, coeff i F ∈ maximalIdeal R) (hn : coeff n F ∉ maximalIdeal R) :
    (F.map (residue R)).order = (n : ℕ∞) := by
  rw [order_eq_nat]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [coeff_map, Ne, residue_eq_zero_iff]
    exact hn
  · rw [coeff_map, residue_eq_zero_iff]
    exact hlow i hi

theorem map_ne_zero_of {R : Type*} [CommRing R] [IsLocalRing R] {F : PowerSeries R} {n : ℕ}
    (hn : coeff n F ∉ maximalIdeal R) : F.map (residue R) ≠ 0 := by
  intro h
  have h2 := congrArg (coeff n) h
  rw [coeff_map, map_zero, residue_eq_zero_iff] at h2
  exact hn h2

/-- A product of two coefficients, one of index at most one, of a series whose first two
coefficients are divisible by `7`. -/
theorem coeff_mul_mem {g : A7} (g0 : coeff 0 g ∈ maximalIdeal ℤ_[7])
    (g1 : coeff 1 g ∈ maximalIdeal ℤ_[7]) {p : ℕ × ℕ} (hp : p.1 ≤ 1 ∨ p.2 ≤ 1) :
    coeff p.1 g * coeff p.2 g ∈ maximalIdeal ℤ_[7] := by
  have hle : ∀ k : ℕ, k ≤ 1 → coeff k g ∈ maximalIdeal ℤ_[7] := by
    intro k hk
    interval_cases k
    · exact g0
    · exact g1
  rcases hp with h | h
  · exact Ideal.mul_mem_right _ _ (hle p.1 h)
  · exact Ideal.mul_mem_left _ _ (hle p.2 h)

/-- **`N ≡ g²` has order four.** -/
theorem order_four {N g : A7} (hNg : N - g * g ∈ J 5)
    (g0 : coeff 0 g ∈ maximalIdeal ℤ_[7]) (g1 : coeff 1 g ∈ maximalIdeal ℤ_[7])
    (g2 : coeff 2 g ∉ maximalIdeal ℤ_[7]) :
    (∀ i < 4, coeff i N ∈ maximalIdeal ℤ_[7]) ∧ coeff 4 N ∉ maximalIdeal ℤ_[7] := by
  have hsplit : ∀ i, coeff i N = coeff i (N - g * g) + coeff i (g * g) := fun i => by
    rw [map_sub, sub_add_cancel]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [hsplit, coeff_mul]
    refine Ideal.add_mem _ (mem_J.mp hNg i (by omega)) (Ideal.sum_mem _ fun p hp => ?_)
    have hpk : p.1 + p.2 = i := Finset.mem_antidiagonal.mp hp
    exact coeff_mul_mem g0 g1 (by omega)
  · have hmem : ((2, 2) : ℕ × ℕ) ∈ Finset.antidiagonal 4 := Finset.mem_antidiagonal.mpr rfl
    have hrest : ∑ p ∈ (Finset.antidiagonal 4).erase (2, 2), coeff p.1 g * coeff p.2 g ∈
        maximalIdeal ℤ_[7] := by
      refine Ideal.sum_mem _ fun p hp => ?_
      obtain ⟨hne, hp4⟩ := Finset.mem_erase.mp hp
      have hpk : p.1 + p.2 = 4 := Finset.mem_antidiagonal.mp hp4
      refine coeff_mul_mem g0 g1 ?_
      by_contra hcon
      push_neg at hcon
      exact hne (Prod.ext (show p.1 = 2 by omega) (show p.2 = 2 by omega))
    have hsq : coeff 2 g * coeff 2 g ∉ maximalIdeal ℤ_[7] := fun h =>
      ((maximalIdeal.isMaximal ℤ_[7]).isPrime.mem_or_mem h).elim g2 g2
    have e4 : coeff 4 (g * g) = coeff 2 g * coeff 2 g +
        ∑ p ∈ (Finset.antidiagonal 4).erase (2, 2), coeff p.1 g * coeff p.2 g := by
      rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    intro h
    apply hsq
    have e : coeff 2 g * coeff 2 g = coeff 4 N - coeff 4 (N - g * g) -
        ∑ p ∈ (Finset.antidiagonal 4).erase (2, 2), coeff p.1 g * coeff p.2 g := by
      rw [hsplit 4, e4]
      ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ h (mem_J.mp hNg 4 (by norm_num))) hrest

/-! ## Monic polynomials of low degree -/

theorem eval₂_quad {R S : Type*} [CommRing R] [CommRing S] {W : Polynomial R} (hW : W.Monic)
    (hd : W.natDegree = 2) (φ : R →+* S) (x : S) :
    W.eval₂ φ x = x ^ 2 + φ (W.coeff 1) * x + φ (W.coeff 0) := by
  have hc2 : W.coeff 2 = 1 := by
    rw [← hd]
    exact hW.coeff_natDegree
  rw [Polynomial.eval₂_eq_sum_range, hd, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hc2, map_one, pow_zero, pow_one]
  ring

theorem eval₂_lin {R S : Type*} [CommRing R] [CommRing S] {W : Polynomial R} (hW : W.Monic)
    (hd : W.natDegree = 1) (φ : R →+* S) (x : S) :
    W.eval₂ φ x = x + φ (W.coeff 0) := by
  have hc1 : W.coeff 1 = 1 := by
    rw [← hd]
    exact hW.coeff_natDegree
  rw [Polynomial.eval₂_eq_sum_range, hd, Finset.sum_range_succ, Finset.sum_range_one, hc1,
    map_one, pow_zero, pow_one]
  ring

/-- The value of a polynomial of degree below two. -/
theorem eval₂_low2 {R S : Type*} [CommRing R] [CommRing S] {r : Polynomial R}
    (hr : r.natDegree < 2) (φ : R →+* S) (x : S) :
    r.eval₂ φ x = φ (r.coeff 0) + φ (r.coeff 1) * x := by
  rw [Polynomial.eval₂_eq_sum_range' φ hr, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, mul_one, pow_one]

/-- The value of a polynomial of degree below one. -/
theorem eval₂_low1 {R S : Type*} [CommRing R] [CommRing S] {r : Polynomial R}
    (hr : r.natDegree < 1) (φ : R →+* S) (x : S) : r.eval₂ φ x = φ (r.coeff 0) := by
  rw [Polynomial.eval₂_eq_sum_range' φ hr, Finset.sum_range_one, pow_zero, mul_one]

/-- The remainder of Weierstrass division by a series of order `n` has degree below `n`. -/
theorem natDegree_mod_lt {F1 F2 : PowerSeries A7} {n : ℕ}
    (hord : (F1.map (residue A7)).order.toNat = n) : (F2 %ʷ F1).natDegree < n ∨ n = 0 := by
  have h := PowerSeries.degree_weierstrassMod_lt F2 F1
  rw [hord] at h
  have hc := (Polynomial.degree_lt_iff_coeff_zero _ _).mp h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact Or.inr hn
  · left
    have hle : (F2 %ʷ F1).natDegree ≤ n - 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => hc N (by omega)
    omega

/-! ## At most four solutions -/

/-- **Rank-zero points: at most four solutions.** -/
theorem count_two {F1 F2 : PowerSeries A7}
    (h0 : coeff 0 F1 ∈ J 5) (h1 : coeff 1 F1 ∈ J 5) (h2 : coeff 2 F1 ∉ maximalIdeal A7)
    (g0 : coeff 0 (coeff 0 F2) ∈ maximalIdeal ℤ_[7])
    (g1 : coeff 1 (coeff 0 F2) ∈ maximalIdeal ℤ_[7])
    (g2 : coeff 2 (coeff 0 F2) ∉ maximalIdeal ℤ_[7])
    (Z : Finset (O7 × O7))
    (hZ : ∀ p ∈ Z, ∃ (hs : ‖(p.1 : C7)‖ < 1) (ht : ‖(p.2 : C7)‖ < 1),
      ev2 p.1 p.2 hs ht F1 = 0 ∧ ev2 p.1 p.2 hs ht F2 = 0) :
    Z.card ≤ 4 := by
  classical
  -- `F₁` has order two modulo the maximal ideal
  have hord : (F1.map (residue A7)).order = ((2 : ℕ) : ℕ∞) := by
    refine order_map_eq (fun i hi => ?_) h2
    interval_cases i
    · exact mem_max_of_J (by norm_num) h0
    · exact mem_max_of_J (by norm_num) h1
  have hF1 : F1.map (residue A7) ≠ 0 := map_ne_zero_of h2
  have htoN : (F1.map (residue A7)).order.toNat = 2 := by rw [hord, ENat.toNat_coe]
  -- Weierstrass preparation of `F₁`
  obtain ⟨W1, U1, H⟩ := PowerSeries.exists_isWeierstrassFactorization hF1
  have hdeg : W1.natDegree = 2 := by rw [H.natDegree_eq_toNat_order_map, htoN]
  have hmon : W1.Monic := H.isDistinguishedAt.monic
  obtain ⟨u, hu⟩ : IsUnit (coeff 0 U1) := by
    rw [coeff_zero_eq_constantCoeff_apply]
    exact isUnit_iff_constantCoeff.mp H.isUnit
  have e0 : coeff 0 F1 = W1.coeff 0 * coeff 0 U1 := by
    rw [H.eq_mul, NahmDR.TCount.coeff_zero_mul', Polynomial.coeff_coe]
  have e1 : coeff 1 F1 = W1.coeff 0 * coeff 1 U1 + W1.coeff 1 * coeff 0 U1 := by
    rw [H.eq_mul, NahmDR.TCount.coeff_one_mul', Polynomial.coeff_coe, Polynomial.coeff_coe]
  have hp0 : W1.coeff 0 ∈ J 5 := by
    have e : W1.coeff 0 = coeff 0 F1 * ↑u⁻¹ := by
      rw [e0, ← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [e]
    exact Ideal.mul_mem_right _ _ h0
  have hp1 : W1.coeff 1 ∈ J 5 := by
    have e : W1.coeff 1 = (coeff 1 F1 - W1.coeff 0 * coeff 1 U1) * ↑u⁻¹ := by
      rw [e1, ← hu, add_sub_cancel_left, mul_assoc, Units.mul_inv, mul_one]
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.sub_mem _ h1 (Ideal.mul_mem_right _ _ hp0))
  -- Weierstrass division of `F₂` by `F₁`
  have hdiv0 := PowerSeries.eq_mul_weierstrassDiv_add_weierstrassMod F2 hF1
  have hrdeg0 := natDegree_mod_lt (F2 := F2) htoN
  obtain ⟨r, hr⟩ : ∃ r : Polynomial A7, r = F2 %ʷ F1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : PowerSeries A7, q = F2 /ʷ F1 := ⟨_, rfl⟩
  rw [← hr, ← hq] at hdiv0
  rw [← hr] at hrdeg0
  have hrdeg : r.natDegree < 2 := hrdeg0.resolve_right (by norm_num)
  have hdiv : F2 = F1 * q + (r : PowerSeries A7) := hdiv0
  -- `r₀ ≡ g`
  have hr0 : r.coeff 0 - coeff 0 F2 ∈ J 5 := by
    have e : coeff 0 F2 = coeff 0 F1 * coeff 0 q + r.coeff 0 := by
      rw [hdiv, map_add, NahmDR.TCount.coeff_zero_mul', Polynomial.coeff_coe]
    have e2 : r.coeff 0 - coeff 0 F2 = -(coeff 0 F1 * coeff 0 q) := by
      rw [e]
      ring
    rw [e2]
    exact neg_mem (Ideal.mul_mem_right _ _ h0)
  -- the eliminant `N`
  obtain ⟨N, hNdef⟩ : ∃ N : A7, N = r.coeff 0 * r.coeff 0 - W1.coeff 1 * (r.coeff 0 * r.coeff 1) +
      W1.coeff 0 * (r.coeff 1 * r.coeff 1) := ⟨_, rfl⟩
  have hNJ : N - coeff 0 F2 * coeff 0 F2 ∈ J 5 := by
    have e : N - coeff 0 F2 * coeff 0 F2 =
        (r.coeff 0 - coeff 0 F2) * (r.coeff 0 + coeff 0 F2) -
          W1.coeff 1 * (r.coeff 0 * r.coeff 1) + W1.coeff 0 * (r.coeff 1 * r.coeff 1) := by
      rw [hNdef]
      ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hr0)
      (Ideal.mul_mem_right _ _ hp1)) (Ideal.mul_mem_right _ _ hp0)
  obtain ⟨hNlow, hN4⟩ := order_four hNJ g0 g1 g2
  have hordN : (N.map (residue ℤ_[7])).order = ((4 : ℕ) : ℕ∞) := order_map_eq hNlow hN4
  have hN : N.map (residue ℤ_[7]) ≠ 0 := map_ne_zero_of hN4
  obtain ⟨WN, UN, HN⟩ := PowerSeries.exists_isWeierstrassFactorization hN
  have hdegN : WN.natDegree = 4 := by
    rw [HN.natDegree_eq_toNat_order_map, hordN, ENat.toNat_coe]
  have hmonN : WN.Monic := HN.isDistinguishedAt.monic
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial O7, Q = WN.map (algebraMap ℤ_[7] O7) := ⟨_, rfl⟩
  have hQ0 : Q ≠ 0 := by
    rw [hQ]
    exact (hmonN.map _).ne_zero
  have hQdeg : Q.natDegree = 4 := by
    rw [hQ, hmonN.natDegree_map, hdegN]
  -- the facts at a solution
  have key : ∀ p ∈ Z, ∃ ht : ‖(p.2 : C7)‖ < 1,
      evZ p.2 ht (r.coeff 0) + evZ p.2 ht (r.coeff 1) * p.1 = 0 ∧
        p.1 ^ 2 + evZ p.2 ht (W1.coeff 1) * p.1 + evZ p.2 ht (W1.coeff 0) = 0 := by
    intro p hp
    obtain ⟨hs, ht, z1, z2⟩ := hZ p hp
    refine ⟨ht, ?_, ?_⟩
    · have h := congrArg (ev2 p.1 p.2 hs ht) hdiv
      rw [map_add, map_mul, z1, zero_mul, zero_add, ev2_coe, z2, eval₂_low2 hrdeg] at h
      exact h.symm
    · have h := congrArg (ev2 p.1 p.2 hs ht) H.eq_mul
      rw [map_mul, z1, ev2_coe] at h
      have hu1 : IsUnit (ev2 p.1 p.2 hs ht U1) := H.isUnit.map _
      have hw : W1.eval₂ (evZ p.2 ht) p.1 = 0 := hu1.mul_left_eq_zero.mp h.symm
      rwa [eval₂_quad hmon hdeg] at hw
  -- the eliminant vanishes at the solutions
  have hNt : ∀ p ∈ Z, ∀ ht : ‖(p.2 : C7)‖ < 1, evZ p.2 ht N = 0 := by
    intro p hp ht
    obtain ⟨ht', k1', k2'⟩ := key p hp
    have k1 : evZ p.2 ht (r.coeff 0) + evZ p.2 ht (r.coeff 1) * p.1 = 0 := k1'
    have k2 : p.1 ^ 2 + evZ p.2 ht (W1.coeff 1) * p.1 + evZ p.2 ht (W1.coeff 0) = 0 := k2'
    rw [hNdef]
    simp only [map_add, map_sub, map_mul]
    linear_combination (evZ p.2 ht (r.coeff 1)) ^ 2 * k2 +
      (evZ p.2 ht (r.coeff 0) - evZ p.2 ht (r.coeff 1) * p.1 -
        evZ p.2 ht (W1.coeff 1) * evZ p.2 ht (r.coeff 1)) * k1
  have hWt : ∀ p ∈ Z, ∀ ht : ‖(p.2 : C7)‖ < 1, evZ p.2 ht (WN : A7) = 0 := by
    intro p hp ht
    have h := congrArg (evZ p.2 ht) HN.eq_mul
    rw [map_mul, hNt p hp ht] at h
    have hu : IsUnit (evZ p.2 ht UN) := HN.isUnit.map _
    exact hu.mul_left_eq_zero.mp h.symm
  have hroot : ∀ p ∈ Z, Q.IsRoot p.2 := by
    intro p hp
    obtain ⟨ht, -, -⟩ := key p hp
    have hw := hWt p hp ht
    rw [evZ_coe] at hw
    rw [hQ, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact hw
  -- a multiple root
  have hmult : ∀ p ∈ Z, ∀ ht : ‖(p.2 : C7)‖ < 1, evZ p.2 ht (r.coeff 0) = 0 →
      evZ p.2 ht (r.coeff 1) = 0 → 1 < Q.rootMultiplicity p.2 := by
    intro p hp ht hR0 hR1
    rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hQ0]
    refine ⟨hroot p hp, ?_⟩
    have hdN : evZ p.2 ht (PowerSeries.derivative ℤ_[7] N) = 0 := by
      rw [hNdef]
      simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, map_mul, hR0, hR1,
        mul_zero, zero_mul, add_zero, sub_zero, zero_add]
    have hd := congrArg (fun f => evZ p.2 ht (PowerSeries.derivative ℤ_[7] f)) HN.eq_mul
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hWt p hp ht, zero_mul,
      zero_add] at hd
    rw [hdN] at hd
    have hu : IsUnit (evZ p.2 ht UN) := HN.isUnit.map _
    have hdW : evZ p.2 ht (PowerSeries.derivative ℤ_[7] (WN : A7)) = 0 :=
      hu.mul_right_eq_zero.mp hd.symm
    rw [PowerSeries.derivative_coe, evZ_coe] at hdW
    rw [hQ, Polynomial.IsRoot.def, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact hdW
  -- the fibres over the values of `t`
  have hfib : ∀ t ∈ Z.image Prod.snd,
      (Z.filter (fun p => p.2 = t)).card ≤ Q.rootMultiplicity t := by
    intro t htT
    obtain ⟨p0, hp0, hpt⟩ := Finset.mem_image.mp htT
    obtain ⟨ht0', -, -⟩ := key p0 hp0
    have ht0 : ‖(t : C7)‖ < 1 := by
      rw [← hpt]
      exact ht0'
    have hfacts : ∀ p ∈ Z, p.2 = t →
        evZ t ht0 (r.coeff 0) + evZ t ht0 (r.coeff 1) * p.1 = 0 ∧
          p.1 ^ 2 + evZ t ht0 (W1.coeff 1) * p.1 + evZ t ht0 (W1.coeff 0) = 0 := by
      intro p hp hpt'
      obtain ⟨ht', k1, k2⟩ := key p hp
      have e : ∀ f : A7, evZ p.2 ht' f = evZ t ht0 f := fun f => evZ_congr ht' ht0 hpt' f
      simp only [e] at k1 k2
      exact ⟨k1, k2⟩
    have hrootT : Q.IsRoot t := by
      rw [← hpt]
      exact hroot p0 hp0
    by_cases hR1 : evZ t ht0 (r.coeff 1) = 0
    · -- a double root, and at most two values of `s`
      have hR0 : evZ t ht0 (r.coeff 0) = 0 := by
        have h := (hfacts p0 hp0 hpt).1
        rw [hR1, zero_mul, add_zero] at h
        exact h
      have h2 : 1 < Q.rootMultiplicity t := by
        have h := hmult p0 hp0 ht0'
          (by rw [evZ_congr ht0' ht0 hpt]; exact hR0)
          (by rw [evZ_congr ht0' ht0 hpt]; exact hR1)
        rwa [hpt] at h
      have hQt0 : W1.map (evZ t ht0) ≠ 0 := (hmon.map _).ne_zero
      have himg : (Z.filter (fun p => p.2 = t)).image Prod.fst ⊆
          (W1.map (evZ t ht0)).roots.toFinset := by
        intro s hs
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨haZ, hat⟩ := Finset.mem_filter.mp ha
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQt0, Polynomial.IsRoot.def,
          Polynomial.eval_map, eval₂_quad hmon hdeg]
        exact (hfacts a haZ hat).2
      have hinj : Set.InjOn (Prod.fst : O7 × O7 → O7)
          ((Z.filter (fun p => p.2 = t) : Finset (O7 × O7)) : Set (O7 × O7)) := by
        intro a ha b hb hab
        have hat := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hbt := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        exact Prod.ext hab (hat.trans hbt.symm)
      have hc : (Z.filter (fun p => p.2 = t)).card ≤ 2 :=
        calc (Z.filter (fun p => p.2 = t)).card =
              ((Z.filter (fun p => p.2 = t)).image Prod.fst).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (W1.map (evZ t ht0)).roots.toFinset.card := Finset.card_le_card himg
          _ ≤ Multiset.card (W1.map (evZ t ht0)).roots := Multiset.toFinset_card_le _
          _ ≤ (W1.map (evZ t ht0)).natDegree := Polynomial.card_roots' _
          _ = 2 := by rw [hmon.natDegree_map, hdeg]
      omega
    · -- one value of `s`
      have h1 : 0 < Q.rootMultiplicity t := (Polynomial.rootMultiplicity_pos hQ0).mpr hrootT
      have hc : (Z.filter (fun p => p.2 = t)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        obtain ⟨haZ, hat⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbZ, hbt⟩ := Finset.mem_filter.mp hb
        have ka := (hfacts a haZ hat).1
        have kb := (hfacts b hbZ hbt).1
        have hdiff : evZ t ht0 (r.coeff 1) * (a.1 - b.1) = 0 := by
          linear_combination ka - kb
        have hab : a.1 = b.1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hR1)
        exact Prod.ext hab (hat.trans hbt.symm)
      omega
  -- summing over the values of `t`
  have hsub : Z ⊆ (Z.image Prod.snd).biUnion (fun t => Z.filter (fun p => p.2 = t)) := by
    intro p hp
    rw [Finset.mem_biUnion]
    exact ⟨p.2, Finset.mem_image_of_mem _ hp, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hroots : Z.image Prod.snd ⊆ Q.roots.toFinset := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
    exact hroot p hp
  calc Z.card ≤ ((Z.image Prod.snd).biUnion (fun t => Z.filter (fun p => p.2 = t))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ t ∈ Z.image Prod.snd, (Z.filter (fun p => p.2 = t)).card := Finset.card_biUnion_le
    _ ≤ ∑ t ∈ Z.image Prod.snd, Q.rootMultiplicity t := Finset.sum_le_sum hfib
    _ ≤ ∑ t ∈ Q.roots.toFinset, Q.rootMultiplicity t := Finset.sum_le_sum_of_subset hroots
    _ = ∑ t ∈ Q.roots.toFinset, Q.roots.count t :=
        Finset.sum_congr rfl fun t _ => (Polynomial.count_roots Q).symm
    _ = Multiset.card Q.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ = 4 := hQdeg

/-! ## At most two solutions -/

/-- **Folds: at most two solutions.** -/
theorem count_one {F1 F2 : PowerSeries A7}
    (h0 : coeff 0 F1 ∈ J 3) (h1 : coeff 1 F1 ∉ maximalIdeal A7)
    (g0 : coeff 0 (coeff 0 F2) ∈ maximalIdeal ℤ_[7])
    (g1 : coeff 1 (coeff 0 F2) ∈ maximalIdeal ℤ_[7])
    (g2 : coeff 2 (coeff 0 F2) ∉ maximalIdeal ℤ_[7])
    (Z : Finset (O7 × O7))
    (hZ : ∀ p ∈ Z, ∃ (hs : ‖(p.1 : C7)‖ < 1) (ht : ‖(p.2 : C7)‖ < 1),
      ev2 p.1 p.2 hs ht F1 = 0 ∧ ev2 p.1 p.2 hs ht F2 = 0) :
    Z.card ≤ 2 := by
  classical
  have hord : (F1.map (residue A7)).order = ((1 : ℕ) : ℕ∞) := by
    refine order_map_eq (fun i hi => ?_) h1
    interval_cases i
    exact mem_max_of_J (by norm_num) h0
  have hF1 : F1.map (residue A7) ≠ 0 := map_ne_zero_of h1
  have htoN : (F1.map (residue A7)).order.toNat = 1 := by rw [hord, ENat.toNat_coe]
  obtain ⟨W1, U1, H⟩ := PowerSeries.exists_isWeierstrassFactorization hF1
  have hdeg : W1.natDegree = 1 := by rw [H.natDegree_eq_toNat_order_map, htoN]
  have hmon : W1.Monic := H.isDistinguishedAt.monic
  -- Weierstrass division of `F₂` by `F₁`
  have hdiv0 := PowerSeries.eq_mul_weierstrassDiv_add_weierstrassMod F2 hF1
  have hrdeg0 := natDegree_mod_lt (F2 := F2) htoN
  obtain ⟨r, hr⟩ : ∃ r : Polynomial A7, r = F2 %ʷ F1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : PowerSeries A7, q = F2 /ʷ F1 := ⟨_, rfl⟩
  rw [← hr, ← hq] at hdiv0
  rw [← hr] at hrdeg0
  have hrdeg : r.natDegree < 1 := hrdeg0.resolve_right (by norm_num)
  have hdiv : F2 = F1 * q + (r : PowerSeries A7) := hdiv0
  -- `r₀ ≡ g` has order two modulo `7`
  have hr0 : r.coeff 0 - coeff 0 F2 ∈ J 3 := by
    have e : coeff 0 F2 = coeff 0 F1 * coeff 0 q + r.coeff 0 := by
      rw [hdiv, map_add, NahmDR.TCount.coeff_zero_mul', Polynomial.coeff_coe]
    have e2 : r.coeff 0 - coeff 0 F2 = -(coeff 0 F1 * coeff 0 q) := by
      rw [e]
      ring
    rw [e2]
    exact neg_mem (Ideal.mul_mem_right _ _ h0)
  have hsplit : ∀ i, coeff i (r.coeff 0) =
      coeff i (r.coeff 0 - coeff 0 F2) + coeff i (coeff 0 F2) := fun i => by
    rw [map_sub, sub_add_cancel]
  have hlow : ∀ i < 2, coeff i (r.coeff 0) ∈ maximalIdeal ℤ_[7] := by
    intro i hi
    rw [hsplit]
    refine Ideal.add_mem _ (mem_J.mp hr0 i (by omega)) ?_
    interval_cases i
    · exact g0
    · exact g1
  have htwo : coeff 2 (r.coeff 0) ∉ maximalIdeal ℤ_[7] := by
    intro h
    apply g2
    have e : coeff 2 (coeff 0 F2) = coeff 2 (r.coeff 0) - coeff 2 (r.coeff 0 - coeff 0 F2) := by
      rw [hsplit 2]
      ring
    rw [e]
    exact Ideal.sub_mem _ h (mem_J.mp hr0 2 (by norm_num))
  have hordr : ((r.coeff 0).map (residue ℤ_[7])).order = ((2 : ℕ) : ℕ∞) := order_map_eq hlow htwo
  have hr0ne : (r.coeff 0).map (residue ℤ_[7]) ≠ 0 := map_ne_zero_of htwo
  -- the facts at a solution
  have key : ∀ p ∈ Z, ∃ ht : ‖(p.2 : C7)‖ < 1,
      evZ p.2 ht (r.coeff 0) = 0 ∧ p.1 + evZ p.2 ht (W1.coeff 0) = 0 := by
    intro p hp
    obtain ⟨hs, ht, z1, z2⟩ := hZ p hp
    refine ⟨ht, ?_, ?_⟩
    · have h := congrArg (ev2 p.1 p.2 hs ht) hdiv
      rw [map_add, map_mul, z1, zero_mul, zero_add, ev2_coe, z2, eval₂_low1 hrdeg] at h
      exact h.symm
    · have h := congrArg (ev2 p.1 p.2 hs ht) H.eq_mul
      rw [map_mul, z1, ev2_coe] at h
      have hu1 : IsUnit (ev2 p.1 p.2 hs ht U1) := H.isUnit.map _
      have hw : W1.eval₂ (evZ p.2 ht) p.1 = 0 := hu1.mul_left_eq_zero.mp h.symm
      rwa [eval₂_lin hmon hdeg] at hw
  -- the values of `t` are zeros of `r₀`, and determine the solution
  have hT := card_roots_O7_le (r.coeff 0) hr0ne (Z.image Prod.snd) (fun t ht => by
    obtain ⟨p, hp, hpt⟩ := Finset.mem_image.mp ht
    obtain ⟨htp, k1, -⟩ := key p hp
    rw [evZ_apply, hpt] at k1
    refine ⟨?_, k1⟩
    rw [← hpt]
    exact htp)
  rw [hordr, ENat.toNat_coe] at hT
  have hinj : Set.InjOn Prod.snd (Z : Set (O7 × O7)) := by
    intro a ha b hb hab
    obtain ⟨hta, -, ka⟩ := key a (Finset.mem_coe.mp ha)
    obtain ⟨htb, -, kb⟩ := key b (Finset.mem_coe.mp hb)
    rw [evZ_congr hta htb hab] at ka
    exact Prod.ext (by linear_combination ka - kb) hab
  rw [← Finset.card_image_of_injOn hinj]
  exact hT

end NahmDR.Wst2
