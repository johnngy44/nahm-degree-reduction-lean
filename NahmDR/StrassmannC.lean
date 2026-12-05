import NahmDR.Strassmann

/-!
# Strassmann's theorem over a complete ultrametric field

Let `F` be a complete normed field with an ultrametric norm (for instance `ℂ₇`) and let
`f(x) = ∑ aₙ xⁿ` with `‖aₙ‖ → 0`. If `N` is the last index at which `‖aₙ‖` is largest, then `f`
has at most `N` zeros in the closed unit disc `‖x‖ ≤ 1` (`card_zeros_le`). Rescaling by any `c ≠ 0`
gives the same statement on the closed disc `‖x‖ ≤ ‖c‖` (`card_zeros_le_of_radius`).

The proof is the classical one (Cassels, *Local Fields*, Theorem 4.1 of Chapter 4): at a zero `α`,
`f(x) = (x − α) g(x)` with `gₙ = ∑ₖ a_{n+1+k} αᵏ`, and `g` satisfies the hypothesis with `N − 1`.
Only single series are manipulated; no preparation theorem is used.

`NahmDR/Strassmann.lean` proves the open-disc statement for coefficients in `ℤ₇`. The present
version allows coefficients in `F` and closed discs of any radius `‖c‖`, which is the form used in
Sections 10.1 and 11.15 (discs `v(v) ≥ ρ` with `1/6 < ρ < 1`) and 24.12 (`w = πu`, `π² = 7`).
-/

open Filter Topology

namespace NahmDR.StrassmannC

variable {F : Type*} [NormedField F]

/-- The value `∑ aₙ xⁿ` (zero if the series does not converge). -/
noncomputable def ev (a : ℕ → F) (x : F) : F := ∑' n, a n * x ^ n

/-- The coefficients tend to zero. -/
def Null (a : ℕ → F) : Prop := Tendsto (fun n => ‖a n‖) atTop (𝓝 0)

theorem Null.of_le {c d : ℕ → F} (hc : Null c) (h : ∀ n, ‖d n‖ ≤ ‖c n‖) : Null d :=
  squeeze_zero (fun _ => norm_nonneg _) h hc

theorem Null.shift {c : ℕ → F} (hc : Null c) (m : ℕ) : Null fun k => c (k + m) := by
  unfold Null at hc ⊢
  exact hc.comp (tendsto_add_atTop_nat m)

theorem Null.term {c : ℕ → F} (hc : Null c) {x : F} (hx : ‖x‖ ≤ 1) :
    Null fun n => c n * x ^ n :=
  hc.of_le fun n => by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)

section Ultra

variable [IsUltrametricDist F]

theorem norm_tsum_le {c : ℕ → F} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, ‖c n‖ ≤ C) :
    ‖∑' n, c n‖ ≤ C :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC h

/-- Strict version: the largest term of a null sequence is attained. -/
theorem norm_tsum_lt {c : ℕ → F} {C : ℝ} (hc : Null c) (h : ∀ n, ‖c n‖ < C) :
    ‖∑' n, c n‖ < C := by
  have hC : 0 < C := (norm_nonneg _).trans_lt (h 0)
  obtain ⟨M, hM⟩ : ∃ M, ∀ n ≥ M, ‖c n‖ ≤ C / 2 :=
    eventually_atTop.mp (Filter.Tendsto.eventually hc (ge_mem_nhds (half_pos hC)))
  obtain ⟨n0, -, hn0⟩ := (Finset.range (M + 1)).exists_max_image (fun n => ‖c n‖) ⟨0, by simp⟩
  have hle : ∀ n, ‖c n‖ ≤ max (C / 2) ‖c n0‖ := by
    intro n
    rcases le_or_gt M n with hn | hn
    · exact (hM n hn).trans (le_max_left _ _)
    · exact (hn0 n (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  exact (norm_tsum_le ((half_pos hC).le.trans (le_max_left _ _)) hle).trans_lt
    (max_lt (half_lt_self hC) (h n0))

/-- The coefficients `bₙ = ∑ₖ a_{n+1+k} αᵏ` of `(f(x) − f(α))/(x − α)`. -/
noncomputable def quot (a : ℕ → F) (α : F) (n : ℕ) : F := ∑' k, a (k + (n + 1)) * α ^ k

variable {a : ℕ → F} {α : F}

theorem null_quot (ha : Null a) (hα : ‖α‖ ≤ 1) : Null (quot a α) := by
  unfold Null at ha ⊢
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := ha (ε / 2) (half_pos hε)
  refine ⟨M, fun n hn => ?_⟩
  have hb : ∀ m ≥ M, ‖a m‖ ≤ ε / 2 := fun m hm => by
    have := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    exact this.le
  have hq : ‖quot a α n‖ ≤ ε / 2 := by
    unfold quot
    refine norm_tsum_le (half_pos hε).le fun k => ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hα)).trans
      (hb _ (by omega))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

theorem norm_quot_le (hα : ‖α‖ ≤ 1) {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ m, n < m → ‖a m‖ ≤ C) :
    ‖quot a α n‖ ≤ C := by
  unfold quot
  refine norm_tsum_le hC fun k => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hα)).trans
    (h _ (by omega))

theorem norm_quot_lt (ha : Null a) (hα : ‖α‖ ≤ 1) {n : ℕ} {C : ℝ} (h : ∀ m, n < m → ‖a m‖ < C) :
    ‖quot a α n‖ < C := by
  unfold quot
  refine norm_tsum_lt ((ha.shift (n + 1)).term hα) fun k => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hα)).trans_lt
    (h _ (by omega))

end Ultra

section Complete

variable [IsUltrametricDist F] [CompleteSpace F] {a : ℕ → F} {α : F}

/-- In a complete ultrametric field a series converges as soon as its terms tend to zero. -/
theorem Null.summable {c : ℕ → F} (hc : Null c) : Summable c := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hc

theorem quot_eq (ha : Null a) (hα : ‖α‖ ≤ 1) (n : ℕ) :
    quot a α n = a (n + 1) + α * quot a α (n + 1) := by
  have hs : Summable fun k => a (k + (n + 1)) * α ^ k := ((ha.shift (n + 1)).term hα).summable
  show ∑' k, a (k + (n + 1)) * α ^ k = a (n + 1) + α * ∑' k, a (k + (n + 1 + 1)) * α ^ k
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left, zero_add, pow_zero, mul_one]
  congr 1
  refine tsum_congr fun k => ?_
  rw [show k + 1 + (n + 1) = k + (n + 1 + 1) by omega, pow_succ]
  ring

theorem mul_quot_zero (ha : Null a) (hα : ‖α‖ ≤ 1) : α * quot a α 0 = ev a α - a 0 := by
  have hs : Summable fun n => a n * α ^ n := (ha.term hα).summable
  show α * ∑' k, a (k + (0 + 1)) * α ^ k = ∑' n, a n * α ^ n - a 0
  rw [hs.tsum_eq_zero_add, pow_zero, mul_one, add_sub_cancel_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [show k + (0 + 1) = k + 1 by omega, pow_succ]
  ring

/-- **Division by `x − α`.** At a zero `α` of the closed disc, `f(x) = (x − α) g(x)` on that disc. -/
theorem ev_eq_mul (ha : Null a) (hα : ‖α‖ ≤ 1) (h0 : ev a α = 0) {x : F} (hx : ‖x‖ ≤ 1) :
    ev a x = (x - α) * ev (quot a α) x := by
  have hb : Null (quot a α) := null_quot ha hα
  have hax : Summable fun n => a n * x ^ n := (ha.term hx).summable
  have hbx : Summable fun n => quot a α n * x ^ n := (hb.term hx).summable
  have s1 : Summable fun n => quot a α n * x ^ (n + 1) :=
    (hb.term hx).summable.mul_left x |>.congr fun n => by ring
  have s2 : Summable fun n => α * (quot a α (n + 1) * x ^ (n + 1)) :=
    ((hb.term hx).shift 1).summable.mul_left α
  have h00 : a 0 = -(α * quot a α 0) := by rw [mul_quot_zero ha hα, h0]; ring
  have hrec : ∀ n, a (n + 1) = quot a α n - α * quot a α (n + 1) := fun n => by
    rw [quot_eq ha hα n]; ring
  have e1 : ev a x = a 0 + ∑' n, a (n + 1) * x ^ (n + 1) := by
    rw [ev, hax.tsum_eq_zero_add, pow_zero, mul_one]
  have e2 : ∑' n, a (n + 1) * x ^ (n + 1) =
      ∑' n, quot a α n * x ^ (n + 1) - α * ∑' n, quot a α (n + 1) * x ^ (n + 1) := by
    rw [← tsum_mul_left, ← s1.tsum_sub s2]
    refine tsum_congr fun n => ?_
    rw [hrec n]
    ring
  have e3 : ev (quot a α) x = quot a α 0 + ∑' n, quot a α (n + 1) * x ^ (n + 1) := by
    rw [ev, hbx.tsum_eq_zero_add, pow_zero, mul_one]
  have e4 : x * ev (quot a α) x = ∑' n, quot a α n * x ^ (n + 1) := by
    rw [ev, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    ring
  rw [e1, e2, sub_mul, e4, e3, h00]
  ring

/-- With `N = 0` there is no zero in the closed unit disc. -/
theorem ev_ne_zero (ha : Null a) (h : ∀ n, 0 < n → ‖a n‖ < ‖a 0‖) {x : F} (hx : ‖x‖ ≤ 1) :
    ev a x ≠ 0 := by
  have hax : Summable fun n => a n * x ^ n := (ha.term hx).summable
  have htail : ‖∑' n, a (n + 1) * x ^ (n + 1)‖ < ‖a 0‖ :=
    norm_tsum_lt ((ha.term hx).shift 1) fun n => by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans_lt
        (h (n + 1) (Nat.succ_pos n))
  have e : ev a x = a 0 + ∑' n, a (n + 1) * x ^ (n + 1) := by
    rw [ev, hax.tsum_eq_zero_add, pow_zero, mul_one]
  intro h0
  rw [e] at h0
  rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at htail
  exact lt_irrefl _ htail

/-- **Strassmann's theorem.** If `‖aₙ‖ → 0` and `N` is the last index at which `‖aₙ‖` is largest,
then `∑ aₙ xⁿ` has at most `N` zeros with `‖x‖ ≤ 1`. -/
theorem card_zeros_le (N : ℕ) : ∀ (a : ℕ → F), Null a → (∀ n, ‖a n‖ ≤ ‖a N‖) →
    (∀ n, N < n → ‖a n‖ < ‖a N‖) → ∀ S : Finset F, (∀ x ∈ S, ‖x‖ ≤ 1 ∧ ev a x = 0) →
    S.card ≤ N := by
  classical
  induction N with
  | zero =>
    intro a ha _ hlast S hS
    rw [Nat.le_zero, Finset.card_eq_zero]
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact ev_ne_zero ha hlast (hS x hx).1 (hS x hx).2
  | succ N ih =>
    intro a ha hmax hlast S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨α, hαS⟩
    · simp
    obtain ⟨hα, h0⟩ := hS α hαS
    have hlt : ∀ n, N + 1 ≤ n → ‖quot a α n‖ < ‖a (N + 1)‖ := fun n hn =>
      norm_quot_lt ha hα fun m hm => hlast m (by omega)
    have heq : ‖quot a α N‖ = ‖a (N + 1)‖ := by
      rw [quot_eq ha hα N]
      have h1 : ‖α * quot a α (N + 1)‖ < ‖a (N + 1)‖ := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hα).trans_lt (hlt (N + 1) le_rfl)
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne', max_eq_left h1.le]
    have hmax' : ∀ n, ‖quot a α n‖ ≤ ‖quot a α N‖ := fun n => by
      rw [heq]
      exact norm_quot_le hα (norm_nonneg _) fun m _ => hmax m
    have hlast' : ∀ n, N < n → ‖quot a α n‖ < ‖quot a α N‖ := fun n hn => by
      rw [heq]
      exact hlt n hn
    have hcard := ih (quot a α) (null_quot ha hα) hmax' hlast' (S.erase α) fun x hx => by
      obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
      obtain ⟨hx1, hx0⟩ := hS x hxS
      refine ⟨hx1, ?_⟩
      rw [ev_eq_mul ha hα h0 hx1] at hx0
      exact (mul_eq_zero.mp hx0).resolve_left (sub_ne_zero.mpr hne)
    have := Finset.card_erase_add_one hαS
    omega

/-- **Strassmann on the closed disc of radius `‖c‖`.** -/
theorem card_zeros_le_of_radius (a : ℕ → F) {c : F} (hc : c ≠ 0)
    (ha : Null fun n => a n * c ^ n) (N : ℕ)
    (hmax : ∀ n, ‖a n‖ * ‖c‖ ^ n ≤ ‖a N‖ * ‖c‖ ^ N)
    (hlast : ∀ n, N < n → ‖a n‖ * ‖c‖ ^ n < ‖a N‖ * ‖c‖ ^ N)
    (S : Finset F) (hS : ∀ x ∈ S, ‖x‖ ≤ ‖c‖ ∧ ev a x = 0) : S.card ≤ N := by
  classical
  have key := card_zeros_le N (fun n => a n * c ^ n) ha
    (by simpa only [norm_mul, norm_pow] using hmax)
    (by simpa only [norm_mul, norm_pow] using hlast) (S.image fun x => x / c) ?_
  · have hinj : Function.Injective fun x : F => x / c := fun x y h => (div_left_inj' hc).mp h
    rwa [Finset.card_image_of_injective _ hinj] at key
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hx1, hx0⟩ := hS x hx
    refine ⟨?_, ?_⟩
    · rw [norm_div]
      exact div_le_one_of_le₀ hx1 (norm_nonneg _)
    · have hterm : ∀ n, a n * c ^ n * (x / c) ^ n = a n * x ^ n := fun n => by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero n hc)]
      show ∑' n, a n * c ^ n * (x / c) ^ n = 0
      simp_rw [hterm]
      exact hx0

end Complete

end NahmDR.StrassmannC

namespace NahmDR.Strassmann

/-- `ℂ₇` is ultrametric, so the general statement applies to it. -/
instance : IsUltrametricDist C7 :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm C7.isNonarchimedean

/-- Strassmann's theorem on a closed disc of `ℂ₇`, with coefficients in `ℂ₇`. -/
theorem card_zeros_C7_le (a : ℕ → C7) {c : C7} (hc : c ≠ 0)
    (ha : StrassmannC.Null fun n => a n * c ^ n) (N : ℕ)
    (hmax : ∀ n, ‖a n‖ * ‖c‖ ^ n ≤ ‖a N‖ * ‖c‖ ^ N)
    (hlast : ∀ n, N < n → ‖a n‖ * ‖c‖ ^ n < ‖a N‖ * ‖c‖ ^ N)
    (S : Finset C7) (hS : ∀ x ∈ S, ‖x‖ ≤ ‖c‖ ∧ StrassmannC.ev a x = 0) : S.card ≤ N :=
  StrassmannC.card_zeros_le_of_radius a hc ha N hmax hlast S hS

end NahmDR.Strassmann
