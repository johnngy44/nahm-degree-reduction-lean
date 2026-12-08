import NahmDR.StrassmannC

/-!
# Zeros on the unit circle: the first and the last largest coefficient

Let `F` be a complete ultrametric normed field and `f(x) = ∑ aₙ xⁿ` with `‖aₙ‖ → 0`. Strassmann's
theorem (`StrassmannC.card_zeros_le`) bounds the zeros in the closed unit disc by the last index
`N` at which `‖aₙ‖` is largest. Here we prove the Newton-polygon refinement for the unit circle:
if `n₀` is the *first* such index, `f` has at most `N - n₀` zeros with `‖x‖ = 1`
(`circle_zeros_le`). The proof is the same division by `x - α` as in `StrassmannC`: when `‖α‖ = 1`
the quotient has the same first index `n₀` and last index `N - 1` (`Peak.divide`).

Two consequences are used in Section 11.28 of "A complete classification of modular Nahm sums of
rank two" (arXiv:2611.12868):

* `card_zeros_le_of_tail`: if no coefficient beyond degree `d` is largest, there are at most `d`
  zeros in the closed unit disc;
* `circle_zeros_full`: if moreover there are `d` zeros on the unit circle, then `‖a_d‖ = ‖a₀‖` and
  `‖aₙ‖ ≤ ‖a₀‖` for every `n` — the Weierstrass-preparation inequalities of Proposition 11.20,
  obtained without a preparation theorem.
-/

open Filter Topology

namespace NahmDR.StrassmannC

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

/-- `‖aₙ‖` is largest first at `n₀` and last at `N`. -/
structure Peak (a : ℕ → F) (n₀ N : ℕ) : Prop where
  le_max : ∀ n, ‖a n‖ ≤ ‖a n₀‖
  first : ∀ n, n < n₀ → ‖a n‖ < ‖a n₀‖
  eq : ‖a N‖ = ‖a n₀‖
  last : ∀ n, N < n → ‖a n‖ < ‖a n₀‖

theorem Peak.le_index {a : ℕ → F} {n₀ N : ℕ} (h : Peak a n₀ N) : n₀ ≤ N := by
  by_contra hlt
  exact (h.first N (not_le.mp hlt)).ne h.eq

/-- **Division at a zero of the unit circle.** The quotient by `x - α`, `‖α‖ = 1`, is largest
first at the same index and last one index earlier. -/
theorem Peak.divide {a : ℕ → F} {α : F} {n₀ N : ℕ} (ha : Null a) (hα : ‖α‖ = 1)
    (h0 : ev a α = 0) (h : Peak a n₀ (N + 1)) : Peak (quot a α) n₀ N := by
  have hα1 : ‖α‖ ≤ 1 := hα.le
  have hrec : ∀ n, a (n + 1) = quot a α n - α * quot a α (n + 1) := fun n => by
    rw [quot_eq ha hα1 n]
    ring
  have h00 : a 0 = -(α * quot a α 0) := by
    rw [mul_quot_zero ha hα1, h0]
    ring
  have hq0 : ‖quot a α 0‖ = ‖a 0‖ := by rw [h00, norm_neg, norm_mul, hα, one_mul]
  have hlt : ∀ n, N + 1 ≤ n → ‖quot a α n‖ < ‖a n₀‖ := fun n hn =>
    norm_quot_lt ha hα1 fun m hm => h.last m (by omega)
  have hle : ∀ n, ‖quot a α n‖ ≤ ‖a n₀‖ := fun n =>
    norm_quot_le hα1 (norm_nonneg _) fun m _ => h.le_max m
  have hNq : ‖quot a α N‖ = ‖a n₀‖ := by
    have h1 : ‖α * quot a α (N + 1)‖ < ‖a (N + 1)‖ := by
      rw [norm_mul, hα, one_mul, h.eq]
      exact hlt (N + 1) le_rfl
    rw [quot_eq ha hα1 N, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne',
      max_eq_left h1.le, h.eq]
  have hfirst : ∀ n, n < n₀ → ‖quot a α n‖ < ‖a n₀‖ := by
    intro n
    induction n with
    | zero =>
      intro hn
      rw [hq0]
      exact h.first 0 hn
    | succ n ih =>
      intro hn
      have h1 : ‖quot a α n‖ < ‖a n₀‖ := ih (by omega)
      have h2 : ‖-a (n + 1)‖ < ‖a n₀‖ := by
        rw [norm_neg]
        exact h.first (n + 1) hn
      have e : α * quot a α (n + 1) = quot a α n + -a (n + 1) := by
        rw [hrec n]
        ring
      have h3 : ‖α * quot a α (n + 1)‖ < ‖a n₀‖ := by
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
      rwa [norm_mul, hα, one_mul] at h3
  have hn₀q : ‖quot a α n₀‖ = ‖a n₀‖ := by
    rcases Nat.eq_zero_or_pos n₀ with hz | hpos
    · rw [hz, hq0]
    · obtain ⟨k, hk⟩ : ∃ k, n₀ = k + 1 := ⟨n₀ - 1, by omega⟩
      have h1 : ‖quot a α k‖ < ‖a n₀‖ := hfirst k (by omega)
      have e : α * quot a α (k + 1) = quot a α k + -a (k + 1) := by
        rw [hrec k]
        ring
      have hne : ‖quot a α k‖ ≠ ‖-a (k + 1)‖ := by
        rw [norm_neg, ← hk]
        exact h1.ne
      have h3 : ‖α * quot a α (k + 1)‖ = ‖a n₀‖ := by
        rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_neg, ← hk,
          max_eq_right h1.le]
      rw [norm_mul, hα, one_mul, ← hk] at h3
      exact h3
  exact ⟨fun n => by rw [hn₀q]; exact hle n, fun n hn => by rw [hn₀q]; exact hfirst n hn,
    by rw [hNq, hn₀q], fun n hn => by rw [hn₀q]; exact hlt n (by omega)⟩

/-- **Zeros on the unit circle.** If `‖aₙ‖` is largest first at `n₀` and last at `N`, then
`∑ aₙ xⁿ` has at most `N - n₀` zeros with `‖x‖ = 1`. -/
theorem circle_zeros_le (N : ℕ) : ∀ (a : ℕ → F) (n₀ : ℕ), Null a → Peak a n₀ N →
    ∀ S : Finset F, (∀ x ∈ S, ‖x‖ = 1 ∧ ev a x = 0) → n₀ + S.card ≤ N := by
  classical
  induction N with
  | zero =>
    intro a n₀ ha hP S hS
    have hn₀ : n₀ = 0 := Nat.le_zero.mp hP.le_index
    have hS0 : S.card = 0 := by
      rw [Finset.card_eq_zero]
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      refine ev_ne_zero ha (fun n hn => ?_) (hS x hx).1.le (hS x hx).2
      have h1 := hP.last n hn
      rwa [hn₀] at h1
    omega
  | succ N ih =>
    intro a n₀ ha hP S hS
    rcases S.eq_empty_or_nonempty with hS0 | ⟨α, hαS⟩
    · have h1 := hP.le_index
      have h2 : S.card = 0 := by rw [hS0, Finset.card_empty]
      omega
    obtain ⟨hα, h0⟩ := hS α hαS
    have hcard := ih (quot a α) n₀ (null_quot ha hα.le) (hP.divide ha hα h0) (S.erase α)
      fun x hx => by
        obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
        obtain ⟨hx1, hx0⟩ := hS x hxS
        refine ⟨hx1, ?_⟩
        rw [ev_eq_mul ha hα.le h0 hx1.le] at hx0
        exact (mul_eq_zero.mp hx0).resolve_left (sub_ne_zero.mpr hne)
    have hc := Finset.card_erase_add_one hαS
    omega

/-- If no coefficient beyond degree `d` is largest, the first and the last largest coefficient
exist and the last one has index at most `d`. -/
theorem peak_of_tail {a : ℕ → F} (d : ℕ)
    (ht : ∀ n, d < n → ∃ j, j ≤ d ∧ ‖a n‖ < ‖a j‖) : ∃ n₀ N, N ≤ d ∧ Peak a n₀ N := by
  classical
  obtain ⟨j₁, hj₁m, hj₁⟩ :=
    (Finset.range (d + 1)).exists_max_image (fun n => ‖a n‖) ⟨0, by simp⟩
  have hj₁d : j₁ ≤ d := by
    have := Finset.mem_range.mp hj₁m
    omega
  have hmax : ∀ n, ‖a n‖ ≤ ‖a j₁‖ := by
    intro n
    rcases le_or_gt n d with hn | hn
    · exact hj₁ n (Finset.mem_range.mpr (by omega))
    · obtain ⟨j, hj, hlt⟩ := ht n hn
      exact hlt.le.trans (hj₁ j (Finset.mem_range.mpr (by omega)))
  have hex : ∃ n, ‖a n‖ = ‖a j₁‖ := ⟨j₁, rfl⟩
  have hn₀ : ‖a (Nat.find hex)‖ = ‖a j₁‖ := Nat.find_spec hex
  have hN : ‖a (Nat.findGreatest (fun n => ‖a n‖ = ‖a j₁‖) d)‖ = ‖a j₁‖ :=
    Nat.findGreatest_spec (P := fun n => ‖a n‖ = ‖a j₁‖) hj₁d rfl
  refine ⟨Nat.find hex, Nat.findGreatest (fun n => ‖a n‖ = ‖a j₁‖) d, Nat.findGreatest_le d,
    fun n => ?_, fun n hn => ?_, ?_, fun n hn => ?_⟩
  · rw [hn₀]
    exact hmax n
  · rw [hn₀]
    exact lt_of_le_of_ne (hmax n) (Nat.find_min hex hn)
  · rw [hN, hn₀]
  · rw [hn₀]
    rcases le_or_gt n d with hnd | hnd
    · exact lt_of_le_of_ne (hmax n) (Nat.findGreatest_is_greatest hn hnd)
    · obtain ⟨j, -, hlt⟩ := ht n hnd
      exact hlt.trans_le (hmax j)

/-- **Strassmann with a tail bound.** If every coefficient beyond degree `d` is strictly smaller
than some coefficient of degree at most `d`, there are at most `d` zeros in the closed unit disc. -/
theorem card_zeros_le_of_tail {a : ℕ → F} (ha : Null a) (d : ℕ)
    (ht : ∀ n, d < n → ∃ j, j ≤ d ∧ ‖a n‖ < ‖a j‖) (S : Finset F)
    (hS : ∀ x ∈ S, ‖x‖ ≤ 1 ∧ ev a x = 0) : S.card ≤ d := by
  obtain ⟨n₀, N, hNd, hP⟩ := peak_of_tail d ht
  exact (card_zeros_le N a ha (fun n => by rw [hP.eq]; exact hP.le_max n)
    (fun n hn => by rw [hP.eq]; exact hP.last n hn) S hS).trans hNd

/-- **The full circle.** If every coefficient beyond degree `d` is strictly smaller than some
coefficient of degree at most `d`, and `d` zeros lie on the unit circle, then `‖a_d‖ = ‖a₀‖` and
no coefficient exceeds `‖a₀‖`. -/
theorem circle_zeros_full {a : ℕ → F} (ha : Null a) (d : ℕ)
    (ht : ∀ n, d < n → ∃ j, j ≤ d ∧ ‖a n‖ < ‖a j‖) (S : Finset F)
    (hS : ∀ x ∈ S, ‖x‖ = 1 ∧ ev a x = 0) (hd : d ≤ S.card) :
    ‖a d‖ = ‖a 0‖ ∧ ∀ n, ‖a n‖ ≤ ‖a 0‖ := by
  obtain ⟨n₀, N, hNd, hP⟩ := peak_of_tail d ht
  have h := circle_zeros_le N a n₀ ha hP S hS
  have hn₀ : n₀ = 0 := by omega
  have hN : N = d := by omega
  rw [hn₀, hN] at hP
  exact ⟨hP.eq, hP.le_max⟩

end NahmDR.StrassmannC
