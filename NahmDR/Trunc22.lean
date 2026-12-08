import NahmDR.Deriv7
import NahmDR.UProd

/-!
# Substitution to first order

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 22.4 and
22.5: the normal census expands the equations of the shift chart to first order around an exact
family. The transverse coordinate and the normal coordinates are small, and everything of second
order in them is discarded.

This file does the discarding. Fix a list `L` of variables, an integral point `w` of `ℂ₇` and a
bound `ε ≤ 1` with `‖w i‖ ≤ ε` for `i ∈ L`.

* `truncL L p` keeps the terms of `p` of degree at most one in the variables of `L`. If `p` has
  `7`-integral coefficients, `‖p(w) - (truncL L p)(w)‖ ≤ ε²` (`norm_trunc_le`).
* A polynomial is carried as a pair `(p₀, p₁)`: its part of order `0` and its part of order `1`
  in the variables of `L`. `substVarJ i s₀ s₁ (p₀, p₁)` substitutes `s₀ + s₁` for the variable
  `i` by Horner's rule on pairs: the product of two parts of order `1` is never formed.
  `substAllJ L S p` does this along a list `S` of substitutions, each polynomial `s` being
  split into its parts `partL L 0 s`, `partL L 1 s`; it also returns a flag saying that all
  intermediate pairs were `7`-integral with second component of positive order. If the flag is
  `true`, the value of the pair at `w` (the sum of the two values) is within `ε²` of the value
  of the exact chain `substAll S p` of `UnivDefs.lean` (`approx_substAllJ`). The exact chain is
  never computed.
* `subs0 L S` keeps the parts of order `0` of the substitutions; the two points
  `applyAll w S` and `applyAll w (subs0 L S)` differ by at most `ε` (`norm_applyAll_sub_le`).
* `approx_mul`: products of numbers known up to `ε²`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Deriv7 NahmDR.FlatExtra

namespace NahmDR.Trunc22

/-- The degree of a monomial in the variables of the list `L`. -/
def sdegL (L : List ℕ) (m : Mon) : ℕ := (L.map fun i => m.getD i 0).sum

/-- The terms of degree at most one in the variables of `L`. -/
def truncL (L : List ℕ) (p : QPoly) : QPoly := p.filter fun t => decide (sdegL L t.1 ≤ 1)

/-- The other terms. -/
def restL (L : List ℕ) (p : QPoly) : QPoly := p.filter fun t => !decide (sdegL L t.1 ≤ 1)

/-- The terms of degree exactly `k` in the variables of `L`. -/
def partL (L : List ℕ) (k : ℕ) (p : QPoly) : QPoly := p.filter fun t => decide (sdegL L t.1 = k)

/-- Every term has positive degree in the variables of `L`. -/
def smallL (L : List ℕ) (p : QPoly) : Bool := p.all fun t => decide (1 ≤ sdegL L t.1)

/-- Horner's rule on pairs (order `0`, order `1`): `g + (s₀ + s₁) r`, without the product of the
two parts of order `1`. -/
def hornerJ (s0 s1 : QPoly) : List (QPoly × QPoly) → QPoly × QPoly
  | [] => ([], [])
  | g :: gs =>
    let r := hornerJ s0 s1 gs
    (add g.1 (mul s0 r.1), add g.2 (add (mul s0 r.2) (mul s1 r.1)))

/-- The coefficients of the powers of the variable `i` in a pair. -/
def groupsJ (i : ℕ) (p : QPoly × QPoly) : List (QPoly × QPoly) :=
  (List.range (max (maxExp i p.1) (maxExp i p.2) + 1)).map fun k =>
    (groupAt i k p.1, groupAt i k p.2)

/-- Substitute `s₀ + s₁` for the variable `i` in a pair. -/
def substVarJ (i : ℕ) (s0 s1 : QPoly) (p : QPoly × QPoly) : QPoly × QPoly :=
  hornerJ s0 s1 (groupsJ i p)

/-- A pair with `7`-integral coefficients whose second component has positive order. -/
def pairOK (L : List ℕ) (p : QPoly × QPoly) : Bool := intOK p.1 && intOK p.2 && smallL L p.2

/-- The chain of substitutions on pairs. The flag says that all intermediate pairs are
`pairOK`. -/
def substAllJ (L : List ℕ) : List (ℕ × QPoly) → QPoly × QPoly → (QPoly × QPoly) × Bool
  | [], p => (p, true)
  | (i, s) :: S, p =>
    let q := substVarJ i (partL L 0 s) (partL L 1 s) p
    let r := substAllJ L S q
    (r.1, pairOK L q && r.2)

/-- The substitutions of order `0`. -/
def subs0 (L : List ℕ) (S : List (ℕ × QPoly)) : List (ℕ × QPoly) :=
  S.map fun is => (is.1, partL L 0 is.2)

/-! ## Splitting -/

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem eval_trunc_add (v : ℕ → R) (L : List ℕ) :
    ∀ p : QPoly, eval v p = eval v (truncL L p) + eval v (restL L p)
  | [] => by simp [truncL, restL]
  | (m, c) :: p => by
    have ih := eval_trunc_add v L p
    by_cases h : sdegL L m ≤ 1
    · have e1 : truncL L ((m, c) :: p) = (m, c) :: truncL L p := by simp [truncL, h]
      have e2 : restL L ((m, c) :: p) = restL L p := by simp [restL, h]
      rw [e1, e2, eval_cons, eval_cons, ih]
      ring
    · have e1 : truncL L ((m, c) :: p) = truncL L p := by simp [truncL, h]
      have e2 : restL L ((m, c) :: p) = (m, c) :: restL L p := by simp [restL, h]
      rw [e1, e2, eval_cons, eval_cons, ih]
      ring

theorem eval_trunc_parts (v : ℕ → R) (L : List ℕ) :
    ∀ p : QPoly, eval v (truncL L p) = eval v (partL L 0 p) + eval v (partL L 1 p)
  | [] => by simp [truncL, partL]
  | (m, c) :: p => by
    have ih := eval_trunc_parts v L p
    by_cases h0 : sdegL L m = 0
    · have e1 : truncL L ((m, c) :: p) = (m, c) :: truncL L p := by simp [truncL, h0]
      have e2 : partL L 0 ((m, c) :: p) = (m, c) :: partL L 0 p := by simp [partL, h0]
      have e3 : partL L 1 ((m, c) :: p) = partL L 1 p := by simp [partL, h0]
      rw [e1, e2, e3, eval_cons, eval_cons, ih]
      ring
    · by_cases h1 : sdegL L m = 1
      · have e1 : truncL L ((m, c) :: p) = (m, c) :: truncL L p := by simp [truncL, h1]
        have e2 : partL L 0 ((m, c) :: p) = partL L 0 p := by simp [partL, h1]
        have e3 : partL L 1 ((m, c) :: p) = (m, c) :: partL L 1 p := by simp [partL, h1]
        rw [e1, e2, e3, eval_cons, eval_cons, ih]
        ring
      · have h2 : ¬ sdegL L m ≤ 1 := by omega
        have e1 : truncL L ((m, c) :: p) = truncL L p := by simp [truncL, h2]
        have e2 : partL L 0 ((m, c) :: p) = partL L 0 p := by simp [partL, h0]
        have e3 : partL L 1 ((m, c) :: p) = partL L 1 p := by simp [partL, h1]
        rw [e1, e2, e3, ih]

/-- Horner's rule on the coefficients of the powers of `xᵢ`, with any number `N` of
coefficients beyond the degree. -/
theorem hval_groups (v : ℕ → R) (i : ℕ) (x : R) (p : QPoly) (N : ℕ) (hN : maxExp i p < N) :
    TData.hval x ((List.range N).map fun k => eval v (groupAt i k p)) =
      eval (Function.update v i x) p := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  rw [hval_map_range]
  simp only [eval_groupAt]
  rw [eval_eq_sum (Function.update v i x) p]
  simp only [evalMon_update]
  have e : (p.map fun t => algebraMap ℚ R t.2 * (x ^ t.1.getD i 0 *
      evalMon v (t.1.set i 0))) = (p.map fun t => x ^ t.1.getD i 0 *
      (algebraMap ℚ R t.2 * evalMon v (t.1.set i 0))) := by
    refine List.map_congr_left fun t _ => ?_
    ring
  rw [e, sum_filter_split (fun t => t.1.getD i 0)
    (fun t => algebraMap ℚ R t.2 * evalMon v (t.1.set i 0)) x K p
    (fun a ha => Nat.le_of_lt_succ (lt_of_le_of_lt (le_maxExp i p a ha) hN))]

theorem hval_groupsJ1 (v : ℕ → R) (i : ℕ) (x : R) (p : QPoly × QPoly) :
    TData.hval x ((groupsJ i p).map fun g => eval v g.1) = eval (Function.update v i x) p.1 := by
  have e : ((groupsJ i p).map fun g => eval v g.1) =
      (List.range (max (maxExp i p.1) (maxExp i p.2) + 1)).map fun k =>
        eval v (groupAt i k p.1) := by
    unfold groupsJ
    rw [List.map_map]
    first
      | done
      | rfl
  rw [e]
  exact hval_groups v i x p.1 _ (Nat.lt_succ_of_le (le_max_left _ _))

theorem hval_groupsJ2 (v : ℕ → R) (i : ℕ) (x : R) (p : QPoly × QPoly) :
    TData.hval x ((groupsJ i p).map fun g => eval v g.2) = eval (Function.update v i x) p.2 := by
  have e : ((groupsJ i p).map fun g => eval v g.2) =
      (List.range (max (maxExp i p.1) (maxExp i p.2) + 1)).map fun k =>
        eval v (groupAt i k p.2) := by
    unfold groupsJ
    rw [List.map_map]
    first
      | done
      | rfl
  rw [e]
  exact hval_groups v i x p.2 _ (Nat.lt_succ_of_le (le_max_right _ _))

end Alg

/-! ## Bounds -/

theorem sdegL_cons (i : ℕ) (L : List ℕ) (m : Mon) :
    sdegL (i :: L) m = m.getD i 0 + sdegL L m := by
  unfold sdegL
  rw [List.map_cons, List.sum_cons]

theorem sdegL_set {i : ℕ} {L : List ℕ} (hi : i ∉ L) (m : Mon) :
    sdegL L (m.set i 0) = sdegL L m := by
  unfold sdegL
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hki : k ≠ i := by
    intro h
    rw [h] at hk
    exact hi hk
  exact getD_set_ne m i k 0 hki

/-- A monomial at an integral point whose coordinates in `L` are at most `ε`. -/
theorem norm_evalMon_le_sdeg {w : ℕ → C7} {ε : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) :
    ∀ L : List ℕ, L.Nodup → (∀ i ∈ L, ‖w i‖ ≤ ε) → ∀ m : Mon,
      ‖evalMon w m‖ ≤ ε ^ sdegL L m
  | [], _, _, m => by
    have e : sdegL [] m = 0 := rfl
    rw [e, pow_zero]
    exact norm_evalMonAux_le_one hw m 0
  | i :: L, hnd, hL, m => by
    have hi : i ∉ L := (List.nodup_cons.mp hnd).1
    have ih := norm_evalMon_le_sdeg hw hε0 L (List.nodup_cons.mp hnd).2
      (fun k hk => hL k (List.mem_cons_of_mem _ hk)) (m.set i 0)
    rw [sdegL_set hi m] at ih
    have hwi : ‖w i‖ ≤ ε := hL i (List.mem_cons.mpr (Or.inl rfl))
    rw [evalMon_extract w m i, norm_mul, norm_pow, sdegL_cons, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwi _) ih (norm_nonneg _)
      (pow_nonneg hε0 _)

/-- **Discarding the terms of second order** changes the value by at most `ε²`. -/
theorem norm_trunc_le {w : ℕ → C7} {ε : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {L : List ℕ} (hnd : L.Nodup) (hL : ∀ i ∈ L, ‖w i‖ ≤ ε) (p : QPoly)
    (hp : intOK p = true) : ‖eval w p - eval w (truncL L p)‖ ≤ ε ^ 2 := by
  have e : eval w p - eval w (truncL L p) = eval w (restL L p) := by
    have h := eval_trunc_add w L p
    rw [h]
    ring
  rw [e]
  refine Top5.norm_eval_le_of_terms (sq_nonneg ε) _ fun t ht => ?_
  have ht' : t ∈ p ∧ (!decide (sdegL L t.1 ≤ 1)) = true := List.mem_filter.mp ht
  have h1 : decide (¬ 7 ∣ t.2.den) = true := List.all_eq_true.mp hp t ht'.1
  have hc := UTop.norm_coeff_le (of_decide_eq_true h1)
  have hdeg : 2 ≤ sdegL L t.1 := by
    by_contra hlt
    have hle : sdegL L t.1 ≤ 1 := by omega
    have h := ht'.2
    rw [decide_eq_true hle] at h
    exact absurd h (by decide)
  have hm : ‖evalMon w t.1‖ ≤ ε ^ 2 :=
    (norm_evalMon_le_sdeg hw hε0 L hnd hL t.1).trans (pow_le_pow_of_le_one hε0 hε1 hdeg)
  calc ‖algebraMap ℚ C7 t.2‖ * ‖evalMon w t.1‖ ≤ 1 * ε ^ 2 :=
        mul_le_mul hc hm (norm_nonneg _) zero_le_one
    _ = ε ^ 2 := one_mul _

/-- The point after a chain of substitutions by `7`-integral polynomials is integral. -/
theorem norm_applyAll_le {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) :
    ∀ S : List (ℕ × QPoly), (∀ is ∈ S, intOK is.2 = true) → ∀ k, ‖applyAll w S k‖ ≤ 1
  | [], _, k => hw k
  | (i, s) :: S, h, k => by
    rw [applyAll]
    by_cases hk : k = i
    · rw [hk, Function.update_self]
      exact norm_eval_int hw s (h (i, s) (List.mem_cons.mpr (Or.inl rfl)))
    · rw [Function.update_of_ne hk]
      exact norm_applyAll_le hw S (fun is his => h is (List.mem_cons_of_mem _ his)) k

/-! ## Structural facts -/

theorem intOK_filter (f : Mon × ℚ → Bool) (p : QPoly) (hp : intOK p = true) :
    intOK (p.filter f) = true := by
  unfold intOK
  rw [List.all_eq_true]
  intro t ht
  exact List.all_eq_true.mp hp t (List.mem_filter.mp ht).1

theorem intOK_partL (L : List ℕ) (k : ℕ) (p : QPoly) (hp : intOK p = true) :
    intOK (partL L k p) = true := by
  unfold partL
  exact intOK_filter _ p hp

theorem smallL_partL (L : List ℕ) (p : QPoly) : smallL L (partL L 1 p) = true := by
  unfold smallL partL
  rw [List.all_eq_true]
  intro t ht
  have h1 : sdegL L t.1 = 1 := of_decide_eq_true (List.mem_filter.mp ht).2
  exact decide_eq_true (le_of_eq h1.symm)

theorem mem_groupAt {i k : ℕ} {p : QPoly} {t : Mon × ℚ} (ht : t ∈ groupAt i k p) :
    ∃ t' ∈ p, t = (t'.1.set i 0, t'.2) := by
  unfold groupAt at ht
  obtain ⟨t', ht', e⟩ := List.mem_map.mp ht
  exact ⟨t', (List.mem_filter.mp ht').1, e.symm⟩

theorem intOK_groupAt (i k : ℕ) (p : QPoly) (hp : intOK p = true) :
    intOK (groupAt i k p) = true := by
  unfold intOK
  rw [List.all_eq_true]
  intro t ht
  obtain ⟨t', ht', e⟩ := mem_groupAt ht
  have h : decide (¬ 7 ∣ t'.2.den) = true := List.all_eq_true.mp hp t' ht'
  rw [e]
  exact h

theorem smallL_groupAt {L : List ℕ} {i : ℕ} (hi : i ∉ L) (k : ℕ) (p : QPoly)
    (hp : smallL L p = true) : smallL L (groupAt i k p) = true := by
  unfold smallL
  rw [List.all_eq_true]
  intro t ht
  obtain ⟨t', ht', e⟩ := mem_groupAt ht
  have h : decide (1 ≤ sdegL L t'.1) = true := List.all_eq_true.mp hp t' ht'
  rw [e]
  show decide (1 ≤ sdegL L (t'.1.set i 0)) = true
  rw [sdegL_set hi]
  exact h

/-- A `7`-integral polynomial all of whose terms have positive order is at most `ε`. -/
theorem norm_small_le {w : ℕ → C7} {ε : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {L : List ℕ} (hnd : L.Nodup) (hL : ∀ i ∈ L, ‖w i‖ ≤ ε) (p : QPoly)
    (hp : intOK p = true) (hs : smallL L p = true) : ‖eval w p‖ ≤ ε := by
  refine Top5.norm_eval_le_of_terms hε0 p fun t ht => ?_
  have h1 : decide (¬ 7 ∣ t.2.den) = true := List.all_eq_true.mp hp t ht
  have hc := UTop.norm_coeff_le (of_decide_eq_true h1)
  have h2 : decide (1 ≤ sdegL L t.1) = true := List.all_eq_true.mp hs t ht
  have hdeg : 1 ≤ sdegL L t.1 := of_decide_eq_true h2
  have hm : ‖evalMon w t.1‖ ≤ ε :=
    (norm_evalMon_le_sdeg hw hε0 L hnd hL t.1).trans
      ((pow_le_pow_of_le_one hε0 hε1 hdeg).trans (le_of_eq (pow_one ε)))
  calc ‖algebraMap ℚ C7 t.2‖ * ‖evalMon w t.1‖ ≤ 1 * ε :=
        mul_le_mul hc hm (norm_nonneg _) zero_le_one
    _ = ε := one_mul _

/-- The parts of order `0` and `1` of a `7`-integral polynomial. -/
theorem split_bounds {w : ℕ → C7} {ε : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {L : List ℕ} (hnd : L.Nodup) (hL : ∀ i ∈ L, ‖w i‖ ≤ ε) (s : QPoly)
    (hs : intOK s = true) :
    ‖eval w s - (eval w (partL L 0 s) + eval w (partL L 1 s))‖ ≤ ε ^ 2 ∧
      ‖eval w (partL L 0 s)‖ ≤ 1 ∧ ‖eval w (partL L 1 s)‖ ≤ ε := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← eval_trunc_parts]
    exact norm_trunc_le hw hε0 hε1 hnd hL s hs
  · exact norm_eval_int hw _ (intOK_partL L 0 s hs)
  · exact norm_small_le hw hε0 hε1 hnd hL _ (intOK_partL L 1 s hs) (smallL_partL L s)

/-! ## Horner's rule on pairs -/

/-- One step: `a + x A` and `b + x B` are replaced by `a + x₀ r₁` and `b + x₀ r₂ + x₁ r₁`. -/
theorem jet_step {x x0 x1 a b r1 r2 A B : C7} {ε : ℝ} (hε1 : ε ≤ 1)
    (hx : ‖x‖ ≤ 1) (hx0 : ‖x0‖ ≤ 1) (hx1 : ‖x1‖ ≤ ε) (hxs : ‖x - (x0 + x1)‖ ≤ ε ^ 2)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ ε) (hr1 : ‖r1‖ ≤ 1) (hr2 : ‖r2‖ ≤ ε)
    (hr : ‖r1 + r2 - (A + B)‖ ≤ ε ^ 2) :
    ‖a + x0 * r1‖ ≤ 1 ∧ ‖b + (x0 * r2 + x1 * r1)‖ ≤ ε ∧
      ‖a + x0 * r1 + (b + (x0 * r2 + x1 * r1)) - (a + x * A + (b + x * B))‖ ≤ ε ^ 2 := by
  have hε0 : 0 ≤ ε := (norm_nonneg x1).trans hx1
  have m1 : ‖x0 * r1‖ ≤ 1 := by
    rw [norm_mul]
    calc ‖x0‖ * ‖r1‖ ≤ 1 * 1 := mul_le_mul hx0 hr1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have m2 : ‖x0 * r2‖ ≤ ε := by
    rw [norm_mul]
    calc ‖x0‖ * ‖r2‖ ≤ 1 * ε := mul_le_mul hx0 hr2 (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε
  have m3 : ‖x1 * r1‖ ≤ ε := by
    rw [norm_mul]
    calc ‖x1‖ * ‖r1‖ ≤ ε * 1 := mul_le_mul hx1 hr1 (norm_nonneg _) hε0
      _ = ε := mul_one ε
  have m4 : ‖r1 + r2‖ ≤ 1 := nle_add hr1 (hr2.trans hε1)
  refine ⟨nle_add ha m1, nle_add hb (nle_add m2 m3), ?_⟩
  have e : a + x0 * r1 + (b + (x0 * r2 + x1 * r1)) - (a + x * A + (b + x * B)) =
      (-(x - (x0 + x1)) * (r1 + r2) + x * (r1 + r2 - (A + B))) + -(x1 * r2) := by ring
  rw [e]
  refine nle_add (nle_add ?_ ?_) ?_
  · rw [norm_mul, norm_neg]
    calc ‖x - (x0 + x1)‖ * ‖r1 + r2‖ ≤ ε ^ 2 * 1 :=
          mul_le_mul hxs m4 (norm_nonneg _) (sq_nonneg ε)
      _ = ε ^ 2 := mul_one _
  · rw [norm_mul]
    calc ‖x‖ * ‖r1 + r2 - (A + B)‖ ≤ 1 * ε ^ 2 :=
          mul_le_mul hx hr (norm_nonneg _) zero_le_one
      _ = ε ^ 2 := one_mul _
  · rw [norm_neg, norm_mul]
    calc ‖x1‖ * ‖r2‖ ≤ ε * ε := mul_le_mul hx1 hr2 (norm_nonneg _) hε0
      _ = ε ^ 2 := (sq ε).symm

section Chain

variable {w : ℕ → C7} {ε : ℝ} {L : List ℕ}

/-- **Horner's rule on pairs.** The first component of the result is integral, the second one
is at most `ε`, and their sum is within `ε²` of the two exact Horner sums. -/
theorem approx_hornerJ (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {x : C7} (s0 s1 : QPoly)
    (hx : ‖x‖ ≤ 1) (hx0 : ‖eval w s0‖ ≤ 1) (hx1 : ‖eval w s1‖ ≤ ε)
    (hxs : ‖x - (eval w s0 + eval w s1)‖ ≤ ε ^ 2) :
    ∀ gs : List (QPoly × QPoly), (∀ g ∈ gs, ‖eval w g.1‖ ≤ 1 ∧ ‖eval w g.2‖ ≤ ε) →
      ‖eval w (hornerJ s0 s1 gs).1‖ ≤ 1 ∧ ‖eval w (hornerJ s0 s1 gs).2‖ ≤ ε ∧
        ‖eval w (hornerJ s0 s1 gs).1 + eval w (hornerJ s0 s1 gs).2 -
          (TData.hval x (gs.map fun g => eval w g.1) +
            TData.hval x (gs.map fun g => eval w g.2))‖ ≤ ε ^ 2
  | [], _ => by
    have e1 : (hornerJ s0 s1 []).1 = [] := rfl
    have e2 : (hornerJ s0 s1 []).2 = [] := rfl
    have e3 : TData.hval x (([] : List (QPoly × QPoly)).map fun g => eval w g.1) = 0 := rfl
    have e4 : TData.hval x (([] : List (QPoly × QPoly)).map fun g => eval w g.2) = 0 := rfl
    rw [e1, e2, e3, e4, eval_nil, add_zero, sub_zero, norm_zero]
    exact ⟨zero_le_one, hε0, sq_nonneg ε⟩
  | g :: gs, h => by
    obtain ⟨i1, i2, i3⟩ := approx_hornerJ hε0 hε1 s0 s1 hx hx0 hx1 hxs gs
      (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨ha, hb⟩ := h g (List.mem_cons.mpr (Or.inl rfl))
    have e1 : (hornerJ s0 s1 (g :: gs)).1 = add g.1 (mul s0 (hornerJ s0 s1 gs).1) := rfl
    have e2 : (hornerJ s0 s1 (g :: gs)).2 =
        add g.2 (add (mul s0 (hornerJ s0 s1 gs).2) (mul s1 (hornerJ s0 s1 gs).1)) := rfl
    have e3 : TData.hval x ((g :: gs).map fun g => eval w g.1) =
        eval w g.1 + x * TData.hval x (gs.map fun g => eval w g.1) := rfl
    have e4 : TData.hval x ((g :: gs).map fun g => eval w g.2) =
        eval w g.2 + x * TData.hval x (gs.map fun g => eval w g.2) := rfl
    have f1 : eval w (add g.1 (mul s0 (hornerJ s0 s1 gs).1)) =
        eval w g.1 + eval w s0 * eval w (hornerJ s0 s1 gs).1 := by
      rw [eval_add, eval_mul]
    have f2 : eval w (add g.2 (add (mul s0 (hornerJ s0 s1 gs).2)
        (mul s1 (hornerJ s0 s1 gs).1))) =
        eval w g.2 + (eval w s0 * eval w (hornerJ s0 s1 gs).2 +
          eval w s1 * eval w (hornerJ s0 s1 gs).1) := by
      rw [eval_add, eval_add, eval_mul, eval_mul]
    rw [e1, e2, e3, e4, f1, f2]
    exact jet_step hε1 hx hx0 hx1 hxs ha hb i1 i2 i3

/-- **Substitution of one variable in a pair.** -/
theorem approx_substVarJ (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hnd : L.Nodup)
    (hL : ∀ i ∈ L, ‖w i‖ ≤ ε) {i : ℕ} (hi : i ∉ L) (s : QPoly) (hs : intOK s = true)
    (p : QPoly × QPoly) (hp : pairOK L p = true) :
    ‖eval w (substVarJ i (partL L 0 s) (partL L 1 s) p).1 +
        eval w (substVarJ i (partL L 0 s) (partL L 1 s) p).2 -
      (eval w (substVar i s p.1) + eval w (substVar i s p.2))‖ ≤ ε ^ 2 := by
  obtain ⟨hxs, hx0, hx1⟩ := split_bounds hw hε0 hε1 hnd hL s hs
  have hx : ‖eval w s‖ ≤ 1 := norm_eval_int hw s hs
  have hp' : ((intOK p.1 && intOK p.2) && smallL L p.2) = true := hp
  rw [Bool.and_eq_true, Bool.and_eq_true] at hp'
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp'
  have hg : ∀ g ∈ groupsJ i p, ‖eval w g.1‖ ≤ 1 ∧ ‖eval w g.2‖ ≤ ε := by
    intro g hg
    unfold groupsJ at hg
    obtain ⟨k, _, e⟩ := List.mem_map.mp hg
    rw [← e]
    exact ⟨norm_eval_int hw (groupAt i k p.1) (intOK_groupAt i k p.1 hp1),
      norm_small_le hw hε0 hε1 hnd hL (groupAt i k p.2) (intOK_groupAt i k p.2 hp2)
        (smallL_groupAt hi k p.2 hp3)⟩
  have h := (approx_hornerJ hε0 hε1 (partL L 0 s) (partL L 1 s) hx hx0 hx1 hxs
    (groupsJ i p) hg).2.2
  rw [hval_groupsJ1 w i (eval w s) p, hval_groupsJ2 w i (eval w s) p] at h
  rw [eval_substVar, eval_substVar]
  exact h

end Chain

/-- **A chain of substitutions on pairs.** The variables of `[lo, n)` are replaced by
`7`-integral polynomials in the other variables, the small variables are outside `[lo, n)`, and
the flag is `true`. Then the value of the resulting pair (the sum of the two values) differs from
the value of the exact chain by at most `ε²`. -/
theorem approx_substAllJ {w : ℕ → C7} {ε : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {L : List ℕ} (hnd : L.Nodup) (hL : ∀ i ∈ L, ‖w i‖ ≤ ε) {lo n : ℕ}
    (hout : ∀ i ∈ L, i < lo ∨ n ≤ i) :
    ∀ (S : List (ℕ × QPoly)) (p : QPoly × QPoly),
      (∀ is ∈ S, ((lo ≤ is.1 ∧ is.1 < n) ∧
        ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0) ∧ intOK is.2 = true) →
      pairOK L p = true → (substAllJ L S p).2 = true →
      ‖eval w (substAllJ L S p).1.1 + eval w (substAllJ L S p).1.2 -
        (eval w (substAll S p.1) + eval w (substAll S p.2))‖ ≤ ε ^ 2
  | [], p, _, _, _ => by
    have e : eval w (substAllJ L [] p).1.1 + eval w (substAllJ L [] p).1.2 -
        (eval w (substAll [] p.1) + eval w (substAll [] p.2)) = 0 := sub_self _
    rw [e, norm_zero]
    exact sq_nonneg ε
  | (i, s) :: S, p, h, hp, hflag => by
    have hS : ∀ is ∈ S, ((lo ≤ is.1 ∧ is.1 < n) ∧
        ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0) ∧ intOK is.2 = true :=
      fun is his => h is (List.mem_cons_of_mem _ his)
    have hS' : ∀ is ∈ S, (lo ≤ is.1 ∧ is.1 < n) ∧
        ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0 := fun is his => (hS is his).1
    have hsi : intOK s = true := (h (i, s) (List.mem_cons.mpr (Or.inl rfl))).2
    have hi1 : lo ≤ i := (h (i, s) (List.mem_cons.mpr (Or.inl rfl))).1.1.1
    have hi2 : i < n := (h (i, s) (List.mem_cons.mpr (Or.inl rfl))).1.1.2
    have hiL : i ∉ L := by
      intro hmem
      rcases hout i hmem with h1 | h1
      · omega
      · omega
    obtain ⟨q, hq⟩ : ∃ q : QPoly × QPoly, q = substVarJ i (partL L 0 s) (partL L 1 s) p :=
      ⟨_, rfl⟩
    have eA : (substAllJ L ((i, s) :: S) p).1 = (substAllJ L S q).1 := by
      rw [hq]
      rfl
    have eB1 : substAll ((i, s) :: S) p.1 = substAll S (substVar i s p.1) := rfl
    have eB2 : substAll ((i, s) :: S) p.2 = substAll S (substVar i s p.2) := rfl
    have hflag2 : (pairOK L q && (substAllJ L S q).2) = true := by
      rw [hq]
      exact hflag
    rw [Bool.and_eq_true] at hflag2
    obtain ⟨hq2, hrest⟩ := hflag2
    have ih := approx_substAllJ hw hε0 hε1 hnd hL hout S q hS hq2 hrest
    -- the point after the remaining substitutions
    obtain ⟨w2, hw2⟩ : ∃ w2 : ℕ → C7, w2 = applyAll w S := ⟨_, rfl⟩
    have hw2le : ∀ k, ‖w2 k‖ ≤ 1 := by
      intro k
      rw [hw2]
      exact norm_applyAll_le hw S (fun is his => (hS is his).2) k
    have hw2L : ∀ k ∈ L, ‖w2 k‖ ≤ ε := by
      intro k hk
      rw [hw2, UProd.applyAll_of_out w S (fun is his => (hS' is his).1) k (hout k hk)]
      exact hL k hk
    have tr : ‖eval w2 q.1 + eval w2 q.2 -
        (eval w2 (substVar i s p.1) + eval w2 (substVar i s p.2))‖ ≤ ε ^ 2 := by
      rw [hq]
      exact approx_substVarJ hw2le hε0 hε1 hnd hw2L hiL s hsi p hp
    have e1 : eval w (substAll S q.1) = eval w2 q.1 := by
      rw [hw2]
      exact UProd.eval_substAll' w S _ hS'
    have e1' : eval w (substAll S q.2) = eval w2 q.2 := by
      rw [hw2]
      exact UProd.eval_substAll' w S _ hS'
    have e2 : eval w (substAll S (substVar i s p.1)) = eval w2 (substVar i s p.1) := by
      rw [hw2]
      exact UProd.eval_substAll' w S _ hS'
    have e2' : eval w (substAll S (substVar i s p.2)) = eval w2 (substVar i s p.2) := by
      rw [hw2]
      exact UProd.eval_substAll' w S _ hS'
    rw [e1, e1'] at ih
    rw [eA, eB1, eB2, e2, e2']
    have e3 : eval w (substAllJ L S q).1.1 + eval w (substAllJ L S q).1.2 -
        (eval w2 (substVar i s p.1) + eval w2 (substVar i s p.2)) =
        (eval w (substAllJ L S q).1.1 + eval w (substAllJ L S q).1.2 -
          (eval w2 q.1 + eval w2 q.2)) +
        (eval w2 q.1 + eval w2 q.2 -
          (eval w2 (substVar i s p.1) + eval w2 (substVar i s p.2))) := by ring
    rw [e3]
    exact nle_add ih tr

/-! ## The chain of order `0` -/

theorem subs0_facts {L : List ℕ} {lo n : ℕ} {S : List (ℕ × QPoly)}
    (h : ∀ is ∈ S, (lo ≤ is.1 ∧ is.1 < n) ∧
      ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0) :
    ∀ is ∈ subs0 L S, (lo ≤ is.1 ∧ is.1 < n) ∧
      ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0 := by
  intro is his
  unfold subs0 at his
  obtain ⟨is', his', e⟩ := List.mem_map.mp his
  rw [← e]
  refine ⟨(h is' his').1, fun t ht => (h is' his').2 t ?_⟩
  have ht' : t ∈ partL L 0 is'.2 := ht
  unfold partL at ht'
  exact (List.mem_filter.mp ht').1

theorem subs0_int {L : List ℕ} {S : List (ℕ × QPoly)} (h : ∀ is ∈ S, intOK is.2 = true) :
    ∀ is ∈ subs0 L S, intOK is.2 = true := by
  intro is his
  unfold subs0 at his
  obtain ⟨is', his', e⟩ := List.mem_map.mp his
  rw [← e]
  exact intOK_partL L 0 is'.2 (h is' his')

/-- The points after the substitutions and after their parts of order `0` differ by at most
`ε`. -/
theorem norm_applyAll_sub_le {w : ℕ → C7} {ε : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {L : List ℕ} (hnd : L.Nodup) (hL : ∀ i ∈ L, ‖w i‖ ≤ ε) :
    ∀ S : List (ℕ × QPoly), (∀ is ∈ S, intOK is.2 = true) →
      ∀ k, ‖applyAll w S k - applyAll w (subs0 L S) k‖ ≤ ε
  | [], _, k => by
    have e : applyAll w [] k - applyAll w (subs0 L []) k = 0 := sub_self _
    rw [e, norm_zero]
    exact hε0
  | (i, s) :: S, h, k => by
    have e1 : applyAll w ((i, s) :: S) = Function.update (applyAll w S) i (eval w s) := rfl
    have e2 : applyAll w (subs0 L ((i, s) :: S)) =
        Function.update (applyAll w (subs0 L S)) i (eval w (partL L 0 s)) := rfl
    rw [e1, e2]
    by_cases hk : k = i
    · rw [hk, Function.update_self, Function.update_self]
      obtain ⟨hxs, _, hx1⟩ := split_bounds hw hε0 hε1 hnd hL s
        (h (i, s) (List.mem_cons.mpr (Or.inl rfl)))
      have hsq : ε ^ 2 ≤ ε :=
        (pow_le_pow_of_le_one hε0 hε1 (by norm_num : 1 ≤ 2)).trans (le_of_eq (pow_one ε))
      have e3 : eval w s - eval w (partL L 0 s) =
          (eval w s - (eval w (partL L 0 s) + eval w (partL L 1 s))) +
            eval w (partL L 1 s) := by ring
      rw [e3]
      exact nle_add (hxs.trans hsq) hx1
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
      exact norm_applyAll_sub_le hw hε0 hε1 hnd hL S
        (fun is his => h is (List.mem_cons_of_mem _ his)) k

/-- **The chain of order `0`.** For a `7`-integral polynomial the exact chain and the chain of
the parts of order `0` differ by at most `ε`. -/
theorem approx_subs0 {w : ℕ → C7} {ε : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {L : List ℕ} (hnd : L.Nodup) (hL : ∀ i ∈ L, ‖w i‖ ≤ ε) {lo n : ℕ} (S : List (ℕ × QPoly))
    (hS : ∀ is ∈ S, ((lo ≤ is.1 ∧ is.1 < n) ∧
      ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0) ∧ intOK is.2 = true)
    (p : QPoly) (hp : intOK p = true) :
    ‖eval w (substAll S p) - eval w (substAll (subs0 L S) p)‖ ≤ ε := by
  have hS' : ∀ is ∈ S, (lo ≤ is.1 ∧ is.1 < n) ∧
      ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0 := fun is his => (hS is his).1
  have hSi : ∀ is ∈ S, intOK is.2 = true := fun is his => (hS is his).2
  rw [UProd.eval_substAll' w S p hS', UProd.eval_substAll' w (subs0 L S) p (subs0_facts hS')]
  exact Univ.norm_eval_sub_le (norm_applyAll_le hw S hSi)
    (norm_applyAll_le hw (subs0 L S) (subs0_int hSi)) hε0
    (norm_applyAll_sub_le hw hε0 hε1 hnd hL S hSi) p
    (fun t ht => of_decide_eq_true (List.all_eq_true.mp hp t ht))

/-! ## Numbers known up to `ε²` -/

theorem approx_mul {x y a b : C7} {r : ℝ} (hx : ‖x - a‖ ≤ r) (hy : ‖y - b‖ ≤ r)
    (ha : ‖a‖ ≤ 1) (hy1 : ‖y‖ ≤ 1) (hr : 0 ≤ r) : ‖x * y - a * b‖ ≤ r := by
  have e : x * y - a * b = (x - a) * y + a * (y - b) := by ring
  rw [e]
  refine nle_add ?_ ?_
  · rw [norm_mul]
    calc ‖x - a‖ * ‖y‖ ≤ r * 1 := mul_le_mul hx hy1 (norm_nonneg _) hr
      _ = r := mul_one r
  · rw [norm_mul]
    calc ‖a‖ * ‖y - b‖ ≤ 1 * r := mul_le_mul ha hy (norm_nonneg _) zero_le_one
      _ = r := one_mul r

theorem approx_add {x y a b : C7} {r : ℝ} (hx : ‖x - a‖ ≤ r) (hy : ‖y - b‖ ≤ r) :
    ‖x + y - (a + b)‖ ≤ r := by
  have e : x + y - (a + b) = (x - a) + (y - b) := by ring
  rw [e]
  exact nle_add hx hy

theorem approx_sub {x y a b : C7} {r : ℝ} (hx : ‖x - a‖ ≤ r) (hy : ‖y - b‖ ≤ r) :
    ‖x - y - (a - b)‖ ≤ r := by
  have e : x - y - (a - b) = (x - a) + -(y - b) := by ring
  rw [e]
  exact nle_add hx (by rw [norm_neg]; exact hy)

/-- A number within `r` of an integral number is integral, if `r ≤ 1`. -/
theorem norm_le_one_of_approx {x a : C7} {r : ℝ} (hx : ‖x - a‖ ≤ r) (ha : ‖a‖ ≤ 1)
    (hr : r ≤ 1) : ‖x‖ ≤ 1 := by
  have e : x = (x - a) + a := by ring
  rw [e]
  exact nle_add (hx.trans hr) ha

end NahmDR.Trunc22
