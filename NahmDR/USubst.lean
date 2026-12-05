import NahmDR.UnivCalc
import NahmDR.UCensus

/-!
# Substitution, homogenization and `7`-adic bounds for the flat chart

* `eval_substVar`, `eval_substAll`: substituting by Horner's rule is evaluation at the updated
  point; `eval_eHomog`: the homogenization in `B, C, e`.
* `norm_eval_sub_le`: a `7`-integral polynomial is `1`-Lipschitz on the closed unit polydisc.
* `norm_flat_lt`: a sum of `flatOK` terms is smaller than `max(‖δ‖, ‖eh‖, ‖σ‖)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NahmDR

namespace Univ

open Calc QPoly Finset
open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7

/-! ## Lists of exponents -/

theorem getD_set_self : ∀ (m : Mon) (i : ℕ), (m.set i 0).getD i 0 = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: es, i + 1 => getD_set_self es i

theorem getD_set_ne : ∀ (m : Mon) (i k x : ℕ), k ≠ i → (m.set i x).getD k 0 = m.getD k 0
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: es, i + 1, k + 1, x, h => getD_set_ne es i k x (by omega)

theorem getD_zero_of_take : ∀ (m : Mon) (n : ℕ), (m.take n).all (· == 0) = true →
    ∀ k < n, m.getD k 0 = 0
  | [], _, _, _, _ => rfl
  | _ :: _, 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | e :: es, n + 1, h, 0, _ => by
    simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  | e :: es, n + 1, h, k + 1, hk => by
    simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at h
    exact getD_zero_of_take es n h.2 k (by omega)

theorem le_maxExp (i : ℕ) : ∀ (p : QPoly), ∀ t ∈ p, t.1.getD i 0 ≤ maxExp i p
  | [], t, ht => by simp at ht
  | s :: p, t, ht => by
    have hs : maxExp i (s :: p) = max (s.1.getD i 0) (maxExp i p) := rfl
    rw [hs]
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact le_max_left _ _
    · exact le_trans (le_maxExp i p t ht') (le_max_right _ _)

/-! ## Monomials -/

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem evalMonAux_extract (v : ℕ → R) : ∀ (m : Mon) (i j : ℕ),
    evalMonAux v j m = v (j + i) ^ (m.getD i 0) * evalMonAux v j (m.set i 0)
  | [], i, j => by
    have h1 : ([] : Mon).getD i 0 = 0 := rfl
    have h2 : ([] : Mon).set i 0 = [] := rfl
    rw [h1, h2, pow_zero, one_mul]
  | e :: es, 0, j => by
    have h1 : (e :: es).getD 0 0 = e := rfl
    have h2 : (e :: es).set 0 0 = 0 :: es := rfl
    rw [h1, h2, evalMonAux, evalMonAux, pow_zero, one_mul]
    rfl
  | e :: es, k + 1, j => by
    have h1 : (e :: es).getD (k + 1) 0 = es.getD k 0 := rfl
    have h2 : (e :: es).set (k + 1) 0 = e :: es.set k 0 := rfl
    rw [h1, h2, evalMonAux, evalMonAux, evalMonAux_extract v es k (j + 1),
      show j + 1 + k = j + (k + 1) by omega]
    ring

theorem evalMon_extract (v : ℕ → R) (m : Mon) (i : ℕ) :
    evalMon v m = v i ^ m.getD i 0 * evalMon v (m.set i 0) := by
  unfold evalMon
  rw [evalMonAux_extract v m i 0, Nat.zero_add]

theorem evalMonAux_congr {v v' : ℕ → R} : ∀ (m : Mon) (j : ℕ),
    (∀ k, m.getD k 0 ≠ 0 → v (j + k) = v' (j + k)) → evalMonAux v j m = evalMonAux v' j m
  | [], _, _ => rfl
  | e :: es, j, h => by
    rw [evalMonAux, evalMonAux]
    have h0 : v j ^ e = v' j ^ e := by
      by_cases he : e = 0
      · rw [he, pow_zero, pow_zero]
      · have hj := h 0 (by
          have : (e :: es).getD 0 0 = e := rfl
          rw [this]; exact he)
        rw [Nat.add_zero] at hj
        rw [hj]
    have hrest : evalMonAux v (j + 1) es = evalMonAux v' (j + 1) es := by
      refine evalMonAux_congr es (j + 1) fun k hk => ?_
      have hk' := h (k + 1) (by
        have : (e :: es).getD (k + 1) 0 = es.getD k 0 := rfl
        rw [this]; exact hk)
      rwa [show j + (k + 1) = j + 1 + k by omega] at hk'
    rw [h0, hrest]

theorem evalMon_congr {v v' : ℕ → R} (m : Mon) (h : ∀ k, m.getD k 0 ≠ 0 → v k = v' k) :
    evalMon v m = evalMon v' m := by
  unfold evalMon
  refine evalMonAux_congr m 0 fun k hk => ?_
  rw [Nat.zero_add]
  exact h k hk

theorem evalMon_update (v : ℕ → R) (i : ℕ) (x : R) (m : Mon) :
    evalMon (Function.update v i x) m = x ^ m.getD i 0 * evalMon v (m.set i 0) := by
  rw [evalMon_extract (Function.update v i x) m i, Function.update_self]
  congr 1
  refine evalMon_congr _ fun k hk => ?_
  have hki : k ≠ i := by
    rintro rfl
    exact hk (getD_set_self _ _)
  exact Function.update_of_ne hki x v

theorem eval_eq_sum (v : ℕ → R) :
    ∀ p : QPoly, eval v p = (p.map fun t => algebraMap ℚ R t.2 * evalMon v t.1).sum
  | [] => rfl
  | (m, c) :: p => by
    rw [eval_cons, eval_eq_sum v p, List.map_cons, List.sum_cons]

theorem eval_congr {v v' : ℕ → R} (p : QPoly)
    (h : ∀ t ∈ p, ∀ k, t.1.getD k 0 ≠ 0 → v k = v' k) : eval v p = eval v' p := by
  rw [eval_eq_sum, eval_eq_sum]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  rw [evalMon_congr t.1 (h t ht)]

/-! ## Normal form and Horner substitution -/

theorem sum_singleton (v : ℕ → R) : ∀ p : QPoly, (p.map fun t => eval v [t]).sum = eval v p
  | [] => rfl
  | (m, c) :: p => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_singleton v p, eval_cons, eval_cons, eval_nil, add_zero]

theorem eval_normalize (v : ℕ → R) (p : QPoly) : eval v (normalize p) = eval v p := by
  rw [normalize, TData.eval_bsum, List.map_map]
  exact sum_singleton v p

theorem hval_map_range (x : R) : ∀ (n : ℕ) (g : ℕ → R),
    TData.hval x ((List.range n).map g) = ∑ k ∈ range n, x ^ k * g k
  | 0, g => by simp [TData.hval]
  | n + 1, g => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, TData.hval, hval_map_range x n,
      Finset.sum_range_succ', Finset.mul_sum]
    have e : ∀ k ∈ range n, x * (x ^ k * (g ∘ Nat.succ) k) = x ^ (k + 1) * g (k + 1) := by
      intro k _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring
    rw [Finset.sum_congr rfl e, pow_zero, one_mul, add_comm]

theorem sum_filter_split {α : Type*} (f : α → ℕ) (G : α → R) (x : R) (K : ℕ) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ K) →
      (l.map fun a => x ^ f a * G a).sum =
        ∑ k ∈ range (K + 1), x ^ k * ((l.filter fun a => f a == k).map G).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons,
      sum_filter_split f G x K l (fun b hb => h b (List.mem_cons_of_mem a hb))]
    have ha : f a < K + 1 := Nat.lt_succ_of_le (h a (by simp))
    have e : ∀ k, ((List.filter (fun b => f b == k) (a :: l)).map G).sum =
        (if f a = k then G a else 0) + ((l.filter fun b => f b == k).map G).sum := by
      intro k
      by_cases hk : f a = k
      · simp [hk]
      · simp [hk]
    simp only [e, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hn
      exact absurd (Finset.mem_range.mpr ha) hn

theorem eval_groupAt (v : ℕ → R) (i k : ℕ) (p : QPoly) :
    eval v (groupAt i k p) = ((p.filter fun t => t.1.getD i 0 == k).map fun t =>
      algebraMap ℚ R t.2 * evalMon v (t.1.set i 0)).sum := by
  rw [groupAt, eval_eq_sum, List.map_map]
  rfl

/-- **Horner substitution is evaluation at the updated point.** -/
theorem eval_substVar (v : ℕ → R) (i : ℕ) (s p : QPoly) :
    eval v (substVar i s p) = eval (Function.update v i (eval v s)) p := by
  rw [substVar, TData.eval_hornerL, List.map_map, hval_map_range]
  simp only [Function.comp_apply, eval_groupAt]
  rw [eval_eq_sum (Function.update v i (eval v s)) p]
  simp only [evalMon_update]
  have e : (p.map fun t => algebraMap ℚ R t.2 * (eval v s ^ t.1.getD i 0 *
      evalMon v (t.1.set i 0))) = (p.map fun t => eval v s ^ t.1.getD i 0 *
      (algebraMap ℚ R t.2 * evalMon v (t.1.set i 0))) := by
    refine List.map_congr_left fun t _ => ?_
    ring
  rw [e, sum_filter_split (fun t => t.1.getD i 0)
    (fun t => algebraMap ℚ R t.2 * evalMon v (t.1.set i 0)) (eval v s) (maxExp i p) p
    (le_maxExp i p)]

/-- The point after a list of substitutions. -/
def applyAll (v : ℕ → R) : List (ℕ × QPoly) → ℕ → R
  | [] => v
  | (i, s) :: L => Function.update (applyAll v L) i (eval v s)

theorem applyAll_of_ge (v : ℕ → R) {n : ℕ} :
    ∀ L : List (ℕ × QPoly), (∀ is ∈ L, is.1 < n) → ∀ k, n ≤ k → applyAll v L k = v k
  | [], _, _, _ => rfl
  | (i, s) :: L, h, k, hk => by
    have hi : i < n := h (i, s) (by simp)
    rw [applyAll, Function.update_of_ne (show k ≠ i by omega),
      applyAll_of_ge v L (fun is his => h is (List.mem_cons_of_mem _ his)) k hk]

/-- **A chain of substitutions.** Every substituted polynomial only involves variables `≥ n`, and
every substituted variable is `< n`. -/
theorem eval_substAll (v : ℕ → R) {n : ℕ} :
    ∀ (L : List (ℕ × QPoly)) (p : QPoly),
      (∀ is ∈ L, is.1 < n ∧ ∀ t ∈ is.2, ∀ k < n, t.1.getD k 0 = 0) →
      eval v (substAll L p) = eval (applyAll v L) p
  | [], _, _ => rfl
  | (i, s) :: L, p, h => by
    have hL : ∀ is ∈ L, is.1 < n ∧ ∀ t ∈ is.2, ∀ k < n, t.1.getD k 0 = 0 :=
      fun is his => h is (List.mem_cons_of_mem _ his)
    have hs := h (i, s) (by simp)
    rw [substAll, eval_substAll v L _ hL, eval_substVar, applyAll]
    congr 2
    refine eval_congr s fun t ht k hk => ?_
    have hkn : n ≤ k := by
      by_contra hlt
      exact hk (hs.2 t ht k (by omega))
    exact applyAll_of_ge v L (fun is his => (hL is his).1) k hkn

/-! ## Homogenization -/

theorem evalMon_eMon (v : ℕ → R) (k : ℕ) : evalMon v (eMon k) = v 29 ^ k := by
  unfold evalMon eMon
  rw [evalMonAux_replicate_zero, evalMonAux, evalMonAux, mul_one, Nat.zero_add]

/-- **The homogenization.** At a point `w` with `B = 1` (variable `6`), `C/B` at `7` and `e` at
`29`, the homogenized polynomial is `e^{j+1}` times `p` at the point `wc` with `B, C` at `6, 7`. -/
theorem eval_eHomog (j : ℕ) (p : QPoly) (hp : ∀ t ∈ p, t.1.getD 6 0 + t.1.getD 7 0 ≤ j + 1)
    (w wc : ℕ → R) {e : R} (h6 : w 6 = 1) (h29 : w 29 = e) (hB : wc 6 * e = 1)
    (h7 : w 7 = wc 7 * e) (hw : ∀ i, i ≠ 6 → i ≠ 7 → w i = wc i) :
    eval w (eHomog j p) = e ^ (j + 1) * eval wc p := by
  rw [eHomog, eval_normalize, eval_eq_sum w, eval_eq_sum wc, List.map_map,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨m, c⟩ := t
  have hmc : m.getD 6 0 + m.getD 7 0 ≤ j + 1 := hp (m, c) ht
  simp only [Function.comp_apply]
  rw [evalMon_mulMon, evalMon_eMon, h29]
  have k1 := evalMon_extract w m 6
  have k2 := evalMon_extract wc m 6
  have k3 := evalMon_extract w (m.set 6 0) 7
  have k4 := evalMon_extract wc (m.set 6 0) 7
  rw [getD_set_ne m 6 7 0 (by norm_num)] at k3 k4
  have k5 : evalMon w ((m.set 6 0).set 7 0) = evalMon wc ((m.set 6 0).set 7 0) := by
    refine evalMon_congr _ fun k hk => ?_
    have hk6 : k ≠ 6 := by
      rintro rfl
      apply hk
      rw [getD_set_ne _ 7 6 0 (by norm_num), getD_set_self]
    have hk7 : k ≠ 7 := by
      rintro rfl
      exact hk (getD_set_self _ _)
    exact hw k hk6 hk7
  rw [k1, k2, k3, k4, k5, h6, h7, one_pow, one_mul, mul_pow]
  have he : e ^ (j + 1) = e ^ (j + 1 - (m.getD 6 0 + m.getD 7 0)) * e ^ m.getD 7 0 *
      e ^ m.getD 6 0 := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hBa : wc 6 ^ m.getD 6 0 * e ^ m.getD 6 0 = 1 := by rw [← mul_pow, hB, one_pow]
  rw [he]
  linear_combination (-(algebraMap ℚ R c * (wc 7 ^ m.getD 7 0 * e ^ m.getD 7 0) *
    evalMon wc ((m.set 6 0).set 7 0) * e ^ (j + 1 - (m.getD 6 0 + m.getD 7 0)))) * hBa

end Alg

/-! ## `7`-adic bounds -/

theorem norm_pow_sub_pow_le {a b : C7} {r : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : 0 ≤ r)
    (h : ‖a - b‖ ≤ r) : ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ r
  | 0 => by simpa using hr
  | n + 1 => by
    have e : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by ring
    rw [e]
    refine Excl7.ultra_add_le ?_ ?_
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans h
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans (norm_pow_sub_pow_le ha hb hr h n)

theorem norm_evalMonAux_le_one {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) :
    ∀ (m : Mon) (i : ℕ), ‖evalMonAux w i m‖ ≤ 1
  | [], _ => by simp [evalMonAux]
  | e :: es, i => by
    rw [evalMonAux, norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (hw i)) (norm_nonneg _)
      (norm_evalMonAux_le_one hw es (i + 1))

theorem norm_evalMonAux_sub_le {w w' : ℕ → C7} {r : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1)
    (hw' : ∀ i, ‖w' i‖ ≤ 1) (hr : 0 ≤ r) (hd : ∀ i, ‖w i - w' i‖ ≤ r) :
    ∀ (m : Mon) (i : ℕ), ‖evalMonAux w i m - evalMonAux w' i m‖ ≤ r
  | [], i => by simpa [evalMonAux] using hr
  | e :: es, i => by
    rw [evalMonAux, evalMonAux]
    have k : w i ^ e * evalMonAux w (i + 1) es - w' i ^ e * evalMonAux w' (i + 1) es =
        w i ^ e * (evalMonAux w (i + 1) es - evalMonAux w' (i + 1) es) +
          (w i ^ e - w' i ^ e) * evalMonAux w' (i + 1) es := by ring
    rw [k]
    refine Excl7.ultra_add_le ?_ ?_
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hw i))).trans
        (norm_evalMonAux_sub_le hw hw' hr hd es (i + 1))
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_evalMonAux_le_one hw' es (i + 1))).trans
        (norm_pow_sub_pow_le (hw i) (hw' i) hr (hd i) e)

/-- **A `7`-integral polynomial is `1`-Lipschitz** on the closed unit polydisc. -/
theorem norm_eval_sub_le {w w' : ℕ → C7} {r : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hw' : ∀ i, ‖w' i‖ ≤ 1)
    (hr : 0 ≤ r) (hd : ∀ i, ‖w i - w' i‖ ≤ r) :
    ∀ p : QPoly, (∀ t ∈ p, ¬ 7 ∣ t.2.den) → ‖eval w p - eval w' p‖ ≤ r
  | [], _ => by simpa using hr
  | (m, c) :: p, hp => by
    rw [eval_cons, eval_cons]
    have k : algebraMap ℚ C7 c * evalMon w m + eval w p -
        (algebraMap ℚ C7 c * evalMon w' m + eval w' p) =
        algebraMap ℚ C7 c * (evalMon w m - evalMon w' m) + (eval w p - eval w' p) := by ring
    rw [k]
    refine Excl7.ultra_add_le ?_
      (norm_eval_sub_le hw hw' hr hd p fun t ht => hp t (List.mem_cons_of_mem _ ht))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (UTop.norm_coeff_le (hp (m, c) (by simp)))).trans
      (norm_evalMonAux_sub_le hw hw' hr hd m 0)

/-! ## The flat chart remainder -/

theorem norm_intC_le_one (z : ℤ) : ‖(z : C7)‖ ≤ 1 := by
  have h := UTop.norm_coeff_le (c := (z : ℚ)) (by simp)
  rwa [algebraMap_F, Rat.cast_intCast] at h

/-- A coefficient with numerator divisible by `7`. -/
theorem norm_coeff_le_seventh {c : ℚ} (hc : ¬ 7 ∣ c.den) (h7 : (7 : ℤ) ∣ c.num) :
    ‖algebraMap ℚ C7 c‖ ≤ 7⁻¹ := by
  obtain ⟨k, hk⟩ := h7
  have hden : ‖((c.den : ℕ) : C7)‖ = 1 :=
    C7.norm_natCast_eq_one ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hc)
  rw [algebraMap_F, Rat.cast_def, norm_div, hden, div_one, hk, Int.cast_mul, norm_mul,
    Int.cast_ofNat, C7.norm_seven]
  exact mul_le_of_le_one_right (by norm_num) (norm_intC_le_one k)

/-- A product of powers of numbers in `[0, 1)` with some positive exponent is `< 1`. -/
theorem prod4_lt_one {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha1 : a < 1) (hb1 : b < 1) (hc1 : c < 1) (hd1 : d < 1) {i j k l : ℕ}
    (h : 1 ≤ i + j + k + l) : a ^ i * b ^ j * c ^ k * d ^ l < 1 := by
  have pa := pow_le_one₀ ha ha1.le (n := i)
  have pb := pow_le_one₀ hb hb1.le (n := j)
  have pc := pow_le_one₀ hc hc1.le (n := k)
  have pd := pow_le_one₀ hd hd1.le (n := l)
  have na := pow_nonneg ha i
  have nb := pow_nonneg hb j
  have nc := pow_nonneg hc k
  have nd := pow_nonneg hd l
  rcases Nat.eq_zero_or_pos i with hi | hi
  · rcases Nat.eq_zero_or_pos j with hj | hj
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · have hl : l ≠ 0 := by omega
        have := pow_lt_one₀ hd hd1 hl
        rw [hi, hj, hk]
        simpa using this
      · have := pow_lt_one₀ hc hc1 (by omega : k ≠ 0)
        calc a ^ i * b ^ j * c ^ k * d ^ l ≤ c ^ k := by
              rw [hi, hj, pow_zero, pow_zero, one_mul, one_mul]
              exact mul_le_of_le_one_right nc pd
          _ < 1 := this
    · have := pow_lt_one₀ hb hb1 (by omega : j ≠ 0)
      calc a ^ i * b ^ j * c ^ k * d ^ l ≤ b ^ j := by
            rw [hi, pow_zero, one_mul, mul_assoc]
            exact mul_le_of_le_one_right nb (mul_le_one₀ pc nd pd)
        _ < 1 := this
  · have := pow_lt_one₀ ha ha1 (by omega : i ≠ 0)
    calc a ^ i * b ^ j * c ^ k * d ^ l ≤ a ^ i := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_of_le_one_right na (mul_le_one₀ pb (by positivity) (mul_le_one₀ pc nd pd))
      _ < 1 := this

/-- The norm of a monomial at a point of the flat chart. -/
theorem norm_evalMon_flat {v : ℕ → C7} (hv : ∀ i, ‖v i‖ ≤ 1) (m : Mon) :
    ‖evalMon v m‖ ≤ ‖v 27‖ ^ m.getD 27 0 * ‖v 28‖ ^ m.getD 28 0 * ‖v 29‖ ^ m.getD 29 0 *
      ‖v 30‖ ^ m.getD 30 0 := by
  have k1 := evalMon_extract v m 27
  have k2 := evalMon_extract v (m.set 27 0) 28
  have k3 := evalMon_extract v ((m.set 27 0).set 28 0) 29
  have k4 := evalMon_extract v (((m.set 27 0).set 28 0).set 29 0) 30
  rw [getD_set_ne _ 27 28 0 (by norm_num)] at k2
  rw [getD_set_ne _ 28 29 0 (by norm_num), getD_set_ne _ 27 29 0 (by norm_num)] at k3
  rw [getD_set_ne _ 29 30 0 (by norm_num), getD_set_ne _ 28 30 0 (by norm_num),
    getD_set_ne _ 27 30 0 (by norm_num)] at k4
  rw [k1, k2, k3, k4]
  simp only [norm_mul, norm_pow]
  have hr : ‖evalMon v ((((m.set 27 0).set 28 0).set 29 0).set 30 0)‖ ≤ 1 :=
    norm_evalMonAux_le_one hv _ 0
  have p1 := pow_nonneg (norm_nonneg (v 27)) (m.getD 27 0)
  have p2 := pow_nonneg (norm_nonneg (v 28)) (m.getD 28 0)
  have p3 := pow_nonneg (norm_nonneg (v 29)) (m.getD 29 0)
  have p4 := pow_nonneg (norm_nonneg (v 30)) (m.getD 30 0)
  calc ‖v 27‖ ^ m.getD 27 0 * (‖v 28‖ ^ m.getD 28 0 * (‖v 29‖ ^ m.getD 29 0 *
        (‖v 30‖ ^ m.getD 30 0 * ‖evalMon v ((((m.set 27 0).set 28 0).set 29 0).set 30 0)‖)))
      ≤ ‖v 27‖ ^ m.getD 27 0 * (‖v 28‖ ^ m.getD 28 0 * (‖v 29‖ ^ m.getD 29 0 *
        (‖v 30‖ ^ m.getD 30 0 * 1))) := by gcongr
    _ = _ := by ring

/-- The point of the flat chart: `X, h, δ, e, σ` at `26, …, 30`, small except `X`. -/
structure FlatPt (v : ℕ → C7) : Prop where
  le : ∀ i, ‖v i‖ ≤ 1
  h : ‖v 27‖ < 1
  d : ‖v 28‖ < 1
  e : ‖v 29‖ < 1
  s : ‖v 30‖ < 1

/-- `μ = max(‖δ‖, ‖eh‖, ‖σ‖)`. -/
def flatMu (v : ℕ → C7) : ℝ := max (max ‖v 28‖ (‖v 29‖ * ‖v 27‖)) ‖v 30‖

/-- One `flatOK` term is smaller than `μ`. -/
theorem norm_flat_term {v : ℕ → C7} (hv : FlatPt v) (hμ : 0 < flatMu v) {m : Mon} {c : ℚ}
    (hok : flatOK (m, c) = true) : ‖algebraMap ℚ C7 c * evalMon v m‖ < flatMu v := by
  unfold flatOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at hok
  obtain ⟨⟨hden, hlin⟩, hord⟩ := hok
  set a := ‖v 27‖
  set b := ‖v 28‖
  set c' := ‖v 29‖
  set d := ‖v 30‖
  set H := m.getD 27 0
  set Dl := m.getD 28 0
  set E := m.getD 29 0
  set S := m.getD 30 0
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c' := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have hbμ : b ≤ flatMu v := le_trans (le_max_left _ _) (le_max_left _ _)
  have hcaμ : c' * a ≤ flatMu v := le_trans (le_max_right _ _) (le_max_left _ _)
  have hdμ : d ≤ flatMu v := le_max_right _ _
  have hmon := norm_evalMon_flat hv.le m
  have hcoef := UTop.norm_coeff_le hden
  -- the monomial, written around its linear factor
  have key : ∀ (f : ℝ), 0 ≤ f → f ≤ flatMu v → ∀ (i j k l : ℕ),
      a ^ H * b ^ Dl * c' ^ E * d ^ S = f * (a ^ i * b ^ j * c' ^ k * d ^ l) →
      ((1 ≤ i + j + k + l) ∨ ‖algebraMap ℚ C7 c‖ ≤ 7⁻¹) →
      ‖algebraMap ℚ C7 c * evalMon v m‖ < flatMu v := by
    intro f hf0 hfμ i j k l hfac hstrict
    have hQ1 : a ^ i * b ^ j * c' ^ k * d ^ l ≤ 1 := by
      have := pow_le_one₀ ha hv.h.le (n := i)
      have := pow_le_one₀ hb hv.d.le (n := j)
      have := pow_le_one₀ hc hv.e.le (n := k)
      have := pow_le_one₀ hd hv.s.le (n := l)
      have := pow_nonneg ha i
      have := pow_nonneg hb j
      have := pow_nonneg hc k
      have := pow_nonneg hd l
      calc a ^ i * b ^ j * c' ^ k * d ^ l ≤ 1 * 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    have hQ0 : 0 ≤ a ^ i * b ^ j * c' ^ k * d ^ l := by positivity
    rw [norm_mul]
    rcases hstrict with hs | hs
    · have hQ := prod4_lt_one ha hb hc hd hv.h hv.d hv.e hv.s hs
      calc ‖algebraMap ℚ C7 c‖ * ‖evalMon v m‖ ≤ 1 * (f * (a ^ i * b ^ j * c' ^ k * d ^ l)) :=
            mul_le_mul hcoef (hmon.trans hfac.le) (norm_nonneg _) zero_le_one
        _ = f * (a ^ i * b ^ j * c' ^ k * d ^ l) := one_mul _
        _ < flatMu v := by
          rcases eq_or_lt_of_le hf0 with hf | hf
          · rw [← hf, zero_mul]; exact hμ
          · calc f * (a ^ i * b ^ j * c' ^ k * d ^ l) < f * 1 := mul_lt_mul_of_pos_left hQ hf
              _ = f := mul_one f
              _ ≤ flatMu v := hfμ
    · calc ‖algebraMap ℚ C7 c‖ * ‖evalMon v m‖ ≤ 7⁻¹ * (f * 1) :=
            mul_le_mul hs ((hmon.trans hfac.le).trans (mul_le_mul_of_nonneg_left hQ1 hf0))
              (norm_nonneg _) (by norm_num)
        _ < flatMu v := by
          rw [mul_one]
          calc 7⁻¹ * f ≤ 7⁻¹ * flatMu v := mul_le_mul_of_nonneg_left hfμ (by norm_num)
            _ < flatMu v := by linarith
  have h7 : (7 : ℤ) ∣ c.num → ‖algebraMap ℚ C7 c‖ ≤ 7⁻¹ := norm_coeff_le_seventh hden
  rcases hlin with (hD | hS) | ⟨hE, hH⟩
  · obtain ⟨j', hj'⟩ : ∃ j', Dl = j' + 1 := ⟨Dl - 1, by omega⟩
    refine key b hb hbμ H j' E S (by rw [hj', pow_succ]; ring) ?_
    rcases hord with (h | h) | ⟨h2, _⟩
    · exact Or.inr (h7 h)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · obtain ⟨l', hl'⟩ : ∃ l', S = l' + 1 := ⟨S - 1, by omega⟩
    refine key d hd hdμ H Dl E l' (by rw [hl', pow_succ]; ring) ?_
    rcases hord with (h | h) | ⟨h2, _⟩
    · exact Or.inr (h7 h)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · obtain ⟨i', hi'⟩ : ∃ i', H = i' + 1 := ⟨H - 1, by omega⟩
    obtain ⟨k', hk'⟩ : ∃ k', E = k' + 1 := ⟨E - 1, by omega⟩
    refine key (c' * a) (mul_nonneg hc ha) hcaμ i' Dl k' S
      (by rw [hi', hk', pow_succ, pow_succ]; ring) ?_
    rcases hord with (h | h) | ⟨h2, hne⟩
    · exact Or.inr (h7 h)
    · exact Or.inl (by omega)
    · exfalso
      have hne' : ¬(E = 1 ∧ H = 1) := by tauto
      exact hne' ⟨by omega, by omega⟩

/-- **The flat chart remainder is smaller than `μ`.** -/
theorem norm_flat_lt {v : ℕ → C7} (hv : FlatPt v) (hμ : 0 < flatMu v) :
    ∀ p : QPoly, p.all flatOK = true → ‖eval v p‖ < flatMu v
  | [], _ => by simpa using hμ
  | (m, c) :: p, hp => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rw [eval_cons]
    exact Gauss7.ultra_add_lt (norm_flat_term hv hμ hp.1) (norm_flat_lt hv hμ p hp.2)

end Univ

end NahmDR
