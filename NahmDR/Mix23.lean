import NahmDR.Mix23Defs
import NahmDR.Trunc23
import NahmDR.Norm22
import NahmDR.Lead5
import NahmDR.T1
import NahmDR.Iface22

/-!
# The mixed chart of Section 23.8: from the checks to the places

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8.
This file turns the checks of `Mix23Defs.lean` into statements at a place, for a family given by
polynomials of the chart (`Norm22.FamData`), in the layout of `Mix23Defs.lean`: `u = x₃₁`,
`Ω = x₃₂`, `e₁ = x₃₃`, `e₂ = x₃₄`, `θ = x₃₅`, `e₃ = x₂₉`. The point of the chart is the point
`Norm22.wN` of Section 22 with `e₃, u, e₁, e₂, θ` at the places of `θ, f, n₁, n₂, n₃` there.

* `eval_exPart`: the substitutions at the base point (`u = Ω = e₁ = e₂ = 0`) give the universal
  calculator at the base point.
* `scaled_sum`, `scaled_split`: `θ^{j+1} Ψⱼ` is the weighted sum of its parts of each shift degree at
  the shifts `(1, v)`; the parts of degree `j + 1`, `j`, and the rest `lowS`.
* `lowS_sub_le`: the rest changes by at most `‖θ‖²` times the change of the point (Lipschitz; the
  part of shift degree `0` of `Ψ₅` has a `7` in some denominators, and `‖θ‖ ≤ 1/7`).
* `approx_rPart`: the two chains of `Trunc23` give `topⱼ`, `subⱼ` at the point up to `δ`.
* `eqM_small`: the equation of order `j`, as computed by `qOf`, is at most `δ` at the point: the
  difference of the equation and its value at the base point, which vanishes by `exChk`.
* `GM_small`: after the division by the scale (`postM`) it is at most `δ / ‖sc‖`.
* `fibreM_small`, `normalM_dir`, `phaseM`: as `Norm22.fibre_small`, `Norm22.normal_dir`,
  `Norm22.phaseA`, with the scaled normal coordinates `e₁, e₂, e₃, θu` divided by the scale.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Trunc23 NahmDR.Norm22

namespace NahmDR.Mix23

/-! ## Lists of exponents -/

theorem getD_set_val : ∀ (m : Mon) (i x : ℕ), i < m.length → (m.set i x).getD i 0 = x
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: es, i + 1, x, h => getD_set_val es i x (by simpa using h)

theorem set_set_same : ∀ (m : Mon) (i x y : ℕ), (m.set i x).set i y = m.set i y
  | [], _, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | e :: es, i + 1, x, y => by
    have h1 : ((e :: es).set (i + 1) x).set (i + 1) y = e :: (es.set i x).set i y := rfl
    have h2 : (e :: es).set (i + 1) y = e :: es.set i y := rfl
    rw [h1, h2, set_set_same es i x y]

theorem length_set' (m : Mon) (i x : ℕ) : (m.set i x).length = m.length := by simp

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem evalMon_set_zero (v : ℕ → R) (m : Mon) (i : ℕ) (h : m.getD i 0 = 0) :
    evalMon v (m.set i 0) = evalMon v m := by
  rw [evalMon_extract v m i, h, pow_zero, one_mul]

/-- A monomial with exponent `1` at the place `i`. -/
theorem evalMon_one (v : ℕ → R) (m : Mon) (i : ℕ) (h : m.getD i 0 = 1) :
    evalMon v m = v i * evalMon v (m.set i 0) := by
  rw [evalMon_extract v m i, h, pow_one]

/-- The monomial `m` with the exponent `1` put at a place `i` where it was `0`. -/
theorem evalMon_set_one (v : ℕ → R) (m : Mon) (i : ℕ) (hi : i < m.length)
    (h : m.getD i 0 = 0) : evalMon v (m.set i 1) = v i * evalMon v m := by
  rw [evalMon_extract v (m.set i 1) i, getD_set_val m i 1 hi, pow_one, set_set_same,
    evalMon_set_zero v m i h]

end Alg

/-! ## Finite sums in `ℂ₇` -/

theorem nle_sum_range (f : ℕ → C7) {M : ℝ} (hM : 0 ≤ M) :
    ∀ n : ℕ, (∀ k < n, ‖f k‖ ≤ M) → ‖∑ k ∈ Finset.range n, f k‖ ≤ M
  | 0, _ => by
    rw [Finset.sum_range_zero, norm_zero]
    exact hM
  | n + 1, h => by
    rw [Finset.sum_range_succ]
    exact nle_add (nle_sum_range f hM n fun k hk => h k (by omega)) (h n (by omega))

/-! ## The universal `Ψⱼ` as data -/

theorem eval_psiL {K : Type*} [Field K] [CharZero K] {j : ℕ} (hj : j ∈ [1, 2, 3, 4, 5])
    (w : ℕ → K) : eval w (psiL j) = eval w (get Psi5s j) := by
  by_cases h5 : j = 5
  · subst h5
    rw [psiL, if_pos rfl, eval_normalize, T1.eval_parts]
    simp only [eval_append]
  · have hj' : j ∈ [1, 2, 3, 4] := by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj ⊢
      omega
    rw [psiL, if_neg h5, eval_normalize, T1.eval_lit hj' w]

/-! ## Shift degrees -/

section Split

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- A polynomial of shift degree at most `n` is the sum of its parts of each shift degree. -/
theorem eval_eq_sum_sPart (v : ℕ → R) (n : ℕ) :
    ∀ p : QPoly, (∀ t ∈ p, sdeg t.1 ≤ n) →
      eval v p = ∑ k ∈ Finset.range (n + 1), eval v (sPart k p)
  | [], _ => by simp [sPart]
  | (m, c) :: p, h => by
    have ih := eval_eq_sum_sPart v n p fun t ht => h t (List.mem_cons_of_mem _ ht)
    have hm : sdeg m ≤ n := h (m, c) (by simp)
    have e : ∀ k ∈ Finset.range (n + 1), eval v (sPart k ((m, c) :: p)) =
        (if sdeg m = k then algebraMap ℚ R c * evalMon v m else 0) + eval v (sPart k p) := by
      intro k _
      by_cases hk : sdeg m = k
      · rw [if_pos hk, Lead5.sPart_cons_pos c p hk, eval_cons]
      · rw [if_neg hk, zero_add, Lead5.sPart_cons_neg c p hk]
    rw [eval_cons, ih, Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq,
      if_pos (Finset.mem_range.mpr (by omega))]

/-- **The weighted parts.** If `p` has shift degree at most `j + 1`, then `θ^{j+1} p(B, C)` is
`Σₖ θ^{j+1-k} pₖ(θB, θC)`, where `pₖ` is the part of shift degree `k`. -/
theorem scaled_sum (θ : R) (w0 : ℕ → R) (j : ℕ) (p : QPoly)
    (hdeg : ∀ t ∈ p, sdeg t.1 ≤ j + 1) :
    θ ^ (j + 1) * eval w0 p =
      ∑ k ∈ Finset.range (j + 1 + 1), θ ^ (j + 1 - k) * eval (scaleBC θ w0) (sPart k p) := by
  rw [eval_eq_sum_sPart w0 (j + 1) p hdeg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ j + 1 := by
    have := Finset.mem_range.mp hk
    omega
  rw [eval_scaleBC_sPart, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk']

/-- The parts of shift degree below `j`, with their weights. -/
def lowS (θ : R) (w : ℕ → R) (j : ℕ) (p : QPoly) : R :=
  ∑ k ∈ Finset.range j, θ ^ (j + 1 - k) * eval w (sPart k p)

/-- **The three parts**: `θ^{j+1} p(B, C) = top(θB, θC) + θ sub(θB, θC) + lowS`. -/
theorem scaled_split (θ : R) (w0 : ℕ → R) (j : ℕ) (p : QPoly)
    (hdeg : ∀ t ∈ p, sdeg t.1 ≤ j + 1) :
    θ ^ (j + 1) * eval w0 p = eval (scaleBC θ w0) (sPart (j + 1) p) +
      θ * eval (scaleBC θ w0) (sPart j p) + lowS θ (scaleBC θ w0) j p := by
  rw [scaled_sum θ w0 j p hdeg, Finset.sum_range_succ, Finset.sum_range_succ, lowS,
    Nat.sub_self, pow_zero, one_mul, show j + 1 - j = 1 by omega, pow_one]
  ring

end Split

/-! ## The rest is Lipschitz -/

/-- A polynomial with coefficients `x c` at most `M`, at two integral points. -/
theorem norm_mul_eval_sub {w w' : ℕ → C7} {ρ M : ℝ} {x : C7} (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hw' : ∀ i, ‖w' i‖ ≤ 1) (hd : ∀ i, ‖w i - w' i‖ ≤ ρ) :
    ∀ p : QPoly, (∀ t ∈ p, ‖x‖ * ‖algebraMap ℚ C7 t.2‖ ≤ M) →
      ‖x * (eval w p - eval w' p)‖ ≤ M * ρ
  | [], _ => by
    rw [eval_nil, eval_nil, sub_self, mul_zero, norm_zero]
    exact mul_nonneg hM hρ
  | (m, c) :: p, h => by
    rw [eval_cons, eval_cons]
    have k : x * (algebraMap ℚ C7 c * evalMon w m + eval w p -
        (algebraMap ℚ C7 c * evalMon w' m + eval w' p)) =
        (x * algebraMap ℚ C7 c) * (evalMon w m - evalMon w' m) + x * (eval w p - eval w' p) := by
      ring
    rw [k]
    refine nle_add ?_ (norm_mul_eval_sub hρ hM hw hw' hd p fun t ht =>
      h t (List.mem_cons_of_mem _ ht))
    rw [norm_mul, norm_mul]
    exact mul_le_mul (h (m, c) (by simp)) (Iface22.norm_evalMonAux_sub_le hρ hw hw' hd m 0)
      (norm_nonneg _) hM

/-- The coefficients of the parts of shift degree below `j` of the universal `Ψⱼ`, with their
weights, are at most `‖θ‖²`. -/
theorem low_coeff_le {θ : C7} (hθ7 : ‖θ‖ ≤ 1 / 7) {j k : ℕ}
    (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) (hk : k < j) {t : Mon × ℚ}
    (ht : t ∈ sPart k (get Psi5s j)) :
    ‖θ ^ (j + 1 - k)‖ * ‖algebraMap ℚ C7 t.2‖ ≤ ‖θ‖ ^ 2 := by
  have ht' : t ∈ get Psi5s j ∧ decide (sdeg t.1 = k) = true := List.mem_filter.mp ht
  have hsd : sdeg t.1 = k := of_decide_eq_true ht'.2
  have hθ1 : ‖θ‖ ≤ 1 := hθ7.trans (by norm_num)
  have hθ0 : 0 ≤ ‖θ‖ := norm_nonneg θ
  rw [norm_pow]
  rcases (Lead5.term_facts hj t ht'.1).2 with hc | ⟨h5, h0, hc⟩
  · have hc1 := UTop.norm_coeff_le hc
    calc ‖θ‖ ^ (j + 1 - k) * ‖algebraMap ℚ C7 t.2‖ ≤ ‖θ‖ ^ (j + 1 - k) * 1 :=
          mul_le_mul_of_nonneg_left hc1 (pow_nonneg hθ0 _)
      _ = ‖θ‖ ^ (j + 1 - k) := mul_one _
      _ ≤ ‖θ‖ ^ 2 := pow_le_pow_of_le_one hθ0 hθ1 (by omega)
  · have hc7 := Lead5.norm_coeff_le_seven hc
    have hk0 : k = 0 := by rw [← hsd]; exact h0
    subst h5
    subst hk0
    have h4 : ‖θ‖ ^ 4 * 7 ≤ 1 := by
      have h4' : ‖θ‖ ^ 4 ≤ (1 / 7) ^ 4 := pow_le_pow_left₀ hθ0 hθ7 4
      calc ‖θ‖ ^ 4 * 7 ≤ (1 / 7) ^ 4 * 7 := mul_le_mul_of_nonneg_right h4' (by norm_num)
        _ ≤ 1 := by norm_num
    have e6 : (5 + 1 - 0 : ℕ) = 6 := rfl
    rw [e6]
    calc ‖θ‖ ^ 6 * ‖algebraMap ℚ C7 t.2‖ ≤ ‖θ‖ ^ 6 * 7 :=
          mul_le_mul_of_nonneg_left hc7 (pow_nonneg hθ0 _)
      _ = ‖θ‖ ^ 2 * (‖θ‖ ^ 4 * 7) := by ring
      _ ≤ ‖θ‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (pow_nonneg hθ0 _)
      _ = ‖θ‖ ^ 2 := mul_one _

/-- **The rest is Lipschitz**: at two integral points at most `ρ` apart, the parts of shift
degree below `j` of the universal `Ψⱼ`, with their weights, differ by at most `‖θ‖² ρ`. -/
theorem lowS_sub_le {θ : C7} {w w' : ℕ → C7} {ρ : ℝ} (hρ : 0 ≤ ρ) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hw' : ∀ i, ‖w' i‖ ≤ 1) (hd : ∀ i, ‖w i - w' i‖ ≤ ρ) (hθ7 : ‖θ‖ ≤ 1 / 7) {j : ℕ}
    (hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) :
    ‖lowS θ w j (get Psi5s j) - lowS θ w' j (get Psi5s j)‖ ≤ ‖θ‖ ^ 2 * ρ := by
  unfold lowS
  rw [← Finset.sum_sub_distrib]
  refine nle_sum_range _ (mul_nonneg (sq_nonneg _) hρ) j fun k hk => ?_
  show ‖θ ^ (j + 1 - k) * eval w (sPart k (get Psi5s j)) -
    θ ^ (j + 1 - k) * eval w' (sPart k (get Psi5s j))‖ ≤ ‖θ‖ ^ 2 * ρ
  rw [← mul_sub]
  exact norm_mul_eval_sub hρ (sq_nonneg _) hw hw' hd _ fun t ht => low_coeff_le hθ7 hj hk ht

/-! ## The base point -/

/-- The base point of the chart: `u = Ω = e₁ = e₂ = 0`. -/
def baseW (w : ℕ → C7) : ℕ → C7 := applyAll w zsL

theorem cC_zero : cC 0 = [] := by
  simp [cC, QPoly.const]

theorem zsL_facts : ∀ is ∈ zsL, (31 ≤ is.1 ∧ is.1 < 35) ∧
    ∀ t ∈ is.2, ∀ k, 31 ≤ k → k < 35 → t.1.getD k 0 = 0 := by
  intro is his
  simp only [zsL, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at his
  rcases his with rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, fun t ht => by simp [cC_zero] at ht⟩

theorem zsL_nodup : (zsL.map Prod.fst).Nodup := by simp [zsL]

theorem eval_zs (w : ℕ → C7) (p : QPoly) : eval w (zs p) = eval (baseW w) p :=
  UProd.eval_substAll' w zsL p zsL_facts

theorem baseW_of_ne (w : ℕ → C7) {k : ℕ} (h1 : k ≠ 31) (h2 : k ≠ 32) (h3 : k ≠ 33)
    (h4 : k ≠ 34) : baseW w k = w k := by
  unfold baseW
  refine applyAll_notMem w zsL k fun is his => ?_
  simp only [zsL, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at his
  rcases his with rfl | rfl | rfl | rfl
  · exact Ne.symm h1
  · exact Ne.symm h2
  · exact Ne.symm h3
  · exact Ne.symm h4

theorem baseW_small (w : ℕ → C7) {k : ℕ} (hk : k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34) :
    baseW w k = 0 := by
  unfold baseW
  have hmem : (k, cC 0) ∈ zsL := by
    rcases hk with rfl | rfl | rfl | rfl <;> simp [zsL]
  rw [applyAll_mem w zsL zsL_nodup k (cC 0) hmem, eval_cC, Nat.cast_zero]

theorem norm_baseW_le {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) : ∀ i, ‖baseW w i‖ ≤ 1 := by
  intro i
  by_cases hk : i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34
  · rw [baseW_small w hk, norm_zero]
    exact zero_le_one
  · push_neg at hk
    rw [baseW_of_ne w hk.1 hk.2.1 hk.2.2.1 hk.2.2.2]
    exact hw i

/-- The point and the base point are `ρ` apart if `u, Ω, e₁, e₂` are at most `ρ`. -/
theorem baseW_sub_le {w : ℕ → C7} {ρ : ℝ} (hρ : 0 ≤ ρ) (h31 : ‖w 31‖ ≤ ρ) (h32 : ‖w 32‖ ≤ ρ)
    (h33 : ‖w 33‖ ≤ ρ) (h34 : ‖w 34‖ ≤ ρ) : ∀ i, ‖w i - baseW w i‖ ≤ ρ := by
  intro i
  by_cases hk : i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34
  · rw [baseW_small w hk, sub_zero]
    rcases hk with rfl | rfl | rfl | rfl
    · exact h31
    · exact h32
    · exact h33
    · exact h34
  · push_neg at hk
    rw [baseW_of_ne w hk.1 hk.2.1 hk.2.2.1 hk.2.2.2, sub_self, norm_zero]
    exact hρ

theorem applyAll_mapZs (w : ℕ → C7) : ∀ (L : List (ℕ × QPoly)) (k : ℕ),
    k ≠ 31 → k ≠ 32 → k ≠ 33 → k ≠ 34 →
      applyAll w (L.map fun is => (is.1, zs is.2)) k = applyAll (baseW w) L k
  | [], k, h1, h2, h3, h4 => (baseW_of_ne w h1 h2 h3 h4).symm
  | (i, s) :: L, k, h1, h2, h3, h4 => by
    simp only [List.map_cons, applyAll]
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self, Function.update_self, eval_zs]
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
      exact applyAll_mapZs w L k h1 h2 h3 h4

/-- **The base point.** The substitutions at the base point, evaluated at the point, are the
substitutions evaluated at the base point. -/
theorem eval_exPart {F : FamData} (hsB : subsChk 2 30 (subsB F) = true)
    (hsN : subsChk 2 30 (subsN F) = true) (w : ℕ → C7) (p : QPoly) (hp : midChk p = true) :
    eval w (exPart F p) = eval (baseW w) (substAll (subsN F) (padC p)) := by
  rw [exPart, UProd.eval_substAll' w (subsB F) _ (subsChk_facts hsB).1,
    UProd.eval_substAll' (baseW w) (subsN F) _ (subsChk_facts hsN).1, eval_padC, eval_padC]
  refine eval_congr p fun t ht k hk => ?_
  have hm : (decide (t.1.length = 30) && decide (t.1.getD 0 0 = 0) &&
      decide (t.1.getD 1 0 = 0)) = true := List.all_eq_true.mp hp t ht
  rw [Bool.and_eq_true, Bool.and_eq_true] at hm
  have hl : t.1.length = 30 := of_decide_eq_true hm.1.1
  have hk30 : k < 30 := by
    by_contra hge
    exact hk (getD_of_length_le t.1 k (by omega))
  exact applyAll_mapZs w (subsN F) k (by omega) (by omega) (by omega) (by omega)

/-- A part of a polynomial whose monomials are those of the universal variables. -/
theorem midChk_sPart {P : QPoly} (h : midChk P = true) (k : ℕ) : midChk (sPart k P) = true :=
  List.all_eq_true.mpr fun t ht => List.all_eq_true.mp h t (List.mem_filter.mp ht).1

/-! ## The point of the universal calculator at a point of the chart -/

/-- The point of the universal calculator given by a point `w` of the chart, with the shifts
`(1, v)`. -/
def uvW (F : FamData) (w : ℕ → C7) : ℕ → C7 :=
  uval5 (w 30) (eval w F.b) (eval w F.d) 1 (eval w F.v) (eval w F.X) (eval w (famY F))

/-- The family with `c₁ = 1`; its substitutions are those of `F`. -/
def oneC (F : FamData) : FamData := ⟨F.X, F.Yc, F.b, F.d, F.v, cC 1, F.rho⟩

theorem subsN_oneC (F : FamData) : subsN (oneC F) = subsN F := rfl

theorem chartRep_self (F : FamData) (w : ℕ → C7) :
    ChartRep (oneC F) w (w 30) (eval w F.b) (eval w F.d) (eval w F.v) (eval w F.rho)
      (eval w F.X) (eval w (famY F)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  show eval w F.rho = eval w (cC 1) * eval w F.rho
  rw [eval_cC, Nat.cast_one, one_mul]

/-- The chain of substitutions at any point. -/
theorem eval_subsN_any {F : FamData} (hsN : subsChk 2 30 (subsN F) = true) (w : ℕ → C7)
    (p : QPoly) (hp : midChk p = true) :
    eval w (substAll (subsN F) (padC p)) = eval (uvW F w) p := by
  have hs : subsChk 2 30 (subsN (oneC F)) = true := by
    rw [subsN_oneC]
    exact hsN
  have h := eval_substN (chartRep_self F w) hs p hp
  rw [subsN_oneC] at h
  exact h

theorem uvW_rep {F : FamData} {w : ℕ → C7} {a b d v ρ X Y : C7}
    (hrep : ChartRep F w a b d v ρ X Y) : uvW F w = uval5 a b d 1 v X Y := by
  unfold uvW
  rw [hrep.ha, hrep.hb, hrep.hd, hrep.hv, hrep.hX, hrep.hY]

/-- The coordinates of the universal calculator are the substitutions of the chart. -/
theorem uvW_eq (F : FamData) (i : ℕ) (h1 : 2 ≤ i) (h2 : i < 30) :
    ∃ s, (i, s) ∈ subsN F ∧ ∀ w : ℕ → C7, uvW F w i = eval w s := by
  have hcases : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ (8 ≤ i ∧ i ≤ 18) ∨
      (19 ≤ i ∧ i ≤ 29) := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | h | h
  · refine ⟨famD F, memN2 F, fun w => ?_⟩
    rw [uvW, uv2, famD, eval_sub, eval_mul, eval_mul, famS22, famS11, eval_add, eval_add, yA,
      xC, eval_var]
    unfold hessDet
    ring
  · refine ⟨famS11 F, memN3 F, fun w => ?_⟩
    rw [uvW, uv3, famS11, eval_add]
  · refine ⟨neg F.b, memN4 F, fun w => ?_⟩
    rw [uvW, uv4, eval_neg]
  · refine ⟨famS22 F, memN5 F, fun w => ?_⟩
    rw [uvW, uv5, famS22, eval_add, yA, xC, eval_var]
  · refine ⟨cC 1, memN6 F, fun w => ?_⟩
    rw [uvW, uv6, eval_cC, Nat.cast_one]
  · refine ⟨F.v, memN7 F, fun w => ?_⟩
    rw [uvW, uv7]
  · refine ⟨evalPQ nvC (i - 8) F.X, ?_, fun w => ?_⟩
    · have e := memNP F (k := i - 8) (by omega)
      rw [show 8 + (i - 8) = i by omega] at e
      exact e
    · rw [uvW, uv_P _ _ _ _ _ _ _ h.1 h.2, eval_evalPQC]
  · refine ⟨evalPQ nvC (i - 19) (famY F), ?_, fun w => ?_⟩
    · have e := memNQ F (k := i - 19) (by omega)
      rw [show 19 + (i - 19) = i by omega] at e
      exact e
    · rw [uvW, uv_Q _ _ _ _ _ _ _ h.1 h.2, eval_evalPQC]

theorem uvW_out (F : FamData) (w : ℕ → C7) {i : ℕ} (h : i < 2 ∨ 29 < i) : uvW F w i = 0 := by
  rw [uvW, uv_out _ _ _ _ _ _ _ h]

/-- The point of the universal calculator is integral. -/
theorem norm_uvW_le {F : FamData} (hbase : baseF F = true) {w : ℕ → C7}
    (hw : ∀ i, ‖w i‖ ≤ 1) : ∀ i, ‖uvW F w i‖ ≤ 1 := by
  intro i
  by_cases hi : 2 ≤ i ∧ i < 30
  · obtain ⟨s, hs, he⟩ := uvW_eq F i hi.1 hi.2
    rw [he w]
    exact norm_eval_int hw s ((subsN_facts hbase) (i, s) hs).2
  · rw [uvW_out F w (by omega), norm_zero]
    exact zero_le_one

/-- At two integral points `ρ` apart, the points of the universal calculator are `ρ` apart. -/
theorem uvW_sub_le {F : FamData} (hbase : baseF F = true) {w w' : ℕ → C7} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hw' : ∀ i, ‖w' i‖ ≤ 1) (hd : ∀ i, ‖w i - w' i‖ ≤ ρ) :
    ∀ i, ‖uvW F w i - uvW F w' i‖ ≤ ρ := by
  intro i
  by_cases hi : 2 ≤ i ∧ i < 30
  · obtain ⟨s, hs, he⟩ := uvW_eq F i hi.1 hi.2
    rw [he w, he w']
    exact Iface22.norm_eval_sub_le hρ hw hw' hd s ((subsN_facts hbase) (i, s) hs).2
  · rw [uvW_out F w (by omega), uvW_out F w' (by omega), sub_zero, norm_zero]
    exact hρ

/-! ## The two chains -/

theorem LC_out : ∀ i ∈ LC, i < 2 ∨ 30 ≤ i := by
  intro i hi
  simp [LC] at hi
  omega

theorem rPart_eq (F : FamData) (p : QPoly) :
    rPart F p = substAllK 35 31 LC (subsN F) (startK 35 31 LC (padC p)) := by
  unfold rPart
  with_reducible rfl

/-- **A chain of `Trunc23`.** The pair computed for `p` is within `δ` of `p` at the point of the
universal calculator. -/
theorem approx_rPart {F : FamData} {w : ℕ → C7} {ε δ r : ℝ} (hb : Bnd w LC 35 31 ε δ r)
    (hbase : baseF F = true) {p : QPoly} (hp : midChk p = true) (hpi : intOK (padC p) = true)
    (hst : startOK p = true) (hfl : (rPart F p).2 = true) :
    ‖eval w (rPart F p).1.1 + eval w (rPart F p).1.2 - eval (uvW F w) p‖ ≤ δ := by
  obtain ⟨hsN, -, -, -, -⟩ := baseF_facts hbase
  have hS := subsN_facts hbase
  have hS' : ∀ is ∈ subsN F, ((2 ≤ is.1 ∧ is.1 < 30) ∧
      ∀ t ∈ is.2, ∀ k, 2 ≤ k → k < 30 → t.1.getD k 0 = 0) := fun is his => (hS is his).1
  have hot : (35 : ℕ) < 2 ∨ 30 ≤ 35 := Or.inr (by norm_num)
  have hou : (31 : ℕ) < 2 ∨ 30 ≤ 31 := Or.inr (by norm_num)
  rw [rPart_eq] at hfl ⊢
  have hst' : pairOK LC (startK 35 31 LC (padC p)) = true := hst
  have h1 := approx_substAllK hb LC_out hot hou (subsN F) (startK 35 31 LC (padC p)) hS hst' hfl
  have hb2 := hb.apply LC_out hot hou (subsN F) fun is his => ⟨(hS is his).1.1, (hS is his).2⟩
  have h2 := approx_startK hb2 (padC p) hpi
  have e1 : eval (applyAll w (subsN F)) (padC p) = eval (uvW F w) p := by
    rw [← UProd.eval_substAll' w (subsN F) (padC p) hS']
    exact eval_subsN_any hsN w p hp
  have e2 : eval (applyAll w (subsN F)) (startK 35 31 LC (padC p)).1 =
      eval w (substAll (subsN F) (startK 35 31 LC (padC p)).1) :=
    (UProd.eval_substAll' w (subsN F) _ hS').symm
  have e3 : eval (applyAll w (subsN F)) (startK 35 31 LC (padC p)).2 =
      eval w (substAll (subsN F) (startK 35 31 LC (padC p)).2) :=
    (UProd.eval_substAll' w (subsN F) _ hS').symm
  rw [e1, e2, e3] at h2
  have e : eval w (substAllK 35 31 LC (subsN F) (startK 35 31 LC (padC p))).1.1 +
      eval w (substAllK 35 31 LC (subsN F) (startK 35 31 LC (padC p))).1.2 -
      eval (uvW F w) p =
      (eval w (substAllK 35 31 LC (subsN F) (startK 35 31 LC (padC p))).1.1 +
        eval w (substAllK 35 31 LC (subsN F) (startK 35 31 LC (padC p))).1.2 -
        (eval w (substAll (subsN F) (startK 35 31 LC (padC p)).1) +
          eval w (substAll (subsN F) (startK 35 31 LC (padC p)).2))) +
      -(eval (uvW F w) p - (eval w (substAll (subsN F) (startK 35 31 LC (padC p)).1) +
          eval w (substAll (subsN F) (startK 35 31 LC (padC p)).2))) := by ring
  rw [e]
  refine nle_add h1 ?_
  rw [norm_neg]
  exact h2

/-! ## The checks of one equation -/

theorem oneJ_fst (F : FamData) (j : ℕ) :
    (oneJ F j).1 = (postM (qOf F j (rPart F (get tops j)).1 (rPart F (get subs j)).1
      (exPart F (get tops j)) (exPart F (get subs j)))).1 := by
  unfold oneJ
  with_reducible rfl

theorem oneJ_snd (F : FamData) (j : ℕ) :
    (oneJ F j).2 = (midChk (psiL j) && sdegChk (psiL j) j && exChk F (psiL j) j &&
      midChk (get tops j) && midChk (get subs j) && intOK (padC (get tops j)) &&
      intOK (padC (get subs j)) && startOK (get tops j) && startOK (get subs j) &&
      (rPart F (get tops j)).2 && (rPart F (get subs j)).2 &&
      (postM (qOf F j (rPart F (get tops j)).1 (rPart F (get subs j)).1
        (exPart F (get tops j)) (exPart F (get subs j)))).2) := by
  unfold oneJ
  with_reducible rfl

theorem oneJ_facts {F : FamData} {j : ℕ} (h : (oneJ F j).2 = true) :
    midChk (psiL j) = true ∧ sdegChk (psiL j) j = true ∧ exChk F (psiL j) j = true ∧
      midChk (get tops j) = true ∧ midChk (get subs j) = true ∧
      intOK (padC (get tops j)) = true ∧ intOK (padC (get subs j)) = true ∧
      startOK (get tops j) = true ∧ startOK (get subs j) = true ∧
      (rPart F (get tops j)).2 = true ∧ (rPart F (get subs j)).2 = true ∧
      (postM (qOf F j (rPart F (get tops j)).1 (rPart F (get subs j)).1
        (exPart F (get tops j)) (exPart F (get subs j)))).2 = true := by
  rw [oneJ_snd] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem baseM_facts {F : FamData} (h : baseM F = true) :
    baseF F = true ∧ subsChk 2 30 (subsB F) = true ∧ intOK (zsR F.rho) = true := by
  unfold baseM at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## The exact family -/

theorem eval_zeroTW {e : QPoly} (h : zeroTW e = true) {w : ℕ → C7} (hTW : w 0 * w 26 = 1)
    (h1 : w 1 = w 26) : eval w e = 0 := by
  have h0 : cancelXW (substVar 1 (xC 26) e) = [] := List.isEmpty_iff.mp h
  have e1 := UProd.eval_cancelXW w hTW (substVar 1 (xC 26) e)
  rw [h0, eval_nil, eval_substVar, xC, eval_var, ← h1, Function.update_eq_self] at e1
  exact e1.symm

theorem eval_foldr_add (w : ℕ → C7) : ∀ L : List QPoly, eval w (L.foldr add []) = (L.map (eval w)).sum
  | [] => by simp
  | p :: L => by rw [List.foldr_cons, eval_add, eval_foldr_add w L, List.map_cons, List.sum_cons]

theorem list_sum_range (g : ℕ → C7) : ∀ n : ℕ, ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range g n,
      Finset.sum_range_succ]
    simp

theorem eval_exSum (F : FamData) (P : QPoly) (j : ℕ) (w : ℕ → C7) :
    eval w (exSum F P j) =
      ∑ k ∈ Finset.range (j + 1 + 1), w 35 ^ (j + 1 - k) * eval w (exPart F (sPart k P)) := by
  rw [exSum, eval_foldr_add, List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply]
  rw [eval_mul, eval_pow, zTh, xC, eval_var]

theorem qOf_ne {j : ℕ} (hj : j ≠ 1) (F : FamData) (rt rs : QPoly × QPoly) (eT eS : QPoly) :
    qOf F j rt rs eT eS = add (sub (add rt.1 rt.2) eT) (mul zTh (sub (add rs.1 rs.2) eS)) := by
  simp only [qOf, if_neg hj]

theorem qOf_one (F : FamData) (rt rs : QPoly × QPoly) (eT eS : QPoly) :
    qOf F 1 rt rs eT eS = sub (mul F.c1 (add (sub (add rt.1 rt.2) eT)
      (mul zTh (sub (add rs.1 rs.2) eS))))
      (sub (mul F.rho (pow nvC (famD F) 3)) (mul (zsR F.rho) (pow nvC (zs (famD F)) 3))) := by
  unfold qOf
  exact if_pos rfl

/-! ## One equation at a point -/

/-- **One equation at a point of the chart.** The point `w` represents the place (`ChartRep`),
`θ = w₃₅` with `θ B = 1`, `θ C = v`, `‖θ‖ ≤ 1/7`; the chains are accurate to `δ` (`Bnd`); the
point and the base point are `ρ'` apart, with `‖θ‖² ρ' ≤ δ`. If the equation of order `j` holds
at the place (`Ψⱼ = 0`, or `θ² Ψ₁ = ρ 𝔇³`), then `qOf` is at most `δ` at the point. -/
theorem eqM_small {F : FamData} (hbM : baseM F = true) {j : ℕ} (hj : j ∈ [1, 2, 3, 4, 5])
    (hone : (oneJ F j).2 = true) {w : ℕ → C7} {a b d B C v ρ X Y θ : C7} {ε δ r ρ' : ℝ}
    (hrep : ChartRep F w a b d v ρ X Y) (hb : Bnd w LC 35 31 ε δ r) (hw35 : w 35 = θ)
    (hθB : θ * B = 1) (hθC : θ * C = v) (hθ7 : ‖θ‖ ≤ 1 / 7) (hρ' : 0 ≤ ρ')
    (hwB : ∀ i, ‖w i - baseW w i‖ ≤ ρ') (hlow : ‖θ‖ ^ 2 * ρ' ≤ δ)
    (hTW : w 0 * w 26 = 1) (h1W : w 1 = w 26)
    (hE : j ≠ 1 → eval (uval5 a b d B C X Y) (get Psi5s j) = 0)
    (hE1 : j = 1 →
      θ ^ 2 * eval (uval5 a b d B C X Y) (get Psi5s 1) = ρ * hessDet a b d X Y ^ 3) :
    ‖eval w (qOf F j (rPart F (get tops j)).1 (rPart F (get subs j)).1 (exPart F (get tops j))
      (exPart F (get subs j)))‖ ≤ δ := by
  obtain ⟨hbase, hsB, -⟩ := baseM_facts hbM
  obtain ⟨hsN, -, hc1, -, -⟩ := baseF_facts hbase
  obtain ⟨cP, sP, eP, mT, mS, iT, iS, stT, stS, fT, fS, -⟩ := oneJ_facts hone
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
    exact hj
  have hw : ∀ i, ‖w i‖ ≤ 1 := hb.hw
  have hδ0 : 0 ≤ δ := hb.hδ0
  have hwBi : ∀ i, ‖baseW w i‖ ≤ 1 := norm_baseW_le hw
  -- the two points of the universal calculator
  have hU : uvW F w = uval5 a b d 1 v X Y := uvW_rep hrep
  obtain ⟨UB, hUB⟩ : ∃ UB : ℕ → C7, UB = uvW F (baseW w) := ⟨_, rfl⟩
  have hBa : baseW w 30 = a := by
    rw [baseW_of_ne w (by norm_num) (by norm_num) (by norm_num) (by norm_num), hrep.ha]
  obtain ⟨wb0, hwb0⟩ : ∃ wb0 : ℕ → C7, wb0 = uval5 a (eval (baseW w) F.b) (eval (baseW w) F.d) B
      (B * eval (baseW w) F.v) (eval (baseW w) F.X) (eval (baseW w) (famY F)) := ⟨_, rfl⟩
  have hsc : scaleBC θ (uval5 a b d B C X Y) = uval5 a b d 1 v X Y := by
    rw [scaleBC_uval5, hθB, hθC]
  have hscB : scaleBC θ wb0 = UB := by
    rw [hwb0, scaleBC_uval5, hθB, ← mul_assoc, hθB, one_mul, hUB, uvW, hBa]
  -- the chain at the base point
  have eB : ∀ p, midChk p = true → eval w (exPart F p) = eval UB p := fun p hp => by
    rw [eval_exPart hsB hsN w p hp, eval_subsN_any hsN (baseW w) p hp, hUB]
  -- the parts of shift degree `j + 1` and `j` are `topⱼ`, `subⱼ`
  obtain ⟨pT, pS⟩ := Lead5.part_facts Top5.top5_split.1 hj
  have hT : ∀ v' : ℕ → C7, eval v' (sPart (j + 1) (get Psi5s j)) = eval v' (get tops j) := by
    intro v'
    have e := congrArg (eval v') pT
    rw [eval_sub, eval_nil] at e
    exact sub_eq_zero.mp e
  have hS : ∀ v' : ℕ → C7, eval v' (sPart j (get Psi5s j)) = eval v' (get subs j) := by
    intro v'
    have e := congrArg (eval v') pS
    rw [eval_sub, eval_nil] at e
    exact sub_eq_zero.mp e
  -- the three parts at the point and at the base point
  have hdeg : ∀ t ∈ get Psi5s j, sdeg t.1 ≤ j + 1 := fun t ht => (Lead5.term_facts hj' t ht).1
  have hsplit := scaled_split θ (uval5 a b d B C X Y) j (get Psi5s j) hdeg
  rw [hsc, hT, hS, ← hU] at hsplit
  have hsplitB := scaled_split θ wb0 j (get Psi5s j) hdeg
  rw [hscB, hT, hS] at hsplitB
  -- the exact family
  have hex0 : eval w (exEq F (psiL j) j) = 0 := eval_zeroTW eP hTW h1W
  have hdegL : ∀ t ∈ psiL j, sdeg t.1 ≤ j + 1 := fun t ht =>
    of_decide_eq_true (List.all_eq_true.mp sP t ht)
  have hexS : eval w (exSum F (psiL j) j) = θ ^ (j + 1) * eval wb0 (get Psi5s j) := by
    rw [eval_exSum, hw35, ← eval_psiL (K := C7) hj, scaled_sum θ wb0 j (psiL j) hdegL, hscB]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eB _ (midChk_sPart cP k)]
  -- the two chains
  obtain ⟨RT, hRT⟩ : ∃ RT : C7, RT = eval w (rPart F (get tops j)).1.1 +
      eval w (rPart F (get tops j)).1.2 := ⟨_, rfl⟩
  obtain ⟨RS, hRS⟩ : ∃ RS : C7, RS = eval w (rPart F (get subs j)).1.1 +
      eval w (rPart F (get subs j)).1.2 := ⟨_, rfl⟩
  have haT := approx_rPart hb hbase mT iT stT fT
  rw [← hRT] at haT
  have haS := approx_rPart hb hbase mS iS stS fS
  rw [← hRS] at haS
  -- the rest is Lipschitz
  have hlowd := lowS_sub_le hρ' (norm_uvW_le hbase hw) (norm_uvW_le hbase hwBi)
    (uvW_sub_le hbase hρ' hw hwBi hwB) hθ7 hj'
  rw [← hUB] at hlowd
  -- the errors
  have key : ‖(RT - eval (uvW F w) (get tops j)) + θ * (RS - eval (uvW F w) (get subs j)) +
      -(lowS θ (uvW F w) j (get Psi5s j) - lowS θ UB j (get Psi5s j))‖ ≤ δ := by
    refine nle_add (nle_add haT ?_) ?_
    · rw [norm_mul]
      calc ‖θ‖ * ‖RS - eval (uvW F w) (get subs j)‖ ≤ 1 * δ :=
            mul_le_mul (hθ7.trans (by norm_num)) haS (norm_nonneg _) zero_le_one
        _ = δ := one_mul δ
    · rw [norm_neg]
      exact hlowd.trans hlow
  -- the value of the computed equation
  have eT : eval w (exPart F (get tops j)) = eval UB (get tops j) := eB _ mT
  have eS : eval w (exPart F (get subs j)) = eval UB (get subs j) := eB _ mS
  have hq0 : eval w (add (sub (add (rPart F (get tops j)).1.1 (rPart F (get tops j)).1.2)
      (exPart F (get tops j))) (mul zTh (sub (add (rPart F (get subs j)).1.1
        (rPart F (get subs j)).1.2) (exPart F (get subs j))))) =
      (RT - eval UB (get tops j)) + θ * (RS - eval UB (get subs j)) := by
    rw [eval_add, eval_sub, eval_add, eval_mul, eval_sub, eval_add, zTh, xC, eval_var, hw35, eT,
      eS, hRT, hRS]
  by_cases hj1 : j = 1
  · -- the first equation
    subst hj1
    have hq1 : eval w (qOf F 1 (rPart F (get tops 1)).1 (rPart F (get subs 1)).1
        (exPart F (get tops 1)) (exPart F (get subs 1))) =
        eval w F.c1 * ((RT - eval UB (get tops 1)) + θ * (RS - eval UB (get subs 1))) -
          (eval w F.rho * hessDet a b d X Y ^ 3 -
            eval w (zsR F.rho) * eval w (zs (famD F)) ^ 3) := by
      rw [qOf_one, eval_sub, eval_mul, hq0, eval_sub, eval_mul, eval_mul, eval_pow, eval_pow,
        hrep.D]
    have hexc : eval w F.c1 * (θ ^ (1 + 1) * eval wb0 (get Psi5s 1)) -
        eval w (zsR F.rho) * eval w (zs (famD F)) ^ 3 = 0 := by
      rw [← hexS]
      have e := hex0
      rw [exEq, if_pos rfl, eval_sub, eval_mul, eval_mul, eval_pow] at e
      exact e
    have hrho : eval w F.rho = eval w F.c1 * ρ := hrep.hrho
    have hE1' := hE1 rfl
    have hc1n : ‖eval w F.c1‖ ≤ 1 := norm_eval_int hw F.c1 hc1
    have heq : eval w F.c1 * ((RT - eval UB (get tops 1)) + θ * (RS - eval UB (get subs 1))) -
        (eval w F.rho * hessDet a b d X Y ^ 3 -
          eval w (zsR F.rho) * eval w (zs (famD F)) ^ 3) =
        eval w F.c1 * ((RT - eval (uvW F w) (get tops 1)) +
          θ * (RS - eval (uvW F w) (get subs 1)) +
          -(lowS θ (uvW F w) 1 (get Psi5s 1) - lowS θ UB 1 (get Psi5s 1))) := by
      linear_combination (-(eval w F.c1)) * hsplit + eval w F.c1 * hsplitB - hexc +
        eval w F.c1 * hE1' - hessDet a b d X Y ^ 3 * hrho
    rw [hq1, heq, norm_mul]
    calc ‖eval w F.c1‖ * ‖(RT - eval (uvW F w) (get tops 1)) +
          θ * (RS - eval (uvW F w) (get subs 1)) +
          -(lowS θ (uvW F w) 1 (get Psi5s 1) - lowS θ UB 1 (get Psi5s 1))‖ ≤ 1 * δ :=
          mul_le_mul hc1n key (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ
  · -- the equations of order `2, …, 5`
    have hq : eval w (qOf F j (rPart F (get tops j)).1 (rPart F (get subs j)).1
        (exPart F (get tops j)) (exPart F (get subs j))) =
        (RT - eval UB (get tops j)) + θ * (RS - eval UB (get subs j)) := by
      rw [qOf_ne hj1, hq0]
    have h0 : θ ^ (j + 1) * eval (uval5 a b d B C X Y) (get Psi5s j) = 0 := by
      rw [hE hj1, mul_zero]
    have hB0 : θ ^ (j + 1) * eval wb0 (get Psi5s j) = 0 := by
      rw [← hexS]
      have e := hex0
      rw [exEq, if_neg hj1] at e
      exact e
    have heq : (RT - eval UB (get tops j)) + θ * (RS - eval UB (get subs j)) =
        (RT - eval (uvW F w) (get tops j)) + θ * (RS - eval (uvW F w) (get subs j)) +
          -(lowS θ (uvW F w) j (get Psi5s j) - lowS θ UB j (get Psi5s j)) := by
      linear_combination hsplitB - hsplit + h0 - hB0
    rw [hq, heq]
    exact key

/-! ## Dividing by the scale -/

theorem postM_fst (q : QPoly) :
    (postM q).1 = toGM ((startK 35 31 L2M (cancelXW (substVar 1 (xC 26) q))).1 ++
      (startK 35 31 L2M (cancelXW (substVar 1 (xC 26) q))).2) := by
  unfold postM
  with_reducible rfl

theorem postM_snd (q : QPoly) :
    (postM q).2 = (intOK (cancelXW (substVar 1 (xC 26) q)) &&
      len36 (cancelXW (substVar 1 (xC 26) q)) && varsOK vsM (cancelXW (substVar 1 (xC 26) q)) &&
      shape0 (startK 35 31 L2M (cancelXW (substVar 1 (xC 26) q))).1 &&
      intOK (toGM ((startK 35 31 L2M (cancelXW (substVar 1 (xC 26) q))).1 ++
        (startK 35 31 L2M (cancelXW (substVar 1 (xC 26) q))).2))) := by
  unfold postM
  with_reducible rfl

theorem evalMon_upd1 {w : ℕ → C7} {om : C7} (m : Mon) (h : m.getD 1 0 = 0) :
    evalMon (Function.update w 1 om) m = evalMon w m :=
  Univ.evalMon_congr m fun k hk => by
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact hk h
    exact Function.update_of_ne hk1 om w

/-- **One term divided by the scale.** -/
theorem gm_term {w : ℕ → C7} {sc om : C7} (hO : sc * om = w 32) (h3 : sc * w 3 = w 33)
    (h4 : sc * w 4 = w 34) (h5 : sc * w 5 = w 29) (h6 : sc * w 6 = w 35 * w 31)
    (m : Mon) (hlen : m.length = 36) (hv : ∀ k, m.getD k 0 ≠ 0 → k ∈ vsM)
    (hs : (m.getD 35 0 = 1 ∧ m.getD 31 0 = 1 ∧ sdegL L2M m = 0) ∨
      (m.getD 35 0 = 0 ∧ m.getD 31 0 = 0 ∧ sdegL L2M m = 1)) :
    sc * evalMon (Function.update w 1 om) (gmMon m) = evalMon w m := by
  have hz : ∀ k, k ∉ vsM → m.getD k 0 = 0 := fun k hk => by
    by_contra h
    exact hk (hv k h)
  have z1 : m.getD 1 0 = 0 := hz 1 (by simp [vsM])
  have z3 : m.getD 3 0 = 0 := hz 3 (by simp [vsM])
  have z4 : m.getD 4 0 = 0 := hz 4 (by simp [vsM])
  have z5 : m.getD 5 0 = 0 := hz 5 (by simp [vsM])
  have z6 : m.getD 6 0 = 0 := hz 6 (by simp [vsM])
  have hsd : sdegL L2M m = m.getD 32 0 + (m.getD 33 0 + (m.getD 34 0 + m.getD 29 0)) := by
    unfold sdegL L2M
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases hs with ⟨h35, h31, h0⟩ | ⟨h35, h31, h1⟩
  · -- `θ u ↦ ν₄`
    have hg : gmMon m = ((m.set 35 0).set 31 0).set 6 1 := by
      unfold gmMon
      rw [if_pos h35]
    have l1 : ((m.set 35 0).set 31 0).length = 36 := by
      rw [length_set', length_set', hlen]
    have g6 : ((m.set 35 0).set 31 0).getD 6 0 = 0 := by
      rw [getD_set_ne _ 31 6 0 (by norm_num), getD_set_ne _ 35 6 0 (by norm_num)]
      exact z6
    have g1 : ((m.set 35 0).set 31 0).getD 1 0 = 0 := by
      rw [getD_set_ne _ 31 1 0 (by norm_num), getD_set_ne _ 35 1 0 (by norm_num)]
      exact z1
    have g31 : (m.set 35 0).getD 31 0 = 1 := by
      rw [getD_set_ne _ 35 31 0 (by norm_num)]
      exact h31
    rw [hg, evalMon_set_one _ _ 6 (by omega) g6, Function.update_of_ne (by decide : (6 : ℕ) ≠ 1),
      evalMon_upd1 _ g1, evalMon_one w m 35 h35, evalMon_one w (m.set 35 0) 31 g31]
    linear_combination evalMon w ((m.set 35 0).set 31 0) * h6
  · have hcase : m.getD 32 0 = 1 ∨ (m.getD 32 0 = 0 ∧ m.getD 33 0 = 1) ∨
        (m.getD 32 0 = 0 ∧ m.getD 33 0 = 0 ∧ m.getD 34 0 = 1) ∨
        (m.getD 32 0 = 0 ∧ m.getD 33 0 = 0 ∧ m.getD 34 0 = 0 ∧ m.getD 29 0 = 1) := by
      omega
    have n35 : ¬ m.getD 35 0 = 1 := by omega
    rcases hcase with h32 | ⟨h32, h33⟩ | ⟨h32, h33, h34⟩ | ⟨h32, h33, h34, h29⟩
    · -- `Ω ↦ ω`
      have hg : gmMon m = (m.set 32 0).set 1 1 := by
        unfold gmMon
        rw [if_neg n35, if_pos h32]
      have g1 : (m.set 32 0).getD 1 0 = 0 := by
        rw [getD_set_ne _ 32 1 0 (by norm_num)]
        exact z1
      rw [hg, evalMon_set_one _ _ 1 (by rw [length_set']; omega) g1, Function.update_self,
        evalMon_upd1 _ g1, evalMon_one w m 32 h32]
      linear_combination evalMon w (m.set 32 0) * hO
    · -- `e₁ ↦ ν₁`
      have hg : gmMon m = (m.set 33 0).set 3 1 := by
        unfold gmMon
        rw [if_neg n35, if_neg (show ¬ m.getD 32 0 = 1 by omega), if_pos h33]
      have g1 : (m.set 33 0).getD 1 0 = 0 := by
        rw [getD_set_ne _ 33 1 0 (by norm_num)]
        exact z1
      have g3 : (m.set 33 0).getD 3 0 = 0 := by
        rw [getD_set_ne _ 33 3 0 (by norm_num)]
        exact z3
      rw [hg, evalMon_set_one _ _ 3 (by rw [length_set']; omega) g3,
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 1), evalMon_upd1 _ g1,
        evalMon_one w m 33 h33]
      linear_combination evalMon w (m.set 33 0) * h3
    · -- `e₂ ↦ ν₂`
      have hg : gmMon m = (m.set 34 0).set 4 1 := by
        unfold gmMon
        rw [if_neg n35, if_neg (show ¬ m.getD 32 0 = 1 by omega),
          if_neg (show ¬ m.getD 33 0 = 1 by omega), if_pos h34]
      have g1 : (m.set 34 0).getD 1 0 = 0 := by
        rw [getD_set_ne _ 34 1 0 (by norm_num)]
        exact z1
      have g4 : (m.set 34 0).getD 4 0 = 0 := by
        rw [getD_set_ne _ 34 4 0 (by norm_num)]
        exact z4
      rw [hg, evalMon_set_one _ _ 4 (by rw [length_set']; omega) g4,
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 1), evalMon_upd1 _ g1,
        evalMon_one w m 34 h34]
      linear_combination evalMon w (m.set 34 0) * h4
    · -- `e₃ ↦ ν₃`
      have hg : gmMon m = (m.set 29 0).set 5 1 := by
        unfold gmMon
        rw [if_neg n35, if_neg (show ¬ m.getD 32 0 = 1 by omega),
          if_neg (show ¬ m.getD 33 0 = 1 by omega), if_neg (show ¬ m.getD 34 0 = 1 by omega)]
      have g1 : (m.set 29 0).getD 1 0 = 0 := by
        rw [getD_set_ne _ 29 1 0 (by norm_num)]
        exact z1
      have g5 : (m.set 29 0).getD 5 0 = 0 := by
        rw [getD_set_ne _ 29 5 0 (by norm_num)]
        exact z5
      rw [hg, evalMon_set_one _ _ 5 (by rw [length_set']; omega) g5,
        Function.update_of_ne (by decide : (5 : ℕ) ≠ 1), evalMon_upd1 _ g1,
        evalMon_one w m 29 h29]
      linear_combination evalMon w (m.set 29 0) * h5

/-- **A polynomial divided by the scale.** -/
theorem sc_eval_gm {w : ℕ → C7} {sc om : C7} (hO : sc * om = w 32) (h3 : sc * w 3 = w 33)
    (h4 : sc * w 4 = w 34) (h5 : sc * w 5 = w 29) (h6 : sc * w 6 = w 35 * w 31) :
    ∀ p : QPoly, (∀ t ∈ p, t.1.length = 36 ∧ (∀ k, t.1.getD k 0 ≠ 0 → k ∈ vsM) ∧
      ((t.1.getD 35 0 = 1 ∧ t.1.getD 31 0 = 1 ∧ sdegL L2M t.1 = 0) ∨
        (t.1.getD 35 0 = 0 ∧ t.1.getD 31 0 = 0 ∧ sdegL L2M t.1 = 1))) →
      sc * eval (Function.update w 1 om) (p.map fun t => (gmMon t.1, t.2)) = eval w p
  | [], _ => by simp
  | (m, c) :: p, h => by
    simp only [List.map_cons]
    rw [eval_cons, eval_cons, mul_add,
      sc_eval_gm hO h3 h4 h5 h6 p fun t ht => h t (List.mem_cons_of_mem _ ht)]
    obtain ⟨hl, hv, hs⟩ := h (m, c) (by simp)
    rw [← gm_term hO h3 h4 h5 h6 m hl hv hs]
    ring

/-- The variables of a monomial of a polynomial with `varsOK`. -/
theorem vars_of_varsOK {vs : List ℕ} {p : QPoly} (hp : varsOK vs p = true) {t : Mon × ℚ}
    (ht : t ∈ p) : ∀ k, t.1.getD k 0 ≠ 0 → k ∈ vs := by
  intro k hk
  have h1 : ((List.range t.1.length).all fun k =>
      decide (t.1.getD k 0 = 0) || vs.contains k) = true := List.all_eq_true.mp hp t ht
  have hlt : k < t.1.length := by
    by_contra hge
    exact hk (getD_of_length_le t.1 k (by omega))
  have h2 : (decide (t.1.getD k 0 = 0) || vs.contains k) = true :=
    List.all_eq_true.mp h1 k (List.mem_range.mpr hlt)
  rw [Bool.or_eq_true] at h2
  rcases h2 with h3 | h3
  · exact absurd (of_decide_eq_true h3) hk
  · simpa using h3

/-- **The equation divided by the scale.** If the equation `q` is at most `δ` at the point of the
chart, then the scale times the first component of `postM q` is at most `δ` at the scaled point
(`ω` at the place `1`). -/
theorem GM_small {q : QPoly} (hpost : (postM q).2 = true) {w : ℕ → C7} {ε δ r : ℝ}
    (hb : Bnd w L2M 35 31 ε δ r) (hTW : w 0 * w 26 = 1) (h1W : w 1 = w 26) {sc om : C7}
    (hO : sc * om = w 32) (h3 : sc * w 3 = w 33) (h4 : sc * w 4 = w 34) (h5 : sc * w 5 = w 29)
    (h6 : sc * w 6 = w 35 * w 31) (hq : ‖eval w q‖ ≤ δ) :
    ‖sc * eval (Function.update w 1 om) (postM q).1‖ ≤ δ := by
  rw [postM_snd] at hpost
  simp only [Bool.and_eq_true] at hpost
  obtain ⟨⟨⟨⟨hint, hlen⟩, hvars⟩, hsh⟩, -⟩ := hpost
  obtain ⟨RW, hRW⟩ : ∃ RW, RW = cancelXW (substVar 1 (xC 26) q) := ⟨_, rfl⟩
  rw [← hRW] at hint hlen hvars hsh
  have eRW : eval w RW = eval w q := by
    rw [hRW, UProd.eval_cancelXW w hTW, eval_substVar, xC, eval_var, ← h1W,
      Function.update_eq_self]
  have hst := approx_startK hb RW hint
  have e1 : (startK 35 31 L2M RW).1 = filt (keep0 35 31) (partL L2M 0 RW) := rfl
  have e2 : (startK 35 31 L2M RW).2 = filt (keep1 35 31) (partL L2M 1 RW) := rfl
  have hterm : ∀ t ∈ (startK 35 31 L2M RW).1 ++ (startK 35 31 L2M RW).2,
      t.1.length = 36 ∧ (∀ k, t.1.getD k 0 ≠ 0 → k ∈ vsM) ∧
      ((t.1.getD 35 0 = 1 ∧ t.1.getD 31 0 = 1 ∧ sdegL L2M t.1 = 0) ∨
        (t.1.getD 35 0 = 0 ∧ t.1.getD 31 0 = 0 ∧ sdegL L2M t.1 = 1)) := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · have hs0 : (t.1.getD 35 0 == 1 && t.1.getD 31 0 == 1) = true :=
        List.all_eq_true.mp hsh t h
      rw [e1] at h
      have h' := List.mem_filter.mp h
      have h'' := List.mem_filter.mp h'.1
      have hl : (t.1.length == 36) = true := List.all_eq_true.mp hlen t h''.1
      simp only [Bool.and_eq_true, beq_iff_eq] at hs0
      refine ⟨by simpa using hl, vars_of_varsOK hvars h''.1, Or.inl ⟨hs0.1, hs0.2, ?_⟩⟩
      exact of_decide_eq_true h''.2
    · rw [e2] at h
      have h' := List.mem_filter.mp h
      have h'' := List.mem_filter.mp h'.1
      have hl : (t.1.length == 36) = true := List.all_eq_true.mp hlen t h''.1
      have hk : keep1 35 31 t.1 = true := h'.2
      unfold keep1 at hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      refine ⟨by simpa using hl, vars_of_varsOK hvars h''.1, Or.inr ⟨hk.1, hk.2, ?_⟩⟩
      exact of_decide_eq_true h''.2
  have key := sc_eval_gm (om := om) hO h3 h4 h5 h6 _ hterm
  rw [postM_fst, ← hRW, toGM, eval_normalize, key, eval_append]
  have e : eval w (startK 35 31 L2M RW).1 + eval w (startK 35 31 L2M RW).2 =
      eval w RW + -(eval w RW - (eval w (startK 35 31 L2M RW).1 +
        eval w (startK 35 31 L2M RW).2)) := by ring
  rw [e, eRW]
  refine nle_add hq ?_
  rw [norm_neg]
  rw [eRW] at hst
  exact hst

/-! ## The fibre at a place -/

/-- The five equations of a family divided by the scale. -/
def mixG (F : FamData) : G5 :=
  ⟨(oneJ F 1).1, (oneJ F 2).1, (oneJ F 3).1, (oneJ F 4).1, (oneJ F 5).1⟩

/-- `mixAll` is the conjunction of the checks and of the census. -/
theorem mixAll_eq (dual : Bool) (F : FamData) (fibs : List (ℕ × ℕ)) :
    mixAll dual F fibs = (baseM F && (oneJ F 1).2 && (oneJ F 2).2 && (oneJ F 3).2 &&
      (oneJ F 4).2 && (oneJ F 5).2 && censusG dual (mixG F) (famDc F) fibs) := rfl

theorem mixAll_facts {dual : Bool} {F : FamData} {fibs : List (ℕ × ℕ)}
    (h : mixAll dual F fibs = true) :
    baseM F = true ∧ (oneJ F 1).2 = true ∧ (oneJ F 2).2 = true ∧ (oneJ F 3).2 = true ∧
      (oneJ F 4).2 = true ∧ (oneJ F 5).2 = true ∧
      censusG dual (mixG F) (famDc F) fibs = true := by
  rw [mixAll_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

theorem census_fibM {dual : Bool} {G : G5} {Dc : QPoly} {fibs : List (ℕ × ℕ)}
    (h : censusG dual G Dc fibs = true) {a0 f0 : ℕ} (hf : (a0, f0) ∈ fibs) :
    fibChkN dual G Dc a0 f0 = true :=
  List.all_eq_true.mp h (a0, f0) hf

theorem mixG_g1 (F : FamData) : (mixG F).g1 = (oneJ F 1).1 := by
  unfold mixG
  with_reducible rfl
theorem mixG_g2 (F : FamData) : (mixG F).g2 = (oneJ F 2).1 := by
  unfold mixG
  with_reducible rfl
theorem mixG_g3 (F : FamData) : (mixG F).g3 = (oneJ F 3).1 := by
  unfold mixG
  with_reducible rfl
theorem mixG_g4 (F : FamData) : (mixG F).g4 = (oneJ F 4).1 := by
  unfold mixG
  with_reducible rfl
theorem mixG_g5 (F : FamData) : (mixG F).g5 = (oneJ F 5).1 := by
  unfold mixG
  with_reducible rfl

/-- **The polynomials of the fibre at the residue point.** The point of the chart represents the
place, `θ B = 1`, `θ C = v` with `‖θ‖, ‖u‖ ≤ 1/7`; the small coordinates `Ω, e₁, e₂, e₃, θu` are
`sc` times integral numbers `ω, z₁, …, z₄`; the five equations hold at the place. Replace `a`, `u`
and the `zᵢ` by their residues (`u ≡ 0`), and put `ω` at the place `1`: at this point the five
polynomials of the fibre are small and `D` is a unit. -/
theorem fibreM_small {dual : Bool} {F : FamData} {fibs : List (ℕ × ℕ)}
    (hall : mixAll dual F fibs = true)
    {T W sc z1 z2 z3 z4 e3 a u Om e1 e2 θ om b d B C v ρ X Y : C7}
    (hrep : ChartRep F (wN T W sc z1 z2 z3 z4 e3 a u Om e1 e2 θ) a b d v ρ X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1) (ha : ‖a‖ ≤ 1) (hθB : θ * B = 1) (hθC : θ * C = v)
    (hθ7 : ‖θ‖ ≤ 1 / 7) (hu7 : ‖u‖ ≤ 1 / 7) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1)
    (hom : ‖om‖ ≤ 1) (rO : sc * om = Om) (r1 : sc * z1 = e1) (r2 : sc * z2 = e2)
    (r3 : sc * z3 = e3) (r4 : sc * z4 = θ * u) {a0 c1 c2 c3 c4 : ℕ}
    (ca : ‖a - (a0 : C7)‖ < 1) (k1 : ‖z1 - (c1 : C7)‖ < 1) (k2 : ‖z2 - (c2 : C7)‖ < 1)
    (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hE : ∀ j ∈ [2, 3, 4, 5], eval (uval5 a b d B C X Y) (get Psi5s j) = 0)
    (hE1 : θ ^ 2 * eval (uval5 a b d B C X Y) (get Psi5s 1) = ρ * hessDet a b d X Y ^ 3) :
    ‖eval (Function.update (wN T W sc (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) e3 (a0 : C7)
        ((0 : ℕ) : C7) Om e1 e2 θ) 1 om) (fibG (mixG F) a0 0).g1‖ < 1 ∧
    ‖eval (Function.update (wN T W sc (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) e3 (a0 : C7)
        ((0 : ℕ) : C7) Om e1 e2 θ) 1 om) (fibG (mixG F) a0 0).g2‖ < 1 ∧
    ‖eval (Function.update (wN T W sc (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) e3 (a0 : C7)
        ((0 : ℕ) : C7) Om e1 e2 θ) 1 om) (fibG (mixG F) a0 0).g3‖ < 1 ∧
    ‖eval (Function.update (wN T W sc (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) e3 (a0 : C7)
        ((0 : ℕ) : C7) Om e1 e2 θ) 1 om) (fibG (mixG F) a0 0).g4‖ < 1 ∧
    ‖eval (Function.update (wN T W sc (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) e3 (a0 : C7)
        ((0 : ℕ) : C7) Om e1 e2 θ) 1 om) (fibG (mixG F) a0 0).g5‖ < 1 ∧
    ‖eval (Function.update (wN T W sc (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) e3 (a0 : C7)
        ((0 : ℕ) : C7) Om e1 e2 θ) 1 om) (clearW (specAF a0 0 (famDc F)))‖ = 1 := by
  obtain ⟨hbM, o1, o2, o3, o4, o5, -⟩ := mixAll_facts hall
  obtain ⟨hbase, -, -⟩ := baseM_facts hbM
  obtain ⟨-, -, -, -, hiD⟩ := baseF_facts hbase
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7, w = wN T W sc z1 z2 z3 z4 e3 a u Om e1 e2 θ := ⟨_, rfl⟩
  obtain ⟨wc, hwc⟩ : ∃ wc : ℕ → C7, wc = wN T W sc (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) e3
      (a0 : C7) ((0 : ℕ) : C7) Om e1 e2 θ := ⟨_, rfl⟩
  rw [← hw] at hrep
  rw [← hwc]
  -- norms
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  have i1 : ‖z1‖ ≤ 1 := int_of_cong k1
  have i2 : ‖z2‖ ≤ 1 := int_of_cong k2
  have i3 : ‖z3‖ ≤ 1 := int_of_cong k3
  have i4 : ‖z4‖ ≤ 1 := int_of_cong k4
  have hsc1 : ‖sc‖ ≤ 1 := hsc.le
  have hsc0' : 0 < ‖sc‖ := norm_pos_iff.mpr hsc0
  have bO : ‖Om‖ ≤ ‖sc‖ := mul_le_sc rO hom
  have b1 : ‖e1‖ ≤ ‖sc‖ := mul_le_sc r1 i1
  have b2 : ‖e2‖ ≤ ‖sc‖ := mul_le_sc r2 i2
  have b3 : ‖e3‖ ≤ ‖sc‖ := mul_le_sc r3 i3
  have btu : ‖θ * u‖ ≤ ‖sc‖ := mul_le_sc r4 i4
  have hθ1 : ‖θ‖ ≤ 1 := hθ7.trans (by norm_num)
  have hu1 : ‖u‖ ≤ 1 := hu7.trans (by norm_num)
  -- the coordinates of the point of the chart
  have w0 : w 0 = T := by rw [hw, wN0]
  have w1 : w 1 = W := by rw [hw, wN1]
  have w3 : w 3 = z1 := by rw [hw, wN3]
  have w4 : w 4 = z2 := by rw [hw, wN4]
  have w5 : w 5 = z3 := by rw [hw, wN5]
  have w6 : w 6 = z4 := by rw [hw, wN6]
  have w26 : w 26 = W := by rw [hw, wN26]
  have w29 : w 29 = e3 := by rw [hw, wN29]
  have w31 : w 31 = u := by rw [hw, wN31]
  have w32 : w 32 = Om := by rw [hw, wN32]
  have w33 : w 33 = e1 := by rw [hw, wN33]
  have w34 : w 34 = e2 := by rw [hw, wN34]
  have w35 : w 35 = θ := by rw [hw, wN35]
  have hwi : ∀ i, ‖w i‖ ≤ 1 := by
    rw [hw]
    exact wN_le hT.le hW.le hsc1 i1 i2 i3 i4 (b3.trans hsc1) ha hu1 (bO.trans hsc1)
      (b1.trans hsc1) (b2.trans hsc1) hθ1
  -- the bounds
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ‖sc‖ * max ‖sc‖ (1 / 7) := ⟨_, rfl⟩
  have hm1 : max ‖sc‖ (1 / 7) < 1 := max_lt hsc (by norm_num)
  have hδ1 : ‖sc‖ ^ 2 ≤ δ := by
    rw [hδ, sq]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
  have hδ2 : δ ≤ ‖sc‖ := by
    rw [hδ]
    exact mul_le_of_le_one_right (norm_nonneg _) hm1.le
  have hδ3 : 1 / 7 * ‖sc‖ ≤ δ := by
    rw [hδ, mul_comm (1 / 7 : ℝ)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
  have htu : ‖w 35‖ * ‖w 31‖ * (1 / 7) ≤ δ := by
    rw [w35, w31, ← norm_mul]
    calc ‖θ * u‖ * (1 / 7) ≤ ‖sc‖ * (1 / 7) := mul_le_mul_of_nonneg_right btu (by norm_num)
      _ = 1 / 7 * ‖sc‖ := mul_comm _ _
      _ ≤ δ := hδ3
  have hbC : Bnd w LC 35 31 ‖sc‖ δ (1 / 7) := by
    refine ⟨hwi, norm_nonneg _, hsc1, hδ1, hδ2, by simp [LC], ?_, by simp [LC], by simp [LC],
      by norm_num, by norm_num, by rw [w35]; exact hθ7, by rw [w31]; exact hu7, htu, hδ3⟩
    intro i hi
    simp only [LC, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [w32]
      exact bO
    · rw [w33]
      exact b1
    · rw [w34]
      exact b2
  have hbL : Bnd w L2M 35 31 ‖sc‖ δ (1 / 7) := by
    refine ⟨hwi, norm_nonneg _, hsc1, hδ1, hδ2, by simp [L2M], ?_, by simp [L2M],
      by simp [L2M], by norm_num, by norm_num, by rw [w35]; exact hθ7, by rw [w31]; exact hu7,
      htu, hδ3⟩
    intro i hi
    simp only [L2M, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rw [w32]
      exact bO
    · rw [w33]
      exact b1
    · rw [w34]
      exact b2
    · rw [w29]
      exact b3
  -- the base point
  have hρ' : 0 ≤ max ‖u‖ ‖sc‖ := le_max_of_le_left (norm_nonneg _)
  have hwB : ∀ i, ‖w i - baseW w i‖ ≤ max ‖u‖ ‖sc‖ :=
    baseW_sub_le hρ' (by rw [w31]; exact le_max_left _ _)
      (by rw [w32]; exact bO.trans (le_max_right _ _))
      (by rw [w33]; exact b1.trans (le_max_right _ _))
      (by rw [w34]; exact b2.trans (le_max_right _ _))
  have hlow : ‖θ‖ ^ 2 * max ‖u‖ ‖sc‖ ≤ δ := by
    have hmax : ‖θ‖ * max ‖u‖ ‖sc‖ ≤ ‖sc‖ := by
      rcases le_total ‖u‖ ‖sc‖ with h | h
      · rw [max_eq_right h]
        exact mul_le_of_le_one_left (norm_nonneg _) hθ1
      · rw [max_eq_left h, ← norm_mul]
        exact btu
    calc ‖θ‖ ^ 2 * max ‖u‖ ‖sc‖ = ‖θ‖ * (‖θ‖ * max ‖u‖ ‖sc‖) := by ring
      _ ≤ 1 / 7 * ‖sc‖ :=
          mul_le_mul hθ7 hmax (mul_nonneg (norm_nonneg _) hρ') (by norm_num)
      _ ≤ δ := hδ3
  -- the residue point
  have hwci : ∀ i, ‖wc i‖ ≤ 1 := by
    rw [hwc]
    exact wN_le hT.le hW.le hsc1 (TPoint.norm_nat_le_one c1) (TPoint.norm_nat_le_one c2)
      (TPoint.norm_nat_le_one c3) (TPoint.norm_nat_le_one c4) (b3.trans hsc1)
      (TPoint.norm_nat_le_one a0) (TPoint.norm_nat_le_one 0) (bO.trans hsc1) (b1.trans hsc1)
      (b2.trans hsc1) hθ1
  have hu0 : ‖u - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact lt_of_le_of_lt hu7 (by norm_num)
  have hdw : ∀ i, ‖w i - wc i‖ < 1 := by
    rw [hw, hwc]
    exact wN_sub_lt (nself T) (nself W) (nself sc) k1 k2 k3 k4 (nself e3) ca hu0 (nself Om)
      (nself e1) (nself e2) (nself θ)
  have c0 : wc 0 = T := by rw [hwc, wN0]
  have c1' : wc 1 = W := by rw [hwc, wN1]
  have c26 : wc 26 = W := by rw [hwc, wN26]
  have c30 : wc 30 = (a0 : C7) := by rw [hwc, wN30]
  have c31 : wc 31 = ((0 : ℕ) : C7) := by rw [hwc, wN31]
  have t026 : w 0 * w 26 = 1 := by
    rw [w0, w26]
    exact hTW
  have t1 : w 1 = w 26 := by rw [w1, w26]
  have q32 : sc * om = w 32 := by
    rw [w32]
    exact rO
  have q33 : sc * w 3 = w 33 := by
    rw [w3, w33]
    exact r1
  have q34 : sc * w 4 = w 34 := by
    rw [w4, w34]
    exact r2
  have q29 : sc * w 5 = w 29 := by
    rw [w5, w29]
    exact r3
  have q6 : sc * w 6 = w 35 * w 31 := by
    rw [w6, w35, w31]
    exact r4
  have s026 : wc 0 * wc 26 = 1 := by
    rw [c0, c26]
    exact hTW
  have sT : ‖wc 0‖ = 1 := by
    rw [c0]
    exact hT
  -- one equation, from the point of the chart to the residue point of the fibre
  have key : ∀ q : QPoly, (postM q).2 = true → ‖eval w q‖ ≤ δ →
      ‖eval (Function.update wc 1 om) (clearW (specAF a0 0 (postM q).1))‖ < 1 := by
    intro q hpost hq
    have hG := GM_small hpost hbL t026 t1 q32 q33 q34 q29 q6 hq
    rw [norm_mul, hδ] at hG
    have hG1 : ‖eval (Function.update w 1 om) (postM q).1‖ < 1 :=
      lt_of_le_of_lt (le_of_mul_le_mul_left hG hsc0') hm1
    have hiG : intOK (postM q).1 = true := by
      have hp := hpost
      rw [postM_snd] at hp
      simp only [Bool.and_eq_true] at hp
      rw [postM_fst]
      exact hp.2
    have hG0 := res_small hiG (upd_le hom hwi) (upd_le hom hwci) (upd_sub_lt (nself om) hdw) hG1
    refine fib_small ?_ ?_ ?_ ?_ hG0
    · rw [Function.update_of_ne (by decide : (30 : ℕ) ≠ 1)]
      exact c30
    · rw [Function.update_of_ne (by decide : (31 : ℕ) ≠ 1)]
      exact c31
    · rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by decide : (26 : ℕ) ≠ 1)]
      exact s026
    · rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      exact sT
  -- the five equations
  have Ej : ∀ j ∈ [1, 2, 3, 4, 5], (oneJ F j).2 = true →
      ‖eval (Function.update wc 1 om) (clearW (specAF a0 0 (oneJ F j).1))‖ < 1 := by
    intro j hj hone
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hpost⟩ := oneJ_facts hone
    rw [oneJ_fst]
    refine key _ hpost ?_
    refine eqM_small hbM hj hone hrep hbC w35 hθB hθC hθ7 hρ' hwB hlow t026 t1 ?_ ?_
    · intro hj1
      have hj' : j ∈ [2, 3, 4, 5] := by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj ⊢
        omega
      exact hE j hj'
    · intro hj1
      exact hE1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fibG_g1, mixG_g1]
    exact Ej 1 (by simp) o1
  · rw [fibG_g2, mixG_g2]
    exact Ej 2 (by simp) o2
  · rw [fibG_g3, mixG_g3]
    exact Ej 3 (by simp) o3
  · rw [fibG_g4, mixG_g4]
    exact Ej 4 (by simp) o4
  · rw [fibG_g5, mixG_g5]
    exact Ej 5 (by simp) o5
  · have hu : ‖eval w (famD F)‖ = 1 := by
      rw [hrep.D]
      exact hD
    have hdc : ∀ i, ‖wc i - w i‖ < 1 := by
      intro i
      rw [norm_sub_rev]
      exact hdw i
    have hsc' := hsc
    have hDc := Dc_unit hiD hwi hwci hdc (by rw [c1', c26])
      (by rw [w32]; exact lt_of_le_of_lt bO hsc) (by rw [w33]; exact lt_of_le_of_lt b1 hsc)
      (by rw [w34]; exact lt_of_le_of_lt b2 hsc)
      (by rw [w35]; exact lt_of_le_of_lt hθ7 (by norm_num)) hu om
    refine fib_unit ?_ ?_ ?_ ?_ hDc
    · rw [Function.update_of_ne (by decide : (30 : ℕ) ≠ 1)]
      exact c30
    · rw [Function.update_of_ne (by decide : (31 : ℕ) ≠ 1)]
      exact c31
    · rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by decide : (26 : ℕ) ≠ 1)]
      exact s026
    · rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      exact sT

/-! ## The census at a place -/

/-- **The normal census of the mixed chart at a place.** Under the hypotheses of `fibreM_small`,
let the residues `(c₁, c₂, c₃, c₄)` of the scaled coordinates `e₁, e₂, e₃, θu` be a normalized
direction, and let the fibre `(a₀, 0)` be one of the checked fibres. Then the derivation of this
direction ends with `T - t₀`, and `T ≡ t₀`. -/
theorem normalM_dir {dual : Bool} {F : FamData} {fibs : List (ℕ × ℕ)}
    (hall : mixAll dual F fibs = true) {a0 : ℕ} (hfib : (a0, 0) ∈ fibs)
    {T W sc z1 z2 z3 z4 e3 a u Om e1 e2 θ om b d B C v ρ X Y : C7}
    (hrep : ChartRep F (wN T W sc z1 z2 z3 z4 e3 a u Om e1 e2 θ) a b d v ρ X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ w : ℕ → C7, w 0 = T → ‖eval w (unit1 dual)‖ = 1) (ha : ‖a‖ ≤ 1)
    (hθB : θ * B = 1) (hθC : θ * C = v) (hθ7 : ‖θ‖ ≤ 1 / 7) (hu7 : ‖u‖ ≤ 1 / 7)
    (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1) (rO : sc * om = Om) (r1 : sc * z1 = e1)
    (r2 : sc * z2 = e2) (r3 : sc * z3 = e3) (r4 : sc * z4 = θ * u) {c1 c2 c3 c4 : ℕ}
    (ca : ‖a - (a0 : C7)‖ < 1) (k1 : ‖z1 - (c1 : C7)‖ < 1) (k2 : ‖z2 - (c2 : C7)‖ < 1)
    (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hE : ∀ j ∈ [2, 3, 4, 5], eval (uval5 a b d B C X Y) (get Psi5s j) = 0)
    (hE1 : θ ^ 2 * eval (uval5 a b d B C X Y) (get Psi5s 1) = ρ * hessDet a b d X Y ^ 3)
    (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD dual ((dirG (fibG (mixG F) a0 0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 0 (famDc F))))).pt = some t0 ∧ ‖T - (t0 : C7)‖ < 1 := by
  obtain ⟨-, -, -, -, -, -, hcen⟩ := mixAll_facts hall
  have hfibC := census_fibM hcen hfib
  obtain ⟨s1, s2, s3, s4, s5, sD⟩ := fibreM_small hall hrep hTW hT ha hθB hθC hθ7 hu7 hsc0 hsc
    hom rO r1 r2 r3 r4 ca k1 k2 k3 k4 hD hE hE1
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℕ → C7, w0 = Function.update (wN T W sc (c1 : C7) (c2 : C7)
      (c3 : C7) (c4 : C7) e3 (a0 : C7) ((0 : ℕ) : C7) Om e1 e2 θ) 1 om := ⟨_, rfl⟩
  rw [← hw0] at s1 s2 s3 s4 s5 sD
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  have hsc1 : ‖sc‖ ≤ 1 := hsc.le
  have hθ1 : ‖θ‖ ≤ 1 := hθ7.trans (by norm_num)
  have hw0i : ∀ i, ‖w0 i‖ ≤ 1 := by
    rw [hw0]
    exact upd_le hom (wN_le hT.le hW.le hsc1 (TPoint.norm_nat_le_one c1)
      (TPoint.norm_nat_le_one c2) (TPoint.norm_nat_le_one c3) (TPoint.norm_nat_le_one c4)
      ((mul_le_sc r3 (int_of_cong k3)).trans hsc1) (TPoint.norm_nat_le_one a0)
      (TPoint.norm_nat_le_one 0) ((mul_le_sc rO hom).trans hsc1)
      ((mul_le_sc r1 (int_of_cong k1)).trans hsc1) ((mul_le_sc r2 (int_of_cong k2)).trans hsc1)
      hθ1)
  have e0 : w0 0 = T := by rw [hw0, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), wN0]
  have e3' : w0 3 = (c1 : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (3 : ℕ) ≠ 1), wN3]
  have e4 : w0 4 = (c2 : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (4 : ℕ) ≠ 1), wN4]
  have e5 : w0 5 = (c3 : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (5 : ℕ) ≠ 1), wN5]
  have e6 : w0 6 = (c4 : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (6 : ℕ) ≠ 1), wN6]
  have hT0 : ‖w0 0‖ = 1 := by
    rw [e0]
    exact hT
  have hres := dir_sound hw0i (fibChk_dir hfibC hdir)
    (by rw [eval_dirG1 w0 _ c1 c2 c3 c4 e3' e4 e5 e6]; exact s1)
    (by rw [eval_dirG2 w0 _ c1 c2 c3 c4 e3' e4 e5 e6]; exact s2)
    (by rw [eval_dirG3 w0 _ c1 c2 c3 c4 e3' e4 e5 e6]; exact s3)
    (by rw [eval_dirG4 w0 _ c1 c2 c3 c4 e3' e4 e5 e6]; exact s4)
    (by rw [eval_dirG5 w0 _ c1 c2 c3 c4 e3' e4 e5 e6]; exact s5) hT0 (hU w0 e0) sD
  rw [e0] at hres
  exact hres

/-- **The phase.** Under the hypotheses of `fibreM_small` with `ω = 1` and all `zᵢ` small — the
scale is `Ω` and it is larger than `e₁, e₂, e₃, θu` — the checked fibre gives a contradiction: the
coefficient of `ω` in the first equation is a product of units. -/
theorem phaseM {dual : Bool} {F : FamData} {fibs : List (ℕ × ℕ)}
    (hall : mixAll dual F fibs = true) {a0 : ℕ} (hfib : (a0, 0) ∈ fibs)
    {T W sc z1 z2 z3 z4 e3 a u Om e1 e2 θ b d B C v ρ X Y : C7}
    (hrep : ChartRep F (wN T W sc z1 z2 z3 z4 e3 a u Om e1 e2 θ) a b d v ρ X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ w : ℕ → C7, w 0 = T → ‖eval w (unit1 dual)‖ = 1) (ha : ‖a‖ ≤ 1)
    (hθB : θ * B = 1) (hθC : θ * C = v) (hθ7 : ‖θ‖ ≤ 1 / 7) (hu7 : ‖u‖ ≤ 1 / 7)
    (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (rO : sc = Om) (r1 : sc * z1 = e1) (r2 : sc * z2 = e2)
    (r3 : sc * z3 = e3) (r4 : sc * z4 = θ * u) (ca : ‖a - (a0 : C7)‖ < 1) (k1 : ‖z1‖ < 1)
    (k2 : ‖z2‖ < 1) (k3 : ‖z3‖ < 1) (k4 : ‖z4‖ < 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hE : ∀ j ∈ [2, 3, 4, 5], eval (uval5 a b d B C X Y) (get Psi5s j) = 0)
    (hE1 : θ ^ 2 * eval (uval5 a b d B C X Y) (get Psi5s 1) = ρ * hessDet a b d X Y ^ 3) :
    False := by
  obtain ⟨-, -, -, -, -, -, hcen⟩ := mixAll_facts hall
  have hfibC := census_fibM hcen hfib
  have z0 : ∀ x : C7, ‖x‖ < 1 → ‖x - ((0 : ℕ) : C7)‖ < 1 := by
    intro x hx
    rw [Nat.cast_zero, sub_zero]
    exact hx
  have hom : ‖(((1 : ℕ) : C7))‖ ≤ 1 := TPoint.norm_nat_le_one 1
  have rO' : sc * (((1 : ℕ) : C7)) = Om := by rw [Nat.cast_one, mul_one, rO]
  obtain ⟨s1, -, -, -, -, sD⟩ := fibreM_small hall hrep hTW hT ha hθB hθC hθ7 hu7 hsc0 hsc hom
    rO' r1 r2 r3 r4 ca (z0 z1 k1) (z0 z2 k2) (z0 z3 k3) (z0 z4 k4) hD hE hE1
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℕ → C7, w0 = Function.update
      (wN T W sc ((0 : ℕ) : C7) ((0 : ℕ) : C7) ((0 : ℕ) : C7) ((0 : ℕ) : C7) e3 (a0 : C7)
        ((0 : ℕ) : C7) Om e1 e2 θ) 1 ((1 : ℕ) : C7) := ⟨_, rfl⟩
  rw [← hw0] at s1 sD
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  have hsc1 : ‖sc‖ ≤ 1 := hsc.le
  have hθ1 : ‖θ‖ ≤ 1 := hθ7.trans (by norm_num)
  have hw0i : ∀ i, ‖w0 i‖ ≤ 1 := by
    rw [hw0]
    exact upd_le hom (wN_le hT.le hW.le hsc1 (TPoint.norm_nat_le_one 0)
      (TPoint.norm_nat_le_one 0) (TPoint.norm_nat_le_one 0) (TPoint.norm_nat_le_one 0)
      ((mul_le_sc r3 k3.le).trans hsc1) (TPoint.norm_nat_le_one a0)
      (TPoint.norm_nat_le_one 0) ((mul_le_sc rO' hom).trans hsc1)
      ((mul_le_sc r1 k1.le).trans hsc1) ((mul_le_sc r2 k2.le).trans hsc1) hθ1)
  have e0 : w0 0 = T := by rw [hw0, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), wN0]
  have hT0 : ‖w0 0‖ = 1 := by
    rw [e0]
    exact hT
  have q1 : w0 1 = ((1 : ℕ) : C7) := by rw [hw0, Function.update_self]
  have q3 : w0 3 = ((0 : ℕ) : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (3 : ℕ) ≠ 1), wN3]
  have q4 : w0 4 = ((0 : ℕ) : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (4 : ℕ) ≠ 1), wN4]
  have q5 : w0 5 = ((0 : ℕ) : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (5 : ℕ) ≠ 1), wN5]
  have q6 : w0 6 = ((0 : ℕ) : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (6 : ℕ) ≠ 1), wN6]
  have hA : ‖eval w0 (specOne (fibG (mixG F) a0 0).g1)‖ < 1 := by
    rw [eval_specOne w0 _ q1 q3 q4 q5 q6]
    exact s1
  exact phase_sound hw0i (fibChk_facts hfibC).1 hA hT0 (hU w0 e0) sD

end NahmDR.Mix23
