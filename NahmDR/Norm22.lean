import NahmDR.Norm22Data
import NahmDR.Cen22

/-!
# The normal census of Lemma 22.3: from the directions to the places

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Section 22.5.
This file turns the checked data of `Norm22Data.lean` into statements at a place, for a family
given by polynomials of the chart (`FamData`). The three families are treated afterwards.

The place is described by a point `wN` of the normal chart: `T`, `W = 1/T`, the parameters
`a, f`, the transverse coordinate `Ω`, the normal coordinates `n₁, n₂, n₃` and `n₄ = θ`, a scale
`sc` with `Ω = sc · ω`, `nᵢ = sc · zᵢ`, and the scaled coordinates `ω`, `zᵢ`. `ChartRep` says
that the polynomials of the family take the values `X, Y, b, d, v` of the place there.

* `eval_substN`: the chain of substitutions gives the point of the universal calculator.
* `eqT_approx`, `eq1_small`, `eqJ_small`: the first-order equations of `Norm22Defs.lean` are at
  most `ε²` when the small coordinates are at most `ε` and the normalized coefficients vanish to
  that order (`Trunc22.approx_substAllJ`, `Trunc22.approx_subs0`).
* `G_small`: after the division by the scale the equations are at most `‖sc‖`.
* `fibre_small`: the polynomials of the fibre are small, and `D` is a unit, at the point whose
  parameters and scaled normal coordinates are replaced by their residues.
* `normal_dir`: for a normalized direction, the checked derivation of that direction ends with
  `T - t₀` and `T ≡ t₀`.
* `phaseA`: the scaled coordinates cannot be `(ω, z) ≡ (1, 0, 0, 0, 0)`; so `‖Ω‖` is at most
  the largest `‖nᵢ‖`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra

namespace NahmDR.Norm22

/-! ## Points -/

theorem nself (x : C7) : ‖x - x‖ < 1 := by
  rw [sub_self, norm_zero]
  exact zero_lt_one

theorem upd_le {w : ℕ → C7} {k : ℕ} {x : C7} (hx : ‖x‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ∀ i, ‖Function.update w k x i‖ ≤ 1 := by
  intro i
  by_cases h : i = k
  · rw [h, Function.update_self]
    exact hx
  · rw [Function.update_of_ne h]
    exact hw i

theorem upd_sub_lt {w w' : ℕ → C7} {k : ℕ} {x x' : C7} (hx : ‖x - x'‖ < 1)
    (hw : ∀ i, ‖w i - w' i‖ < 1) :
    ∀ i, ‖Function.update w k x i - Function.update w' k x' i‖ < 1 := by
  intro i
  by_cases h : i = k
  · rw [h, Function.update_self, Function.update_self]
    exact hx
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    exact hw i

theorem upd_sub_lt_left {w w' : ℕ → C7} {k : ℕ} {x : C7} (hx : ‖x - w' k‖ < 1)
    (hw : ∀ i, ‖w i - w' i‖ < 1) : ∀ i, ‖Function.update w k x i - w' i‖ < 1 := by
  intro i
  by_cases h : i = k
  · rw [h, Function.update_self]
    exact hx
  · rw [Function.update_of_ne h]
    exact hw i

/-- If `sc · x = y` with `x` integral, then `‖y‖ ≤ ‖sc‖`. -/
theorem mul_le_sc {sc x y : C7} (h : sc * x = y) (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ ‖sc‖ := by
  rw [← h, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hx

/-- The point of the normal chart: `T` at `0`, `W` at `1` and `26`, the scale at `2`, the scaled
normal coordinates at `3, …, 6`, `θ` at `29`, `a, f` at `30, 31`, `Ω` at `32` and `n₁, n₂, n₃` at
`33, 34, 35`. -/
def wN (T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 : C7) (i : ℕ) : C7 :=
  if i = 0 then T else
  if i = 1 then W else
  if i = 2 then sc else
  if i = 3 then z1 else
  if i = 4 then z2 else
  if i = 5 then z3 else
  if i = 6 then z4 else
  if i = 26 then W else
  if i = 29 then th else
  if i = 30 then a else
  if i = 31 then f else
  if i = 32 then Om else
  if i = 33 then n1 else
  if i = 34 then n2 else
  if i = 35 then n3 else
  0

section Coord

variable (T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 : C7)

theorem wN0 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 0 = T := by simp [wN]

theorem wN1 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 1 = W := by simp [wN]

theorem wN2 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 2 = sc := by simp [wN]

theorem wN3 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 3 = z1 := by simp [wN]

theorem wN4 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 4 = z2 := by simp [wN]

theorem wN5 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 5 = z3 := by simp [wN]

theorem wN6 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 6 = z4 := by simp [wN]

theorem wN26 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 26 = W := by simp [wN]

theorem wN29 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 29 = th := by simp [wN]

theorem wN30 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 30 = a := by simp [wN]

theorem wN31 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 31 = f := by simp [wN]

theorem wN32 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 32 = Om := by simp [wN]

theorem wN33 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 33 = n1 := by simp [wN]

theorem wN34 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 34 = n2 := by simp [wN]

theorem wN35 : wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 35 = n3 := by simp [wN]

theorem wN_else {i : ℕ}
    (h0 : ¬i = 0) (h1 : ¬i = 1) (h2 : ¬i = 2) (h3 : ¬i = 3) (h4 : ¬i = 4) (h5 : ¬i = 5)
    (h6 : ¬i = 6) (h26 : ¬i = 26) (h29 : ¬i = 29) (h30 : ¬i = 30) (h31 : ¬i = 31) (h32 : ¬i = 32)
    (h33 : ¬i = 33) (h34 : ¬i = 34) (h35 : ¬i = 35) :
    wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 i = 0 := by
  unfold wN
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h26,
    if_neg h29, if_neg h30, if_neg h31, if_neg h32, if_neg h33, if_neg h34, if_neg h35]

end Coord

/-- An integral point. -/
theorem wN_le {T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 : C7}
    (hT : ‖T‖ ≤ 1) (hW : ‖W‖ ≤ 1) (hsc : ‖sc‖ ≤ 1) (hz1 : ‖z1‖ ≤ 1) (hz2 : ‖z2‖ ≤ 1)
    (hz3 : ‖z3‖ ≤ 1) (hz4 : ‖z4‖ ≤ 1) (hth : ‖th‖ ≤ 1) (ha : ‖a‖ ≤ 1) (hf : ‖f‖ ≤ 1)
    (hOm : ‖Om‖ ≤ 1) (hn1 : ‖n1‖ ≤ 1) (hn2 : ‖n2‖ ≤ 1) (hn3 : ‖n3‖ ≤ 1) :
    ∀ i, ‖wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 i‖ ≤ 1 := by
  intro i
  by_cases h0 : i = 0
  · rw [h0, wN0]
    exact hT
  by_cases h1 : i = 1
  · rw [h1, wN1]
    exact hW
  by_cases h2 : i = 2
  · rw [h2, wN2]
    exact hsc
  by_cases h3 : i = 3
  · rw [h3, wN3]
    exact hz1
  by_cases h4 : i = 4
  · rw [h4, wN4]
    exact hz2
  by_cases h5 : i = 5
  · rw [h5, wN5]
    exact hz3
  by_cases h6 : i = 6
  · rw [h6, wN6]
    exact hz4
  by_cases h26 : i = 26
  · rw [h26, wN26]
    exact hW
  by_cases h29 : i = 29
  · rw [h29, wN29]
    exact hth
  by_cases h30 : i = 30
  · rw [h30, wN30]
    exact ha
  by_cases h31 : i = 31
  · rw [h31, wN31]
    exact hf
  by_cases h32 : i = 32
  · rw [h32, wN32]
    exact hOm
  by_cases h33 : i = 33
  · rw [h33, wN33]
    exact hn1
  by_cases h34 : i = 34
  · rw [h34, wN34]
    exact hn2
  by_cases h35 : i = 35
  · rw [h35, wN35]
    exact hn3
  rw [wN_else T W sc z1 z2 z3 z4 th a f Om n1 n2 n3
    h0 h1 h2 h3 h4 h5 h6 h26 h29 h30 h31 h32 h33 h34 h35, norm_zero]
  exact zero_le_one

/-- Two points with congruent coordinates are congruent. -/
theorem wN_sub_lt {T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 : C7}
    {T' W' sc' z1' z2' z3' z4' th' a' f' Om' n1' n2' n3' : C7}
    (hT : ‖T - T'‖ < 1) (hW : ‖W - W'‖ < 1) (hsc : ‖sc - sc'‖ < 1) (hz1 : ‖z1 - z1'‖ < 1)
    (hz2 : ‖z2 - z2'‖ < 1) (hz3 : ‖z3 - z3'‖ < 1) (hz4 : ‖z4 - z4'‖ < 1) (hth : ‖th - th'‖ < 1)
    (ha : ‖a - a'‖ < 1) (hf : ‖f - f'‖ < 1) (hOm : ‖Om - Om'‖ < 1) (hn1 : ‖n1 - n1'‖ < 1)
    (hn2 : ‖n2 - n2'‖ < 1) (hn3 : ‖n3 - n3'‖ < 1) :
    ∀ i, ‖wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 i -
      wN T' W' sc' z1' z2' z3' z4' th' a' f' Om' n1' n2' n3' i‖ < 1 := by
  intro i
  by_cases h0 : i = 0
  · rw [h0, wN0, wN0]
    exact hT
  by_cases h1 : i = 1
  · rw [h1, wN1, wN1]
    exact hW
  by_cases h2 : i = 2
  · rw [h2, wN2, wN2]
    exact hsc
  by_cases h3 : i = 3
  · rw [h3, wN3, wN3]
    exact hz1
  by_cases h4 : i = 4
  · rw [h4, wN4, wN4]
    exact hz2
  by_cases h5 : i = 5
  · rw [h5, wN5, wN5]
    exact hz3
  by_cases h6 : i = 6
  · rw [h6, wN6, wN6]
    exact hz4
  by_cases h26 : i = 26
  · rw [h26, wN26, wN26]
    exact hW
  by_cases h29 : i = 29
  · rw [h29, wN29, wN29]
    exact hth
  by_cases h30 : i = 30
  · rw [h30, wN30, wN30]
    exact ha
  by_cases h31 : i = 31
  · rw [h31, wN31, wN31]
    exact hf
  by_cases h32 : i = 32
  · rw [h32, wN32, wN32]
    exact hOm
  by_cases h33 : i = 33
  · rw [h33, wN33, wN33]
    exact hn1
  by_cases h34 : i = 34
  · rw [h34, wN34, wN34]
    exact hn2
  by_cases h35 : i = 35
  · rw [h35, wN35, wN35]
    exact hn3
  rw [wN_else T W sc z1 z2 z3 z4 th a f Om n1 n2 n3
    h0 h1 h2 h3 h4 h5 h6 h26 h29 h30 h31 h32 h33 h34 h35,
    wN_else T' W' sc' z1' z2' z3' z4' th' a' f' Om' n1' n2' n3'
    h0 h1 h2 h3 h4 h5 h6 h26 h29 h30 h31 h32 h33 h34 h35, sub_self, norm_zero]
  exact zero_lt_one

/-! ## Substitutions of constants -/

theorem eval_cC (w : ℕ → C7) (n : ℕ) : eval w (cC n) = (n : C7) := by
  rw [cC, eval_const, algebraMap_F, Rat.cast_natCast]

theorem eval_sv (w : ℕ → C7) (i x : ℕ) (p : QPoly) (h : w i = (x : C7)) :
    eval w (sv i x p) = eval w p := by
  have e : eval w (cC x) = w i := by rw [eval_cC, h]
  rw [sv, eval_substVar, e, Function.update_eq_self]

theorem eval_specAF (w : ℕ → C7) (a f : ℕ) (p : QPoly) (h30 : w 30 = (a : C7))
    (h31 : w 31 = (f : C7)) : eval w (specAF a f p) = eval w p := by
  have e30 : eval w (cC a) = w 30 := by rw [eval_cC, h30]
  have e31 : eval w (cC f) = w 31 := by rw [eval_cC, h31]
  simp only [specAF, substAll]
  rw [eval_substVar, e31, Function.update_eq_self, eval_substVar, e30, Function.update_eq_self]

theorem eval_clearW (w : ℕ → C7) (p : QPoly) (h : w 0 * w 26 = 1) :
    eval w (clearW p) = w 0 ^ maxExp 26 p * eval w p := by
  rw [clearW, UProd.eval_cancelXW w h, eval_mul, eval_pow, xC, eval_var]

theorem eval_specOne (w : ℕ → C7) (p : QPoly) (h1 : w 1 = ((1 : ℕ) : C7))
    (h3 : w 3 = ((0 : ℕ) : C7)) (h4 : w 4 = ((0 : ℕ) : C7)) (h5 : w 5 = ((0 : ℕ) : C7))
    (h6 : w 6 = ((0 : ℕ) : C7)) : eval w (specOne p) = eval w p := by
  rw [specOne, eval_sv w 6 0 _ h6, eval_sv w 5 0 _ h5, eval_sv w 4 0 _ h4, eval_sv w 3 0 _ h3,
    eval_sv w 1 1 _ h1]

theorem eval_unit1_false (w : ℕ → C7) : eval w (unit1 false) = w 0 + 1 := by
  have e : unit1 false = add Cen22.vX Cen22.one := rfl
  rw [e, eval_add, Cen22.vX, eval_var, Cen22.one, eval_const, map_one]

theorem eval_unit1_true (w : ℕ → C7) : eval w (unit1 true) = w 0 - 1 := by
  have e : unit1 true = sub Cen22.vX Cen22.one := rfl
  rw [e, eval_sub, Cen22.vX, eval_var, Cen22.one, eval_const, map_one]

/-- The polynomials of a direction. -/
def dirG (Gf : G5) (c1 c2 c3 c4 : ℕ) : G5 :=
  (((Gf.map (sv 3 c1)).map (sv 4 c2)).map (sv 5 c3)).map (sv 6 c4)

theorem eval_dirG1 (w : ℕ → C7) (Gf : G5) (c1 c2 c3 c4 : ℕ) (h3 : w 3 = (c1 : C7))
    (h4 : w 4 = (c2 : C7)) (h5 : w 5 = (c3 : C7)) (h6 : w 6 = (c4 : C7)) :
    eval w (dirG Gf c1 c2 c3 c4).g1 = eval w Gf.g1 := by
  have e : (dirG Gf c1 c2 c3 c4).g1 = sv 6 c4 (sv 5 c3 (sv 4 c2 (sv 3 c1 Gf.g1))) := rfl
  rw [e, eval_sv w 6 c4 _ h6, eval_sv w 5 c3 _ h5, eval_sv w 4 c2 _ h4, eval_sv w 3 c1 _ h3]

theorem eval_dirG2 (w : ℕ → C7) (Gf : G5) (c1 c2 c3 c4 : ℕ) (h3 : w 3 = (c1 : C7))
    (h4 : w 4 = (c2 : C7)) (h5 : w 5 = (c3 : C7)) (h6 : w 6 = (c4 : C7)) :
    eval w (dirG Gf c1 c2 c3 c4).g2 = eval w Gf.g2 := by
  have e : (dirG Gf c1 c2 c3 c4).g2 = sv 6 c4 (sv 5 c3 (sv 4 c2 (sv 3 c1 Gf.g2))) := rfl
  rw [e, eval_sv w 6 c4 _ h6, eval_sv w 5 c3 _ h5, eval_sv w 4 c2 _ h4, eval_sv w 3 c1 _ h3]

theorem eval_dirG3 (w : ℕ → C7) (Gf : G5) (c1 c2 c3 c4 : ℕ) (h3 : w 3 = (c1 : C7))
    (h4 : w 4 = (c2 : C7)) (h5 : w 5 = (c3 : C7)) (h6 : w 6 = (c4 : C7)) :
    eval w (dirG Gf c1 c2 c3 c4).g3 = eval w Gf.g3 := by
  have e : (dirG Gf c1 c2 c3 c4).g3 = sv 6 c4 (sv 5 c3 (sv 4 c2 (sv 3 c1 Gf.g3))) := rfl
  rw [e, eval_sv w 6 c4 _ h6, eval_sv w 5 c3 _ h5, eval_sv w 4 c2 _ h4, eval_sv w 3 c1 _ h3]

theorem eval_dirG4 (w : ℕ → C7) (Gf : G5) (c1 c2 c3 c4 : ℕ) (h3 : w 3 = (c1 : C7))
    (h4 : w 4 = (c2 : C7)) (h5 : w 5 = (c3 : C7)) (h6 : w 6 = (c4 : C7)) :
    eval w (dirG Gf c1 c2 c3 c4).g4 = eval w Gf.g4 := by
  have e : (dirG Gf c1 c2 c3 c4).g4 = sv 6 c4 (sv 5 c3 (sv 4 c2 (sv 3 c1 Gf.g4))) := rfl
  rw [e, eval_sv w 6 c4 _ h6, eval_sv w 5 c3 _ h5, eval_sv w 4 c2 _ h4, eval_sv w 3 c1 _ h3]

theorem eval_dirG5 (w : ℕ → C7) (Gf : G5) (c1 c2 c3 c4 : ℕ) (h3 : w 3 = (c1 : C7))
    (h4 : w 4 = (c2 : C7)) (h5 : w 5 = (c3 : C7)) (h6 : w 6 = (c4 : C7)) :
    eval w (dirG Gf c1 c2 c3 c4).g5 = eval w Gf.g5 := by
  have e : (dirG Gf c1 c2 c3 c4).g5 = sv 6 c4 (sv 5 c3 (sv 4 c2 (sv 3 c1 Gf.g5))) := rfl
  rw [e, eval_sv w 6 c4 _ h6, eval_sv w 5 c3 _ h5, eval_sv w 4 c2 _ h4, eval_sv w 3 c1 _ h3]

/-- Only the variables of the list occur: the value depends on these coordinates only. -/
theorem eval_congr_vars {v v' : ℕ → C7} (vs : List ℕ) (p : QPoly) (hp : varsOK vs p = true)
    (h : ∀ k ∈ vs, v k = v' k) : eval v p = eval v' p := by
  refine eval_congr p fun t ht k hk => h k ?_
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

/-! ## The facts from the checks -/

theorem base_facts : (([1, 2, 3, 4, 5] : List ℕ).all fun j =>
      midChk (get tops j) && midChk (get subs j)) = true ∧
    Cen22.subsChk 29 36 subsPi = true := by
  have h := baseChk_ok
  unfold baseChk at h
  rw [Bool.and_eq_true] at h
  exact h

theorem mid_facts5 {j : ℕ} (hj : j ∈ [1, 2, 3, 4, 5]) :
    midChk (get tops j) = true ∧ midChk (get subs j) = true := by
  have h : (midChk (get tops j) && midChk (get subs j)) = true :=
    List.all_eq_true.mp base_facts.1 j hj
  rw [Bool.and_eq_true] at h
  exact h

theorem baseF_facts {F : FamData} (h : baseF F = true) :
    Cen22.subsChk 2 30 (subsN F) = true ∧ subsInt (subsN F) = true ∧ intOK F.c1 = true ∧
      intOK F.rho = true ∧ intOK (famD F) = true := by
  unfold baseF at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem subsN_facts {F : FamData} (h : baseF F = true) :
    ∀ is ∈ subsN F, ((2 ≤ is.1 ∧ is.1 < 30) ∧
      ∀ t ∈ is.2, ∀ k, 2 ≤ k → k < 30 → t.1.getD k 0 = 0) ∧ intOK is.2 = true := by
  obtain ⟨h1, h2, -, -, -⟩ := baseF_facts h
  intro is his
  have h3 : intOK is.2 = true := List.all_eq_true.mp h2 is his
  exact ⟨(subsChk_facts h1).1 is his, h3⟩

theorem famChk_facts {F : FamData} (h : famChk F = true) :
    baseF F = true ∧
      ((eqT F 1).2 = true ∧ (eqT F 2).2 = true ∧ (eqT F 3).2 = true ∧ (eqT F 4).2 = true ∧
        (eqT F 5).2 = true) ∧
      ((postG (eq1 F)).2 = true ∧ (postG (eqJ F 2)).2 = true ∧ (postG (eqJ F 3)).2 = true ∧
        (postG (eqJ F 4)).2 = true ∧ (postG (eqJ F 5)).2 = true) := by
  unfold famChk at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, ⟨h.1.2.1.1.1.1, h.1.2.1.1.1.2, h.1.2.1.1.2, h.1.2.1.2, h.1.2.2⟩,
    ⟨h.2.1.1.1.1, h.2.1.1.1.2, h.2.1.1.2, h.2.1.2, h.2.2⟩⟩

theorem postG_facts {e : QPoly} (h : (postG e).2 = true) :
    intOK e = true ∧ varsOK vsRW (toRW e) = true ∧
      normalize (sub (toRpi e) (mul (xC 2) (toG e))) = [] ∧ intOK (toG e) = true := by
  rw [postG_snd] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, of_decide_eq_true h.1.2, h.2⟩

theorem L1_nodup : L1.Nodup := by simp [L1]

theorem L2_nodup : L2.Nodup := by simp [L2]

theorem L1_out : ∀ i ∈ L1, i < 2 ∨ 30 ≤ i := by
  intro i hi
  simp [L1] at hi
  omega

theorem L1_sub_L2 {i : ℕ} (hi : i ∈ L1) : i ∈ L2 := by
  simp [L1] at hi
  simp [L2]
  omega

theorem subsPi_keys : subsPi.map Prod.fst = [32, 33, 34, 35, 29] := rfl

theorem subsPi_ne {k : ℕ} (hk : k ∉ [32, 33, 34, 35, 29]) : ∀ is ∈ subsPi, is.1 ≠ k := by
  intro is his heq
  apply hk
  rw [← heq, ← subsPi_keys]
  exact List.mem_map.mpr ⟨is, his, rfl⟩

/-! The next lemmas only unfold definitions. They are proved by `unfold` and a reducible `rfl`:
with the default transparency the unifier starts to evaluate the substitutions. -/

theorem fibG_g1 (G : G5) (a f : ℕ) : (fibG G a f).g1 = clearW (specAF a f G.g1) := by
  unfold fibG G5.map
  with_reducible rfl

theorem fibG_g2 (G : G5) (a f : ℕ) : (fibG G a f).g2 = clearW (specAF a f G.g2) := by
  unfold fibG G5.map
  with_reducible rfl

theorem fibG_g3 (G : G5) (a f : ℕ) : (fibG G a f).g3 = clearW (specAF a f G.g3) := by
  unfold fibG G5.map
  with_reducible rfl

theorem fibG_g4 (G : G5) (a f : ℕ) : (fibG G a f).g4 = clearW (specAF a f G.g4) := by
  unfold fibG G5.map
  with_reducible rfl

theorem fibG_g5 (G : G5) (a f : ℕ) : (fibG G a f).g5 = clearW (specAF a f G.g5) := by
  unfold fibG G5.map
  with_reducible rfl

theorem famG_g1 (F : FamData) : (famG F).g1 = (postG (eq1 F)).1 := by
  unfold famG
  with_reducible rfl

theorem famG_g2 (F : FamData) : (famG F).g2 = (postG (eqJ F 2)).1 := by
  unfold famG
  with_reducible rfl

theorem famG_g3 (F : FamData) : (famG F).g3 = (postG (eqJ F 3)).1 := by
  unfold famG
  with_reducible rfl

theorem famG_g4 (F : FamData) : (famG F).g4 = (postG (eqJ F 4)).1 := by
  unfold famG
  with_reducible rfl

theorem famG_g5 (F : FamData) : (famG F).g5 = (postG (eqJ F 5)).1 := by
  unfold famG
  with_reducible rfl

theorem eqT_fst (F : FamData) (j : ℕ) :
    (eqT F j).1 = add (add (topJ F j).1.1 (topJ F j).1.2) (mul y4 (sub0 F j)) := by
  unfold eqT
  with_reducible rfl

theorem eqT_snd (F : FamData) (j : ℕ) :
    (eqT F j).2 =
      (intOK (padC (get tops j)) && intOK (padC (get subs j)) && (topJ F j).2) := by
  unfold eqT
  with_reducible rfl

theorem topJ_eq (F : FamData) (j : ℕ) :
    topJ F j = substAllJ L1 (subsN F) (padC (get tops j), []) := by
  unfold topJ
  with_reducible rfl

theorem sub0_eq (F : FamData) (j : ℕ) :
    sub0 F j = substAll (subs0 L1 (subsN F)) (padC (get subs j)) := by
  unfold sub0
  with_reducible rfl

/-- A pair with no part of order one. -/
theorem pairOK_nil (L : List ℕ) (p : QPoly) (h : intOK p = true) : pairOK L (p, []) = true := by
  have e : pairOK L (p, []) = (intOK p && intOK ([] : QPoly) && smallL L ([] : QPoly)) := by
    unfold pairOK
    with_reducible rfl
  rw [e, h]
  first
    | done
    | rfl

/-! ## The chart of a family -/

/-- The point `w` of the chart represents the place: the polynomials of the family take there
the values `X, Y, b, d, v`, the coordinate `30` is `a`, and `c₁ρ` is the product of `c₁` and
`ρ`. -/
structure ChartRep (F : FamData) (w : ℕ → C7) (a b d v ρ X Y : C7) : Prop where
  hX : eval w F.X = X
  hY : eval w (famY F) = Y
  hb : eval w F.b = b
  hd : eval w F.d = d
  hv : eval w F.v = v
  ha : w 30 = a
  hrho : eval w F.rho = eval w F.c1 * ρ

section Chart

variable {F : FamData} {w : ℕ → C7} {a b d v ρ X Y : C7}

theorem ChartRep.s11 (h : ChartRep F w a b d v ρ X Y) : eval w (famS11 F) = d + Y := by
  rw [famS11, eval_add, h.hd, h.hY]

theorem ChartRep.s22 (h : ChartRep F w a b d v ρ X Y) : eval w (famS22 F) = a + X := by
  rw [famS22, eval_add, yA, xC, eval_var, h.ha, h.hX]

theorem ChartRep.D (h : ChartRep F w a b d v ρ X Y) :
    eval w (famD F) = hessDet a b d X Y := by
  rw [famD, eval_sub, eval_mul, eval_mul, h.s22, h.s11, h.hb]
  unfold hessDet
  ring

theorem memN2 (F : FamData) : ((2 : ℕ), famD F) ∈ subsN F := by
  unfold subsN
  apply List.mem_append_right
  simp

theorem memN3 (F : FamData) : ((3 : ℕ), famS11 F) ∈ subsN F := by
  unfold subsN
  apply List.mem_append_right
  simp

theorem memN4 (F : FamData) : ((4 : ℕ), neg F.b) ∈ subsN F := by
  unfold subsN
  apply List.mem_append_right
  simp

theorem memN5 (F : FamData) : ((5 : ℕ), famS22 F) ∈ subsN F := by
  unfold subsN
  apply List.mem_append_right
  simp

theorem memN6 (F : FamData) : ((6 : ℕ), cC 1) ∈ subsN F := by
  unfold subsN
  apply List.mem_append_right
  simp

theorem memN7 (F : FamData) : ((7 : ℕ), F.v) ∈ subsN F := by
  unfold subsN
  apply List.mem_append_right
  simp

theorem memNP (F : FamData) {k : ℕ} (hk : k ≤ 10) : (8 + k, evalPQ nvC k F.X) ∈ subsN F := by
  unfold subsN
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), rfl⟩

theorem memNQ (F : FamData) {k : ℕ} (hk : k ≤ 10) :
    (19 + k, evalPQ nvC k (famY F)) ∈ subsN F := by
  unfold subsN
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨k, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), rfl⟩

/-- **The chart**: after the substitutions the point is the point of the universal calculator,
with the shifts `(1, v)`. -/
theorem applyAll_subsN (hrep : ChartRep F w a b d v ρ X Y)
    (hsub : Cen22.subsChk 2 30 (subsN F) = true) (p : QPoly) (hp : midChk p = true) :
    eval (applyAll w (subsN F)) p = eval (uval5 a b d 1 v X Y) p := by
  obtain ⟨hs1, hnd⟩ := subsChk_facts hsub
  obtain ⟨u, hu⟩ : ∃ u : ℕ → C7, u = applyAll w (subsN F) := ⟨_, rfl⟩
  have hum : ∀ i s, (i, s) ∈ subsN F → u i = eval w s := by
    rw [hu]
    exact applyAll_mem _ (subsN F) hnd
  have u2 : u 2 = hessDet a b d X Y := by rw [hum 2 _ (memN2 F), hrep.D]
  have u3 : u 3 = d + Y := by rw [hum 3 _ (memN3 F), hrep.s11]
  have u4 : u 4 = -b := by rw [hum 4 _ (memN4 F), eval_neg, hrep.hb]
  have u5 : u 5 = a + X := by rw [hum 5 _ (memN5 F), hrep.s22]
  have u6 : u 6 = 1 := by
    rw [hum 6 _ (memN6 F), eval_cC]
    exact Nat.cast_one
  have u7 : u 7 = v := by rw [hum 7 _ (memN7 F), hrep.hv]
  have uP : ∀ k ≤ 10, u (8 + k) = evalP k X := by
    intro k hk
    rw [hum _ _ (memNP F hk), eval_evalPQC, hrep.hX]
  have uQ : ∀ k ≤ 10, u (19 + k) = evalP k Y := by
    intro k hk
    rw [hum _ _ (memNQ F hk), eval_evalPQC, hrep.hY]
  rw [← hu]
  refine eval_congr p fun t ht k hk => ?_
  have hm : (decide (t.1.length = 30) && decide (t.1.getD 0 0 = 0) &&
      decide (t.1.getD 1 0 = 0)) = true := List.all_eq_true.mp hp t ht
  rw [Bool.and_eq_true, Bool.and_eq_true] at hm
  obtain ⟨⟨hl, h0⟩, h1⟩ := hm
  have hl' : t.1.length = 30 := of_decide_eq_true hl
  have h0' : t.1.getD 0 0 = 0 := of_decide_eq_true h0
  have h1' : t.1.getD 1 0 = 0 := of_decide_eq_true h1
  have hk0 : k ≠ 0 := by
    intro e
    rw [e] at hk
    exact hk h0'
  have hk1 : k ≠ 1 := by
    intro e
    rw [e] at hk
    exact hk h1'
  have hk30 : k < 30 := by
    by_contra hge
    exact hk (getD_of_length_le t.1 k (by omega))
  have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ (8 ≤ k ∧ k ≤ 18) ∨
      (19 ≤ k ∧ k ≤ 29) := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · rw [h, u2, uv2]
  · rw [h, u3, uv3]
  · rw [h, u4, uv4]
  · rw [h, u5, uv5]
  · rw [h, u6, uv6]
  · rw [h, u7, uv7]
  · rw [uv_P a b d 1 v X Y h.1 h.2]
    have e := uP (k - 8) (by omega)
    rw [show 8 + (k - 8) = k by omega] at e
    exact e
  · rw [uv_Q a b d 1 v X Y h.1 h.2]
    have e := uQ (k - 19) (by omega)
    rw [show 19 + (k - 19) = k by omega] at e
    exact e

theorem eval_substN (hrep : ChartRep F w a b d v ρ X Y)
    (hsub : Cen22.subsChk 2 30 (subsN F) = true) (p : QPoly) (hp : midChk p = true) :
    eval w (substAll (subsN F) (padC p)) = eval (uval5 a b d 1 v X Y) p := by
  rw [UProd.eval_substAll' w (subsN F) _ (subsChk_facts hsub).1, eval_padC]
  exact applyAll_subsN hrep hsub p hp

/-! ## The first-order equations -/

/-- **`topⱼ + θ subⱼ` to first order.** The polynomial `eqT F j` differs from the value at the
universal point by at most `ε²`, when the small coordinates are at most `ε`. -/
theorem eqT_approx {ε : ℝ} {j : ℕ} (hrep : ChartRep F w a b d v ρ X Y) (hbase : baseF F = true)
    (hj : j ∈ [1, 2, 3, 4, 5]) (hfl : (eqT F j).2 = true) (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hL : ∀ i ∈ L2, ‖w i‖ ≤ ε) :
    ‖eval w (eqT F j).1 - (eval (uval5 a b d 1 v X Y) (get tops j) +
      w 29 * eval (uval5 a b d 1 v X Y) (get subs j))‖ ≤ ε ^ 2 := by
  obtain ⟨hsub, -, -, -, -⟩ := baseF_facts hbase
  have hS := subsN_facts hbase
  obtain ⟨hmt, hms⟩ := mid_facts5 hj
  have hfl' := hfl
  rw [eqT_snd, Bool.and_eq_true, Bool.and_eq_true] at hfl'
  obtain ⟨⟨hit, his⟩, hch⟩ := hfl'
  rw [topJ_eq] at hch
  have hL1 : ∀ i ∈ L1, ‖w i‖ ≤ ε := fun i hi => hL i (L1_sub_L2 hi)
  have hθ : ‖w 29‖ ≤ ε := hL 29 (by simp [L2])
  have hp0 : pairOK L1 (padC (get tops j), []) = true := pairOK_nil L1 _ hit
  have h1 := approx_substAllJ hw hε0 hε1 L1_nodup hL1 L1_out (subsN F)
    (padC (get tops j), []) hS hp0 hch
  have ep1 : (padC (get tops j), ([] : QPoly)).1 = padC (get tops j) := rfl
  have ep2 : (padC (get tops j), ([] : QPoly)).2 = [] := rfl
  have eU : eval w (substAll (subsN F) (padC (get tops j))) =
      eval (uval5 a b d 1 v X Y) (get tops j) := eval_substN hrep hsub _ hmt
  have eV : eval w (substAll (subsN F) (padC (get subs j))) =
      eval (uval5 a b d 1 v X Y) (get subs j) := eval_substN hrep hsub _ hms
  have eZ : eval w (substAll (subsN F) []) = 0 := by
    rw [UProd.eval_substAll' w (subsN F) [] (subsChk_facts hsub).1, eval_nil]
  rw [← topJ_eq F j, ep1, ep2, eU, eZ, add_zero] at h1
  have h2 := approx_subs0 hw hε0 hε1 L1_nodup hL1 (subsN F) hS (padC (get subs j)) his
  rw [← sub0_eq F j, eV] at h2
  rw [eqT_fst, eval_add, eval_add, eval_mul, y4, xC, eval_var]
  have e2 : eval w (topJ F j).1.1 + eval w (topJ F j).1.2 + w 29 * eval w (sub0 F j) -
      (eval (uval5 a b d 1 v X Y) (get tops j) + w 29 * eval (uval5 a b d 1 v X Y) (get subs j)) =
      (eval w (topJ F j).1.1 + eval w (topJ F j).1.2 - eval (uval5 a b d 1 v X Y) (get tops j)) +
        -(w 29 * (eval (uval5 a b d 1 v X Y) (get subs j) - eval w (sub0 F j))) := by ring
  rw [e2]
  refine nle_add h1 ?_
  rw [norm_neg, norm_mul]
  calc ‖w 29‖ * ‖eval (uval5 a b d 1 v X Y) (get subs j) - eval w (sub0 F j)‖ ≤ ε * ε :=
        mul_le_mul hθ h2 (norm_nonneg _) hε0
    _ = ε ^ 2 := (sq ε).symm

/-- The equations of order `2, …, 5` are at most `ε²`. -/
theorem eqJ_small {ε : ℝ} {j : ℕ} (hrep : ChartRep F w a b d v ρ X Y) (hbase : baseF F = true)
    (hj : j ∈ [2, 3, 4, 5]) (hfl : (eqT F j).2 = true) (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hL : ∀ i ∈ L2, ‖w i‖ ≤ ε)
    (hP : ‖eval (uval5 a b d 1 v X Y) (get tops j) + w 29 * eval (uval5 a b d 1 v X Y) (get subs
        j)‖ ≤ ε ^ 2) :
    ‖eval w (eqJ F j)‖ ≤ ε ^ 2 := by
  have h := eqT_approx hrep hbase (List.mem_cons_of_mem _ hj) hfl hw hε0 hε1 hL
  have e : eval w (eqJ F j) = (eval w (eqT F j).1 - (eval (uval5 a b d 1 v X Y) (get tops j) +
      w 29 * eval (uval5 a b d 1 v X Y) (get subs j))) + (eval (uval5 a b d 1 v X Y) (get tops j) +
      w 29 * eval (uval5 a b d 1 v X Y) (get subs j)) := by
    unfold eqJ
    ring
  rw [e]
  exact nle_add h hP

/-- The first equation is at most `ε²`. -/
theorem eq1_small {ε : ℝ} (hrep : ChartRep F w a b d v ρ X Y) (hbase : baseF F = true)
    (hfl : (eqT F 1).2 = true) (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hL : ∀ i ∈ L2, ‖w i‖ ≤ ε)
    (hP : ‖eval (uval5 a b d 1 v X Y) (get tops 1) + w 29 * eval (uval5 a b d 1 v X Y) (get subs
        1) -
      ρ * hessDet a b d X Y ^ 3‖ ≤ ε ^ 2) :
    ‖eval w (eq1 F)‖ ≤ ε ^ 2 := by
  obtain ⟨-, -, hc1, -, -⟩ := baseF_facts hbase
  have h := eqT_approx hrep hbase (by simp : (1 : ℕ) ∈ [1, 2, 3, 4, 5]) hfl hw hε0 hε1 hL
  have hc : ‖eval w F.c1‖ ≤ 1 := norm_eval_int hw F.c1 hc1
  have e : eval w (eq1 F) = eval w F.c1 *
      ((eval w (eqT F 1).1 - (eval (uval5 a b d 1 v X Y) (get tops 1) + w 29 * eval (uval5 a b d
          1 v X Y) (get subs 1))) +
        (eval (uval5 a b d 1 v X Y) (get tops 1) + w 29 * eval (uval5 a b d 1 v X Y) (get subs 1) -
          ρ * hessDet a b d X Y ^ 3)) := by
    unfold eq1 eq1Of
    rw [eval_sub, eval_mul, eval_mul, eval_pow, hrep.D, hrep.hrho]
    ring
  rw [e, norm_mul]
  exact (mul_le_mul hc (nle_add h hP) (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

end Chart

/-! ## The division by the scale -/

/-- **The equation divided by the scale.** Let the equation `e` be at most `‖sc‖²` at the point
`w` of the chart, whose small coordinates are `sc` times the coordinates `ω, z₁, …, z₄` (at the
places `1, 3, …, 6` of the scaled point). Then `toG e` is at most `‖sc‖` at the scaled point. -/
theorem G_small {e : QPoly} (hpost : (postG e).2 = true) {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1)
    {sc om : C7} (hsc0 : sc ≠ 0) (hsc1 : ‖sc‖ ≤ 1) (hL : ∀ i ∈ L2, ‖w i‖ ≤ ‖sc‖)
    (h026 : w 0 * w 26 = 1) (h1 : w 1 = w 26) (h2 : w 2 = sc) (h32 : sc * om = w 32)
    (h33 : sc * w 3 = w 33) (h34 : sc * w 4 = w 34) (h35 : sc * w 5 = w 35)
    (h29 : sc * w 6 = w 29) (he : ‖eval w e‖ ≤ ‖sc‖ ^ 2) :
    ‖eval (Function.update w 1 om) (toG e)‖ ≤ ‖sc‖ := by
  obtain ⟨hie, hvars, hdiv, -⟩ := postG_facts hpost
  -- the truncation
  have ht : ‖eval w (truncL L2 e)‖ ≤ ‖sc‖ ^ 2 := by
    have h := norm_trunc_le hw (norm_nonneg sc) hsc1 L2_nodup hL e hie
    have e' : eval w (truncL L2 e) = eval w e + -(eval w e - eval w (truncL L2 e)) := by ring
    rw [e']
    refine nle_add he ?_
    rw [norm_neg]
    exact h
  -- `W` is moved and cancelled
  have hRW : eval w (toRW e) = eval w (truncL L2 e) := by
    have e26 : eval w (xC 26) = w 1 := by rw [xC, eval_var, h1]
    rw [toRW, UProd.eval_cancelXW w h026, eval_substVar, e26, Function.update_eq_self]
  -- the scaled point
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → C7, w' = Function.update w 1 om := ⟨_, rfl⟩
  rw [← hw']
  have w'k : ∀ k, k ≠ 1 → w' k = w k := by
    intro k hk
    rw [hw', Function.update_of_ne hk]
  have w'1 : w' 1 = om := by rw [hw', Function.update_self]
  obtain ⟨hs1, hnd⟩ := subsChk_facts base_facts.2
  obtain ⟨w2, hw2⟩ : ∃ w2 : ℕ → C7, w2 = applyAll w' subsPi := ⟨_, rfl⟩
  have hm : ∀ i s, (i, s) ∈ subsPi → w2 i = eval w' s := by
    rw [hw2]
    exact applyAll_mem _ subsPi hnd
  have hx : ∀ k, eval w' (mul (xC 2) (xC k)) = w' 2 * w' k := by
    intro k
    simp only [eval_mul, xC, eval_var]
  have m32 : ((32 : ℕ), mul (xC 2) (xC 1)) ∈ subsPi := by
    unfold subsPi
    simp
  have m33 : ((33 : ℕ), mul (xC 2) (xC 3)) ∈ subsPi := by
    unfold subsPi
    simp
  have m34 : ((34 : ℕ), mul (xC 2) (xC 4)) ∈ subsPi := by
    unfold subsPi
    simp
  have m35 : ((35 : ℕ), mul (xC 2) (xC 5)) ∈ subsPi := by
    unfold subsPi
    simp
  have m29 : ((29 : ℕ), mul (xC 2) (xC 6)) ∈ subsPi := by
    unfold subsPi
    simp
  have hagree : ∀ k ∈ vsRW, w2 k = w k := by
    intro k hk
    simp [vsRW] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hw2, applyAll_notMem w' subsPi 0 (subsPi_ne (by decide)), w'k 0 (by decide)]
    · rw [hw2, applyAll_notMem w' subsPi 26 (subsPi_ne (by decide)), w'k 26 (by decide)]
    · rw [hm 29 _ m29, hx, w'k 2 (by decide), w'k 6 (by decide), h2, h29]
    · rw [hw2, applyAll_notMem w' subsPi 30 (subsPi_ne (by decide)), w'k 30 (by decide)]
    · rw [hw2, applyAll_notMem w' subsPi 31 (subsPi_ne (by decide)), w'k 31 (by decide)]
    · rw [hm 32 _ m32, hx, w'k 2 (by decide), w'1, h2, h32]
    · rw [hm 33 _ m33, hx, w'k 2 (by decide), w'k 3 (by decide), h2, h33]
    · rw [hm 34 _ m34, hx, w'k 2 (by decide), w'k 4 (by decide), h2, h34]
    · rw [hm 35 _ m35, hx, w'k 2 (by decide), w'k 5 (by decide), h2, h35]
  have hRp : eval w' (toRpi e) = eval w (toRW e) := by
    rw [toRpi, UProd.eval_substAll' w' subsPi _ hs1, ← hw2]
    exact eval_congr_vars vsRW (toRW e) hvars hagree
  -- the division
  have e3 := congrArg (eval w') hdiv
  rw [eval_normalize, eval_sub, eval_mul, xC, eval_var, eval_nil, w'k 2 (by decide), h2] at e3
  have hkey : sc * eval w' (toG e) = eval w (truncL L2 e) := by
    rw [← hRW, ← hRp]
    exact (sub_eq_zero.mp e3).symm
  have hpos : 0 < ‖sc‖ := norm_pos_iff.mpr hsc0
  have hmul : ‖sc‖ * ‖eval w' (toG e)‖ ≤ ‖sc‖ * ‖sc‖ := by
    have e5 : ‖sc‖ * ‖eval w' (toG e)‖ = ‖eval w (truncL L2 e)‖ := by rw [← norm_mul, hkey]
    rw [e5, ← sq]
    exact ht
  exact le_of_mul_le_mul_left hmul hpos

/-! ## The residues -/

/-- A `7`-integral polynomial which is small at a point is small at every congruent point. -/
theorem res_small {G : QPoly} (hG : intOK G = true) {w w0 : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1)
    (hw0 : ∀ i, ‖w0 i‖ ≤ 1) (hd : ∀ i, ‖w i - w0 i‖ < 1) (h : ‖eval w G‖ < 1) :
    ‖eval w0 G‖ < 1 :=
  small_of_sub h (UCensus.norm_eval_sub_lt hw hw0 hd G hG)

/-- The polynomial of the fibre: the residues of `a, f`, and `W` cleared. -/
theorem fib_small {G : QPoly} {w0 : ℕ → C7} {a0 f0 : ℕ} (h30 : w0 30 = (a0 : C7))
    (h31 : w0 31 = (f0 : C7)) (h026 : w0 0 * w0 26 = 1) (hT : ‖w0 0‖ = 1)
    (h : ‖eval w0 G‖ < 1) : ‖eval w0 (clearW (specAF a0 f0 G))‖ < 1 := by
  rw [eval_clearW w0 _ h026, norm_mul, norm_pow, hT, one_pow, one_mul,
    eval_specAF w0 a0 f0 G h30 h31]
  exact h

theorem fib_unit {G : QPoly} {w0 : ℕ → C7} {a0 f0 : ℕ} (h30 : w0 30 = (a0 : C7))
    (h31 : w0 31 = (f0 : C7)) (h026 : w0 0 * w0 26 = 1) (hT : ‖w0 0‖ = 1)
    (h : ‖eval w0 G‖ = 1) : ‖eval w0 (clearW (specAF a0 f0 G))‖ = 1 := by
  rw [eval_clearW w0 _ h026, norm_mul, norm_pow, hT, one_pow, one_mul,
    eval_specAF w0 a0 f0 G h30 h31]
  exact h

/-- **`D` on the family is a unit at the residue point.** Here `w` is the point of the chart,
where `D` is a unit, `wc` is a congruent point with `W` at the places `1` and `26`, and the
small coordinates of `w` are small. -/
theorem Dc_unit {F : FamData} (hD : intOK (famD F) = true) {w wc : ℕ → C7}
    (hw : ∀ i, ‖w i‖ ≤ 1) (hwc : ∀ i, ‖wc i‖ ≤ 1) (hd : ∀ i, ‖wc i - w i‖ < 1)
    (h1 : wc 1 = wc 26) (h32 : ‖w 32‖ < 1) (h33 : ‖w 33‖ < 1) (h34 : ‖w 34‖ < 1)
    (h35 : ‖w 35‖ < 1) (hu : ‖eval w (famD F)‖ = 1) (om : C7) :
    ‖eval (Function.update wc 1 om) (famDc F)‖ = 1 := by
  have e26 : eval (Function.update wc 1 om) (xC 26) = wc 1 := by
    rw [xC, eval_var, Function.update_of_ne (by decide : (26 : ℕ) ≠ 1), h1]
  rw [famDc, eval_substVar, e26, Function.update_idem, Function.update_eq_self]
  simp only [substAll]
  rw [eval_substVar, eval_cC, eval_substVar, eval_cC, eval_substVar, eval_cC, eval_substVar,
    eval_cC, Nat.cast_zero]
  obtain ⟨wz, hwz⟩ : ∃ wz : ℕ → C7, wz = Function.update (Function.update (Function.update
      (Function.update wc 35 0) 34 0) 33 0) 32 0 := ⟨_, rfl⟩
  rw [← hwz]
  have z : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  have hwzi : ∀ i, ‖wz i‖ ≤ 1 := by
    rw [hwz]
    exact upd_le z (upd_le z (upd_le z (upd_le z hwc)))
  have hdz : ∀ i, ‖wz i - w i‖ < 1 := by
    rw [hwz]
    refine upd_sub_lt_left ?_ (upd_sub_lt_left ?_ (upd_sub_lt_left ?_ (upd_sub_lt_left ?_ hd)))
    · rw [zero_sub, norm_neg]
      exact h32
    · rw [zero_sub, norm_neg]
      exact h33
    · rw [zero_sub, norm_neg]
      exact h34
    · rw [zero_sub, norm_neg]
      exact h35
  exact unit_of_cong hu (UCensus.norm_eval_sub_lt hwzi hw hdz (famD F) hD)

/-- One equation, from the point of the chart to the residue point of the fibre. -/
theorem one_small {e : QPoly} (hpost : (postG e).2 = true) {w wc : ℕ → C7} {sc om : C7}
    {a0 f0 : ℕ} (hw : ∀ i, ‖w i‖ ≤ 1) (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1)
    (hL : ∀ i ∈ L2, ‖w i‖ ≤ ‖sc‖) (h026 : w 0 * w 26 = 1) (h1 : w 1 = w 26) (h2 : w 2 = sc)
    (h32 : sc * om = w 32) (h33 : sc * w 3 = w 33) (h34 : sc * w 4 = w 34)
    (h35 : sc * w 5 = w 35) (h29 : sc * w 6 = w 29) (he : ‖eval w e‖ ≤ ‖sc‖ ^ 2)
    (hom : ‖om‖ ≤ 1) (hwc : ∀ i, ‖wc i‖ ≤ 1) (hd : ∀ i, ‖w i - wc i‖ < 1)
    (h30 : wc 30 = (a0 : C7)) (h31 : wc 31 = (f0 : C7)) (hc026 : wc 0 * wc 26 = 1)
    (hT : ‖wc 0‖ = 1) :
    ‖eval (Function.update wc 1 om) (clearW (specAF a0 f0 (postG e).1))‖ < 1 := by
  obtain ⟨-, -, -, hiG⟩ := postG_facts hpost
  rw [postG_fst]
  have hG := G_small hpost hw hsc0 hsc.le hL h026 h1 h2 h32 h33 h34 h35 h29 he
  have hG1 : ‖eval (Function.update w 1 om) (toG e)‖ < 1 := lt_of_le_of_lt hG hsc
  have hG0 : ‖eval (Function.update wc 1 om) (toG e)‖ < 1 :=
    res_small hiG (upd_le hom hw) (upd_le hom hwc) (upd_sub_lt (nself om) hd) hG1
  refine fib_small ?_ ?_ ?_ ?_ hG0
  · rw [Function.update_of_ne (by decide : (30 : ℕ) ≠ 1)]
    exact h30
  · rw [Function.update_of_ne (by decide : (31 : ℕ) ≠ 1)]
    exact h31
  · rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (26 : ℕ) ≠ 1)]
    exact hc026
  · rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
    exact hT

/-! ## The fibre at a place -/

/-- **The polynomials of the fibre at the residue point.** The point of the chart represents the
place, the small coordinates are `sc` times integral numbers `ω, z₁, …, z₄`, and the normalized
coefficients vanish to the order `‖θ‖²`. Replace the parameters `a, f` and the scaled normal
coordinates `zᵢ` by their residues, and put `ω` at the place `1`: at this point the five
polynomials of the fibre are small and `D` is a unit. -/
theorem fibre_small {F : FamData} (hchk : famChk F = true)
    {T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 om b d v ρ X Y : C7}
    (hrep : ChartRep F (wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) a b d v ρ X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1) (ha : ‖a‖ ≤ 1) (hf : ‖f‖ ≤ 1) (hsc0 : sc ≠ 0)
    (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1) (rO : sc * om = Om) (r1 : sc * z1 = n1)
    (r2 : sc * z2 = n2) (r3 : sc * z3 = n3) (r4 : sc * z4 = th) {a0 f0 c1 c2 c3 c4 : ℕ}
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖f - (f0 : C7)‖ < 1) (k1 : ‖z1 - (c1 : C7)‖ < 1)
    (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1)
    (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : ‖eval (uval5 a b d 1 v X Y) (get tops 1) + th * eval (uval5 a b d 1 v X Y) (get subs 1) -
      ρ * hessDet a b d X Y ^ 3‖ ≤ ‖th‖ ^ 2)
    (hPj : ∀ j ∈ [2, 3, 4, 5],
      ‖eval (uval5 a b d 1 v X Y) (get tops j) + th * eval (uval5 a b d 1 v X Y) (get subs j)‖ ≤
          ‖th‖ ^ 2) :
    ‖eval (Function.update (wN T W sc (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) th (a0 : C7) (f0 :
        C7) Om n1 n2 n3) 1 om) (fibG (famG F) a0 f0).g1‖ < 1 ∧
    ‖eval (Function.update (wN T W sc (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) th (a0 : C7) (f0 :
        C7) Om n1 n2 n3) 1 om) (fibG (famG F) a0 f0).g2‖ < 1 ∧
    ‖eval (Function.update (wN T W sc (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) th (a0 : C7) (f0 :
        C7) Om n1 n2 n3) 1 om) (fibG (famG F) a0 f0).g3‖ < 1 ∧
    ‖eval (Function.update (wN T W sc (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) th (a0 : C7) (f0 :
        C7) Om n1 n2 n3) 1 om) (fibG (famG F) a0 f0).g4‖ < 1 ∧
    ‖eval (Function.update (wN T W sc (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) th (a0 : C7) (f0 :
        C7) Om n1 n2 n3) 1 om) (fibG (famG F) a0 f0).g5‖ < 1 ∧
    ‖eval (Function.update (wN T W sc (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) th (a0 : C7) (f0 :
        C7) Om n1 n2 n3) 1 om) (clearW (specAF a0 f0 (famDc F)))‖ = 1 := by
  obtain ⟨hbase, ⟨f1, f2, f3, f4, f5⟩, ⟨p1, p2, p3, p4, p5⟩⟩ := famChk_facts hchk
  obtain ⟨-, -, -, -, hiD⟩ := baseF_facts hbase
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7, w = wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 := ⟨_, rfl⟩
  obtain ⟨wc, hwc⟩ : ∃ wc : ℕ → C7, wc = wN T W sc (c1 : C7) (c2 : C7) (c3 : C7) (c4 : C7) th (a0
      : C7) (f0 : C7) Om n1 n2 n3 := ⟨_, rfl⟩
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
  have bO : ‖Om‖ ≤ ‖sc‖ := mul_le_sc rO hom
  have b1 : ‖n1‖ ≤ ‖sc‖ := mul_le_sc r1 i1
  have b2 : ‖n2‖ ≤ ‖sc‖ := mul_le_sc r2 i2
  have b3 : ‖n3‖ ≤ ‖sc‖ := mul_le_sc r3 i3
  have bth : ‖th‖ ≤ ‖sc‖ := mul_le_sc r4 i4
  -- the coordinates of the point of the chart
  have w0 : w 0 = T := by rw [hw, wN0]
  have w1 : w 1 = W := by rw [hw, wN1]
  have w2 : w 2 = sc := by rw [hw, wN2]
  have w3 : w 3 = z1 := by rw [hw, wN3]
  have w4 : w 4 = z2 := by rw [hw, wN4]
  have w5 : w 5 = z3 := by rw [hw, wN5]
  have w6 : w 6 = z4 := by rw [hw, wN6]
  have w26 : w 26 = W := by rw [hw, wN26]
  have w29 : w 29 = th := by rw [hw, wN29]
  have w32 : w 32 = Om := by rw [hw, wN32]
  have w33 : w 33 = n1 := by rw [hw, wN33]
  have w34 : w 34 = n2 := by rw [hw, wN34]
  have w35 : w 35 = n3 := by rw [hw, wN35]
  have hwi : ∀ i, ‖w i‖ ≤ 1 := by
    rw [hw]
    exact wN_le hT.le hW.le hsc1 i1 i2 i3 i4 (bth.trans hsc1) ha hf (bO.trans hsc1)
      (b1.trans hsc1) (b2.trans hsc1) (b3.trans hsc1)
  have hL : ∀ i ∈ L2, ‖w i‖ ≤ ‖sc‖ := by
    intro i hi
    simp [L2] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [w29]
      exact bth
    · rw [w32]
      exact bO
    · rw [w33]
      exact b1
    · rw [w34]
      exact b2
    · rw [w35]
      exact b3
  -- the equations are small
  have hsq : ‖th‖ ^ 2 ≤ ‖sc‖ ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul bth bth (norm_nonneg _) (norm_nonneg _)
  have E1 : ‖eval w (eq1 F)‖ ≤ ‖sc‖ ^ 2 := by
    refine eq1_small hrep hbase f1 hwi (norm_nonneg _) hsc1 hL ?_
    rw [w29]
    exact hP1.trans hsq
  have EJ : ∀ j ∈ [2, 3, 4, 5], (eqT F j).2 = true → ‖eval w (eqJ F j)‖ ≤ ‖sc‖ ^ 2 := by
    intro j hj hfl
    refine eqJ_small hrep hbase hj hfl hwi (norm_nonneg _) hsc1 hL ?_
    rw [w29]
    exact (hPj j hj).trans hsq
  -- the residue point
  have hwci : ∀ i, ‖wc i‖ ≤ 1 := by
    rw [hwc]
    exact wN_le hT.le hW.le hsc1 (TPoint.norm_nat_le_one c1) (TPoint.norm_nat_le_one c2)
      (TPoint.norm_nat_le_one c3) (TPoint.norm_nat_le_one c4) (bth.trans hsc1)
      (TPoint.norm_nat_le_one a0) (TPoint.norm_nat_le_one f0) (bO.trans hsc1) (b1.trans hsc1)
      (b2.trans hsc1) (b3.trans hsc1)
  have hdw : ∀ i, ‖w i - wc i‖ < 1 := by
    rw [hw, hwc]
    exact wN_sub_lt (nself T) (nself W) (nself sc) k1 k2 k3 k4 (nself th) ca cf (nself Om)
      (nself n1) (nself n2) (nself n3)
  have c0 : wc 0 = T := by rw [hwc, wN0]
  have c1' : wc 1 = W := by rw [hwc, wN1]
  have c26 : wc 26 = W := by rw [hwc, wN26]
  have c30 : wc 30 = (a0 : C7) := by rw [hwc, wN30]
  have c31 : wc 31 = (f0 : C7) := by rw [hwc, wN31]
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
  have q35 : sc * w 5 = w 35 := by
    rw [w5, w35]
    exact r3
  have q29 : sc * w 6 = w 29 := by
    rw [w6, w29]
    exact r4
  have s026 : wc 0 * wc 26 = 1 := by
    rw [c0, c26]
    exact hTW
  have sT : ‖wc 0‖ = 1 := by
    rw [c0]
    exact hT
  -- one equation
  have key : ∀ e : QPoly, (postG e).2 = true → ‖eval w e‖ ≤ ‖sc‖ ^ 2 →
      ‖eval (Function.update wc 1 om) (clearW (specAF a0 f0 (postG e).1))‖ < 1 :=
    fun e hpost he => one_small hpost hwi hsc0 hsc hL t026 t1 w2 q32 q33 q34 q35 q29 he hom hwci
      hdw c30 c31 s026 sT
  have m2 : (2 : ℕ) ∈ [2, 3, 4, 5] := by simp
  have m3 : (3 : ℕ) ∈ [2, 3, 4, 5] := by simp
  have m4 : (4 : ℕ) ∈ [2, 3, 4, 5] := by simp
  have m5 : (5 : ℕ) ∈ [2, 3, 4, 5] := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fibG_g1, famG_g1]
    exact key _ p1 E1
  · rw [fibG_g2, famG_g2]
    exact key _ p2 (EJ 2 m2 f2)
  · rw [fibG_g3, famG_g3]
    exact key _ p3 (EJ 3 m3 f3)
  · rw [fibG_g4, famG_g4]
    exact key _ p4 (EJ 4 m4 f4)
  · rw [fibG_g5, famG_g5]
    exact key _ p5 (EJ 5 m5 f5)
  · have hu : ‖eval w (famD F)‖ = 1 := by
      rw [hrep.D]
      exact hD
    have hdc : ∀ i, ‖wc i - w i‖ < 1 := by
      intro i
      rw [norm_sub_rev]
      exact hdw i
    have hDc := Dc_unit hiD hwi hwci hdc (by rw [c1', c26])
      (by rw [w32]; exact lt_of_le_of_lt bO hsc) (by rw [w33]; exact lt_of_le_of_lt b1 hsc)
      (by rw [w34]; exact lt_of_le_of_lt b2 hsc) (by rw [w35]; exact lt_of_le_of_lt b3 hsc)
      hu om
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

/-! ## The derivations at a point -/

/-- **A checked derivation**: its end is `T - t₀`, and `T ≡ t₀`. -/
theorem chkB_sound {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {bt : BuiltN} {S U : List QPoly}
    (h : chkB bt S U = true) (hS : ∀ s ∈ S, ‖eval w s‖ < 1) (hU : ∀ u ∈ U, ‖eval w u‖ = 1) :
    ∃ t0 : ℕ, bt.pt = some t0 ∧ ‖w 0 - (t0 : C7)‖ < 1 := by
  unfold chkB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h2⟩ := h
  generalize hr : run nvB bt.steps S U = o at h2
  cases o with
  | none => exact absurd h2 Bool.false_ne_true
  | some SU =>
    obtain ⟨S', U'⟩ := SU
    have h3 : endN bt.pt S' = true := h2
    generalize hp : bt.pt = pt at h3
    cases pt with
    | none =>
      have h4 : decide (const nvB 1 ∈ S') = true := h3
      exact (run_empty hw hr hS hU (of_decide_eq_true h4)).elim
    | some t0 =>
      have h4 : decide (linVar nvB 0 t0 ∈ S') = true := h3
      exact ⟨t0, rfl, run_point hw hr hS hU (of_decide_eq_true h4)⟩

theorem units_ok {w : ℕ → C7} {dual : Bool} {Du : QPoly} (oD : shOK Du = true)
    (hT : ‖w 0‖ = 1) (hU : ‖eval w (unit1 dual)‖ = 1) (hD : ‖eval w Du‖ = 1) :
    ∀ u ∈ [Cen22.vX, unit1 dual, sh Du], ‖eval w u‖ = 1 := by
  intro u hu
  rcases List.mem_cons.mp hu with h | hu
  · rw [h, Cen22.vX, eval_var]
    exact hT
  rcases List.mem_cons.mp hu with h | hu
  · rw [h]
    exact hU
  rw [List.mem_singleton.mp hu, eval_sh _ _ oD]
  exact hD

/-- **A checked direction.** -/
theorem dir_sound {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {dual : Bool} {G : G5} {Du : QPoly}
    (h : dirChkP dual G Du = true) (h1 : ‖eval w G.g1‖ < 1) (h2 : ‖eval w G.g2‖ < 1)
    (h3 : ‖eval w G.g3‖ < 1) (h4 : ‖eval w G.g4‖ < 1) (h5 : ‖eval w G.g5‖ < 1)
    (hT : ‖w 0‖ = 1) (hU : ‖eval w (unit1 dual)‖ = 1) (hD : ‖eval w Du‖ = 1) :
    ∃ t0 : ℕ, (buildD dual (G.map sh) (sh Du)).pt = some t0 ∧ ‖w 0 - (t0 : C7)‖ < 1 := by
  unfold dirChkP at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, oD⟩, hB⟩ := h
  refine chkB_sound hw hB ?_ (units_ok oD hT hU hD)
  intro s hs
  rcases List.mem_cons.mp hs with e | hs
  · rw [e, eval_sh _ _ o1]
    exact h1
  rcases List.mem_cons.mp hs with e | hs
  · rw [e, eval_sh _ _ o2]
    exact h2
  rcases List.mem_cons.mp hs with e | hs
  · rw [e, eval_sh _ _ o3]
    exact h3
  rcases List.mem_cons.mp hs with e | hs
  · rw [e, eval_sh _ _ o4]
    exact h4
  rw [List.mem_singleton.mp hs, eval_sh _ _ o5]
  exact h5

/-- **The coefficient of `ω` is a product of units**: it cannot be small. -/
theorem phase_sound {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {dual : Bool} {A Du : QPoly}
    (h : phaseChk dual A Du = true) (hA : ‖eval w A‖ < 1) (hT : ‖w 0‖ = 1)
    (hU : ‖eval w (unit1 dual)‖ = 1) (hD : ‖eval w Du‖ = 1) : False := by
  unfold phaseChk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨oA, oD⟩, h2⟩ := h
  generalize hr : run nvB (buildA (badOf dual (sh Du)) (toFP 0 (sh A))).1 [sh A]
    [Cen22.vX, unit1 dual, sh Du] = o at h2
  cases o with
  | none => exact absurd h2 Bool.false_ne_true
  | some SU =>
    obtain ⟨S', U'⟩ := SU
    have h3 : decide (const nvB 1 ∈ S') = true := h2
    refine run_empty hw hr ?_ (units_ok oD hT hU hD) (of_decide_eq_true h3)
    intro s hs
    rw [List.mem_singleton.mp hs, eval_sh _ _ oA]
    exact hA

/-! ## The census at a place -/

/-- A normalized direction: the first nonzero residue is `1`. -/
def IsDir (c1 c2 c3 c4 : ℕ) : Prop :=
  (c1 = 1 ∧ c2 < 7 ∧ c3 < 7 ∧ c4 < 7) ∨ (c1 = 0 ∧ c2 = 1 ∧ c3 < 7 ∧ c4 < 7) ∨
    (c1 = 0 ∧ c2 = 0 ∧ c3 = 1 ∧ c4 < 7) ∨ (c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 1)

/-- The parts of the check of a fibre. -/
theorem fibChk_facts {dual : Bool} {G : G5} {Dc : QPoly} {a f : ℕ}
    (h : fibChkN dual G Dc a f = true) :
    phaseChk dual (specOne (fibG G a f).g1) (clearW (specAF a f Dc)) = true ∧
      dirs1 dual (fibG G a f) (clearW (specAF a f Dc)) = true ∧
      dirs2 dual (fibG G a f) (clearW (specAF a f Dc)) = true ∧
      dirs3 dual (fibG G a f) (clearW (specAF a f Dc)) = true ∧
      dirs4 dual (fibG G a f) (clearW (specAF a f Dc)) = true := by
  have h' : (phaseChk dual (specOne (fibG G a f).g1) (clearW (specAF a f Dc)) &&
      dirs1 dual (fibG G a f) (clearW (specAF a f Dc)) &&
      dirs2 dual (fibG G a f) (clearW (specAF a f Dc)) &&
      dirs3 dual (fibG G a f) (clearW (specAF a f Dc)) &&
      dirs4 dual (fibG G a f) (clearW (specAF a f Dc))) = true := h
  simp only [Bool.and_eq_true] at h'
  exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

/-- **Every normalized direction of a checked fibre is checked.** -/
theorem fibChk_dir {dual : Bool} {G : G5} {Dc : QPoly} {a f : ℕ}
    (h : fibChkN dual G Dc a f = true) {c1 c2 c3 c4 : ℕ} (hc : IsDir c1 c2 c3 c4) :
    dirChkP dual (dirG (fibG G a f) c1 c2 c3 c4) (clearW (specAF a f Dc)) = true := by
  obtain ⟨-, h1, h2, h3, h4⟩ := fibChk_facts h
  rcases hc with ⟨rfl, hc2, hc3, hc4⟩ | ⟨rfl, rfl, hc3, hc4⟩ | ⟨rfl, rfl, rfl, hc4⟩ |
    ⟨rfl, rfl, rfl, rfl⟩
  · have h1' : ((List.range 7).all fun (x : ℕ) => (List.range 7).all fun (y : ℕ) =>
        (List.range 7).all fun (z : ℕ) =>
          dirChkP dual (dirG (fibG G a f) 1 x y z) (clearW (specAF a f Dc))) = true := h1
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h1' c2
      (List.mem_range.mpr hc2)) c3 (List.mem_range.mpr hc3)) c4 (List.mem_range.mpr hc4)
  · have h2' : ((List.range 7).all fun (y : ℕ) => (List.range 7).all fun (z : ℕ) =>
        dirChkP dual (dirG (fibG G a f) 0 1 y z) (clearW (specAF a f Dc))) = true := h2
    exact List.all_eq_true.mp (List.all_eq_true.mp h2' c3 (List.mem_range.mpr hc3)) c4
      (List.mem_range.mpr hc4)
  · have h3' : ((List.range 7).all fun (z : ℕ) =>
        dirChkP dual (dirG (fibG G a f) 0 0 1 z) (clearW (specAF a f Dc))) = true := h3
    exact List.all_eq_true.mp h3' c4 (List.mem_range.mpr hc4)
  · exact h4

/-- **The normal census at a place.** Under the hypotheses of `fibre_small`, let the residues
`(c₁, c₂, c₃, c₄)` of the scaled normal coordinates be a normalized direction, and let the
fibre `(a₀, f₀)` be checked. Then the derivation of this direction ends with `T - t₀`, and
`T ≡ t₀`. The number `t₀` depends only on the family, the fibre and the direction. -/
theorem normal_dir {dual : Bool} {F : FamData} (hchk : famChk F = true) {a0 f0 : ℕ}
    (hfib : fibChkN dual (famG F) (famDc F) a0 f0 = true)
    {T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 om b d v ρ X Y : C7}
    (hrep : ChartRep F (wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) a b d v ρ X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ w : ℕ → C7, w 0 = T → ‖eval w (unit1 dual)‖ = 1) (ha : ‖a‖ ≤ 1) (hf : ‖f‖ ≤ 1)
    (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (hom : ‖om‖ ≤ 1) (rO : sc * om = Om) (r1 : sc * z1 = n1)
    (r2 : sc * z2 = n2) (r3 : sc * z3 = n3) (r4 : sc * z4 = th) {c1 c2 c3 c4 : ℕ}
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖f - (f0 : C7)‖ < 1) (k1 : ‖z1 - (c1 : C7)‖ < 1)
    (k2 : ‖z2 - (c2 : C7)‖ < 1) (k3 : ‖z3 - (c3 : C7)‖ < 1) (k4 : ‖z4 - (c4 : C7)‖ < 1)
    (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : ‖eval (uval5 a b d 1 v X Y) (get tops 1) + th * eval (uval5 a b d 1 v X Y) (get subs 1) -
      ρ * hessDet a b d X Y ^ 3‖ ≤ ‖th‖ ^ 2)
    (hPj : ∀ j ∈ [2, 3, 4, 5],
      ‖eval (uval5 a b d 1 v X Y) (get tops j) + th * eval (uval5 a b d 1 v X Y) (get subs j)‖ ≤
          ‖th‖ ^ 2)
    (hdir : IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, (buildD dual ((dirG (fibG (famG F) a0 f0) c1 c2 c3 c4).map sh)
      (sh (clearW (specAF a0 f0 (famDc F))))).pt = some t0 ∧ ‖T - (t0 : C7)‖ < 1 := by
  obtain ⟨s1, s2, s3, s4, s5, sD⟩ := fibre_small hchk hrep hTW hT ha hf hsc0 hsc hom rO r1 r2
    r3 r4 ca cf k1 k2 k3 k4 hD hP1 hPj
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℕ → C7, w0 = Function.update (wN T W sc (c1 : C7) (c2 : C7) (c3 : C7)
      (c4 : C7) th (a0 : C7) (f0 : C7) Om n1 n2 n3) 1 om := ⟨_, rfl⟩
  rw [← hw0] at s1 s2 s3 s4 s5 sD
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  have hsc1 : ‖sc‖ ≤ 1 := hsc.le
  have hw0i : ∀ i, ‖w0 i‖ ≤ 1 := by
    rw [hw0]
    exact upd_le hom (wN_le hT.le hW.le hsc1 (TPoint.norm_nat_le_one c1)
      (TPoint.norm_nat_le_one c2) (TPoint.norm_nat_le_one c3) (TPoint.norm_nat_le_one c4)
      ((mul_le_sc r4 (int_of_cong k4)).trans hsc1) (TPoint.norm_nat_le_one a0)
      (TPoint.norm_nat_le_one f0) ((mul_le_sc rO hom).trans hsc1)
      ((mul_le_sc r1 (int_of_cong k1)).trans hsc1) ((mul_le_sc r2 (int_of_cong k2)).trans hsc1)
      ((mul_le_sc r3 (int_of_cong k3)).trans hsc1))
  have e0 : w0 0 = T := by rw [hw0, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), wN0]
  have e3 : w0 3 = (c1 : C7) := by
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
  have hres := dir_sound hw0i (fibChk_dir hfib hdir)
    (by rw [eval_dirG1 w0 _ c1 c2 c3 c4 e3 e4 e5 e6]; exact s1)
    (by rw [eval_dirG2 w0 _ c1 c2 c3 c4 e3 e4 e5 e6]; exact s2)
    (by rw [eval_dirG3 w0 _ c1 c2 c3 c4 e3 e4 e5 e6]; exact s3)
    (by rw [eval_dirG4 w0 _ c1 c2 c3 c4 e3 e4 e5 e6]; exact s4)
    (by rw [eval_dirG5 w0 _ c1 c2 c3 c4 e3 e4 e5 e6]; exact s5) hT0 (hU w0 e0) sD
  rw [e0] at hres
  exact hres

/-- **Phase A.** Under the hypotheses of `fibre_small` with `ω = 1` and all `zᵢ` small — that
is, the scale is `Ω` and it is larger than every normal coordinate — the checked fibre gives a
contradiction: the coefficient of `ω` in the first equation is a product of units. -/
theorem phaseA {dual : Bool} {F : FamData} (hchk : famChk F = true) {a0 f0 : ℕ}
    (hfib : fibChkN dual (famG F) (famDc F) a0 f0 = true)
    {T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 b d v ρ X Y : C7}
    (hrep : ChartRep F (wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) a b d v ρ X Y)
    (hTW : T * W = 1) (hT : ‖T‖ = 1)
    (hU : ∀ w : ℕ → C7, w 0 = T → ‖eval w (unit1 dual)‖ = 1) (ha : ‖a‖ ≤ 1) (hf : ‖f‖ ≤ 1)
    (hsc0 : sc ≠ 0) (hsc : ‖sc‖ < 1) (rO : sc = Om) (r1 : sc * z1 = n1)
    (r2 : sc * z2 = n2) (r3 : sc * z3 = n3) (r4 : sc * z4 = th)
    (ca : ‖a - (a0 : C7)‖ < 1) (cf : ‖f - (f0 : C7)‖ < 1) (k1 : ‖z1‖ < 1) (k2 : ‖z2‖ < 1)
    (k3 : ‖z3‖ < 1) (k4 : ‖z4‖ < 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hP1 : ‖eval (uval5 a b d 1 v X Y) (get tops 1) + th * eval (uval5 a b d 1 v X Y) (get subs 1) -
      ρ * hessDet a b d X Y ^ 3‖ ≤ ‖th‖ ^ 2)
    (hPj : ∀ j ∈ [2, 3, 4, 5],
      ‖eval (uval5 a b d 1 v X Y) (get tops j) + th * eval (uval5 a b d 1 v X Y) (get subs j)‖ ≤
          ‖th‖ ^ 2) : False := by
  have z0 : ∀ x : C7, ‖x‖ < 1 → ‖x - ((0 : ℕ) : C7)‖ < 1 := by
    intro x hx
    rw [Nat.cast_zero, sub_zero]
    exact hx
  have hom : ‖(((1 : ℕ) : C7))‖ ≤ 1 := TPoint.norm_nat_le_one 1
  have rO' : sc * (((1 : ℕ) : C7)) = Om := by rw [Nat.cast_one, mul_one, rO]
  obtain ⟨s1, -, -, -, -, sD⟩ := fibre_small hchk hrep hTW hT ha hf hsc0 hsc hom rO' r1 r2 r3
    r4 ca cf (z0 z1 k1) (z0 z2 k2) (z0 z3 k3) (z0 z4 k4) hD hP1 hPj
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℕ → C7, w0 = Function.update
      (wN T W sc ((0 : ℕ) : C7) ((0 : ℕ) : C7) ((0 : ℕ) : C7) ((0 : ℕ) : C7) th (a0 : C7)
        (f0 : C7) Om n1 n2 n3) 1 ((1 : ℕ) : C7) := ⟨_, rfl⟩
  rw [← hw0] at s1 sD
  have hW : ‖W‖ = 1 := by
    have h := congrArg norm hTW
    rw [norm_mul, hT, one_mul, norm_one] at h
    exact h
  have hsc1 : ‖sc‖ ≤ 1 := hsc.le
  have hw0i : ∀ i, ‖w0 i‖ ≤ 1 := by
    rw [hw0]
    exact upd_le hom (wN_le hT.le hW.le hsc1 (TPoint.norm_nat_le_one 0)
      (TPoint.norm_nat_le_one 0) (TPoint.norm_nat_le_one 0) (TPoint.norm_nat_le_one 0)
      ((mul_le_sc r4 k4.le).trans hsc1) (TPoint.norm_nat_le_one a0)
      (TPoint.norm_nat_le_one f0) ((mul_le_sc rO' hom).trans hsc1)
      ((mul_le_sc r1 k1.le).trans hsc1) ((mul_le_sc r2 k2.le).trans hsc1)
      ((mul_le_sc r3 k3.le).trans hsc1))
  have e0 : w0 0 = T := by rw [hw0, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), wN0]
  have e1 : w0 1 = ((1 : ℕ) : C7) := by rw [hw0, Function.update_self]
  have e3 : w0 3 = ((0 : ℕ) : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (3 : ℕ) ≠ 1), wN3]
  have e4 : w0 4 = ((0 : ℕ) : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (4 : ℕ) ≠ 1), wN4]
  have e5 : w0 5 = ((0 : ℕ) : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (5 : ℕ) ≠ 1), wN5]
  have e6 : w0 6 = ((0 : ℕ) : C7) := by
    rw [hw0, Function.update_of_ne (by decide : (6 : ℕ) ≠ 1), wN6]
  have hT0 : ‖w0 0‖ = 1 := by
    rw [e0]
    exact hT
  have hA : ‖eval w0 (specOne (fibG (famG F) a0 f0).g1)‖ < 1 := by
    rw [eval_specOne w0 _ e1 e3 e4 e5 e6]
    exact s1
  exact phase_sound hw0i (fibChk_facts hfib).1 hA hT0 (hU w0 e0) sD

end NahmDR.Norm22
