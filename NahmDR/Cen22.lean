import NahmDR.Cen22Data
import NahmDR.Lead5
import NahmDR.UProd
import NahmDR.TPoint
import NahmDR.UCensus

/-!
# The leading census of Lemma 22.3: from the fibres to the places

"Classification of symmetric rank-two modular Nahm sums" (arXiv:2611.12868), Section 22.4.
`leading_point`: let `(a, b; b, d)` be integral in `ℂ₇` with regular residue, let `X, Y` be a
point with `X, 1 + X, Y, 1 + Y, D` units, and let the shifts have a pole, `‖B‖, ‖C‖ ≤ β`,
`β ≥ 7`, `‖θ‖ β = 1`. Suppose `λ₁ = r`, `λ₂ = λ₃ = 0`. Let `f` be the fibre of the residues of
`a, b, d`, of the direction `(θB, θC)` and of `ρ = θ² r`. If `f` is not one of the 32 curve
fibres, then the fibre has a point `(x₀, y₀)` and `X ≡ x₀`, `Y ≡ y₀`: all such places have the
same residue point.

The proof joins three things.
* `Lead5.lean`: the leading forms `top₁ - θ² r D³`, `top₂`, `top₃` are at most `‖θ‖` at the point
  of the universal calculator.
* The chart (`eval_chartOf`): the universal variables are substituted by their expressions in
  `X, Y, a, b, d`, the powers of `𝔇` are divided out, and the parameters are replaced by their
  residues (`UCensus.norm_eval_sub_lt`). This shows that the three polynomials of the fibre are
  small at `(X, Y)` and that its five units are units.
* `Cen22Data.censusAll_ok` and the soundness of the derivation checker (`Deriv7.run_sound`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1

namespace NahmDR.Cen22

/-! ## Lists and substitutions -/

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem getD_of_length_le (m : Mon) (k : ℕ) (h : m.length ≤ k) : m.getD k 0 = 0 := by
  apply List.getD_eq_default
  exact h

theorem getD_replicate_zero : ∀ (n k : ℕ), (List.replicate n (0 : ℕ)).getD k 0 = 0
  | 0, k => by simp
  | n + 1, 0 => by simp [List.replicate_succ]
  | n + 1, k + 1 => by
    rw [List.replicate_succ, List.getD_cons_succ]
    exact getD_replicate_zero n k

theorem evalMonAux_append_zeros (v : ℕ → R) :
    ∀ (l : Mon) (i k : ℕ), evalMonAux v i (l ++ List.replicate k 0) = evalMonAux v i l
  | [], i, k => by
    rw [List.nil_append, evalMonAux_replicate]
    rfl
  | e :: es, i, k => by
    have ih := evalMonAux_append_zeros v es (i + 1) k
    simp only [List.cons_append, evalMonAux, ih]

/-- Padding the monomials does not change the value. -/
theorem eval_padC (v : ℕ → R) (p : QPoly) : eval v (padC p) = eval v p := by
  have h1 : evalMon v (List.replicate nvC 0) = 1 := evalMonAux_replicate v 0 nvC
  rw [padC, eval_eq_sum, eval_eq_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨m, c⟩ := t
  simp only [Function.comp_apply]
  rw [evalMon_mulMon, h1, mul_one]

/-- Dropping the exponents of the absent variables does not change the value. -/
theorem eval_sh (v : ℕ → R) (p : QPoly) (hp : shOK p = true) : eval v (sh p) = eval v p := by
  rw [sh, eval_eq_sum, eval_eq_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨m, c⟩ := t
  have h1 : decide (m = [m.getD 0 0, m.getD 1 0] ++ List.replicate 34 0) = true :=
    List.all_eq_true.mp hp (m, c) ht
  have h2 : m = [m.getD 0 0, m.getD 1 0] ++ List.replicate 34 0 := of_decide_eq_true h1
  have h3 : evalMon v ([m.getD 0 0, m.getD 1 0] ++ List.replicate 34 0) =
      evalMon v [m.getD 0 0, m.getD 1 0] := evalMonAux_append_zeros v _ 0 34
  rw [← h2] at h3
  simp only [Function.comp_apply]
  rw [h3]

theorem applyAll_mem (v : ℕ → R) : ∀ L : List (ℕ × QPoly), (L.map Prod.fst).Nodup →
    ∀ i s, (i, s) ∈ L → applyAll v L i = eval v s
  | [], _, _, _, h => by simp at h
  | (j, t) :: L, hnd, i, s, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with h' | h'
    · rw [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      simp only [applyAll, Function.update_self]
    · have hij : i ≠ j := by
        rintro rfl
        exact hnd.1 (List.mem_map.mpr ⟨_, h', rfl⟩)
      rw [applyAll, Function.update_of_ne hij]
      exact applyAll_mem v L hnd.2 i s h'

theorem applyAll_notMem (v : ℕ → R) :
    ∀ (L : List (ℕ × QPoly)) (k : ℕ), (∀ is ∈ L, is.1 ≠ k) → applyAll v L k = v k
  | [], _, _ => rfl
  | (i, s) :: L, k, h => by
    have hi : i ≠ k := h (i, s) (by simp)
    rw [applyAll, Function.update_of_ne (Ne.symm hi)]
    exact applyAll_notMem v L k fun is his => h is (List.mem_cons_of_mem _ his)

theorem subsChk_facts {lo n : ℕ} {L : List (ℕ × QPoly)} (h : subsChk lo n L = true) :
    (∀ is ∈ L, (lo ≤ is.1 ∧ is.1 < n) ∧
      ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0) ∧ (L.map Prod.fst).Nodup := by
  unfold subsChk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun is his => ?_, of_decide_eq_true h2⟩
  have h3 : (decide (lo ≤ is.1 ∧ is.1 < n) &&
      is.2.all fun t => (List.range (n - lo)).all fun k => decide (t.1.getD (k + lo) 0 = 0)) =
      true := List.all_eq_true.mp h1 is his
  rw [Bool.and_eq_true, List.all_eq_true] at h3
  refine ⟨of_decide_eq_true h3.1, fun t ht k hk1 hk2 => ?_⟩
  have hm : ((List.range (n - lo)).all fun k => decide (t.1.getD (k + lo) 0 = 0)) = true :=
    h3.2 t ht
  have h5 : decide (t.1.getD (k - lo + lo) 0 = 0) = true :=
    List.all_eq_true.mp hm (k - lo) (List.mem_range.mpr (by omega))
  have h6 : t.1.getD (k - lo + lo) 0 = 0 := of_decide_eq_true h5
  rwa [Nat.sub_add_cancel hk1] at h6

end Alg

/-! ## The facts from the checks -/

theorem chart_facts : subsChk 2 30 subsC = true ∧ lowChk = true ∧
    ([1, 2, 3].all fun j => midChk (lowerD (j + 1) (get tops j))) = true ∧
    intOK cE0 = true ∧ intOK cF2 = true ∧ intOK cF3 = true ∧ intOK Dch = true ∧
    intOK cQ1 = true := by
  have h := chartChk_ok
  unfold chartChk at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    h.1.2, h.2⟩

theorem low_facts {j : ℕ} (hj : j ∈ [1, 2, 3]) :
    normalize (sub (get tops j)
      (mul (pow 30 (var 30 2) (j + 1)) (lowerD (j + 1) (get tops j)))) = [] := by
  have hlow : lowChk = true := chart_facts.2.1
  have h1 : decide (normalize (sub (get tops j)
      (mul (pow 30 (var 30 2) (j + 1)) (lowerD (j + 1) (get tops j)))) = []) = true :=
    List.all_eq_true.mp hlow j hj
  exact of_decide_eq_true h1

theorem mid_facts {j : ℕ} (hj : j ∈ [1, 2, 3]) :
    midChk (lowerD (j + 1) (get tops j)) = true :=
  List.all_eq_true.mp chart_facts.2.2.1 j hj

/-- The variables substituted in the chart are not `6`, `7`. -/
theorem subsC_fst : (subsC.map Prod.fst).all (fun i => decide (i ≠ 6 ∧ i ≠ 7)) = true := by
  native_decide

theorem subsC_ne {is : ℕ × QPoly} (h : is ∈ subsC) : is.1 ≠ 6 ∧ is.1 ≠ 7 := by
  have h1 : decide (is.1 ≠ 6 ∧ is.1 ≠ 7) = true :=
    List.all_eq_true.mp subsC_fst is.1 (List.mem_map.mpr ⟨is, h, rfl⟩)
  exact of_decide_eq_true h1

theorem mem2 : ((2 : ℕ), Dch) ∈ subsC := by
  unfold subsC
  apply List.mem_append_left
  apply List.mem_append_left
  simp

theorem mem3 : ((3 : ℕ), add (xC 32) (xC 1)) ∈ subsC := by
  unfold subsC
  apply List.mem_append_left
  apply List.mem_append_left
  simp

theorem mem4 : ((4 : ℕ), neg (xC 31)) ∈ subsC := by
  unfold subsC
  apply List.mem_append_left
  apply List.mem_append_left
  simp

theorem mem5 : ((5 : ℕ), add (xC 30) (xC 0)) ∈ subsC := by
  unfold subsC
  apply List.mem_append_left
  apply List.mem_append_left
  simp

theorem memP {k : ℕ} (hk : k ≤ 10) : (8 + k, evalPQ nvC k (xC 0)) ∈ subsC := by
  unfold subsC
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

theorem memQ {k : ℕ} (hk : k ≤ 10) : (19 + k, evalPQ nvC k (xC 1)) ∈ subsC := by
  unfold subsC
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

/-! ## The point of the chart -/

section Point

variable {F : Type*} [Field F] [CharZero F]

/-- The point of the chart: `X, Y` at `0, 1`, the direction at `6, 7`, the matrix at
`30, 31, 32` and `ρ` at `33`. -/
def wC (a b d u v rho X Y : F) (i : ℕ) : F :=
  if i = 0 then X else if i = 1 then Y else if i = 6 then u else if i = 7 then v else
    if i = 30 then a else if i = 31 then b else if i = 32 then d else
      if i = 33 then rho else 0

theorem wC0 (a b d u v rho X Y : F) : wC a b d u v rho X Y 0 = X := by simp [wC]

theorem wC1 (a b d u v rho X Y : F) : wC a b d u v rho X Y 1 = Y := by simp [wC]

theorem wC6 (a b d u v rho X Y : F) : wC a b d u v rho X Y 6 = u := by simp [wC]

theorem wC7 (a b d u v rho X Y : F) : wC a b d u v rho X Y 7 = v := by simp [wC]

theorem wC30 (a b d u v rho X Y : F) : wC a b d u v rho X Y 30 = a := by simp [wC]

theorem wC31 (a b d u v rho X Y : F) : wC a b d u v rho X Y 31 = b := by simp [wC]

theorem wC32 (a b d u v rho X Y : F) : wC a b d u v rho X Y 32 = d := by simp [wC]

theorem wC33 (a b d u v rho X Y : F) : wC a b d u v rho X Y 33 = rho := by simp [wC]

theorem eval_Dch (a b d u v rho X Y : F) :
    eval (wC a b d u v rho X Y) Dch = hessDet a b d X Y := by
  simp only [Dch, xC, eval_sub, eval_mul, eval_add, eval_var, wC30, wC0, wC32, wC1, wC31,
    hessDet]
  ring

theorem eval_evalPQC (v : ℕ → F) (k : ℕ) (u : QPoly) :
    eval v (evalPQ nvC k u) = evalP k (eval v u) := by
  rw [evalPQ, eval_hornerQ, evalP_eq_hornerVal]

/-- **The chart**: a polynomial of the universal variables, substituted into the chart, has at
the point of the chart its value at the point of the universal calculator. -/
theorem eval_chartOf (a b d u v rho X Y : F) (p : QPoly) (hp : midChk p = true) :
    eval (wC a b d u v rho X Y) (chartOf p) = eval (uval5 a b d u v X Y) p := by
  obtain ⟨hs1, hnd⟩ := subsChk_facts chart_facts.1
  obtain ⟨w, hw⟩ : ∃ w : ℕ → F, w = applyAll (wC a b d u v rho X Y) subsC := ⟨_, rfl⟩
  have hwm : ∀ i s, (i, s) ∈ subsC → w i = eval (wC a b d u v rho X Y) s := by
    rw [hw]
    exact applyAll_mem _ subsC hnd
  have w2 : w 2 = hessDet a b d X Y := by rw [hwm 2 _ mem2, eval_Dch]
  have w3 : w 3 = d + Y := by
    rw [hwm 3 _ mem3]
    simp only [xC, eval_add, eval_var, wC32, wC1]
  have w4 : w 4 = -b := by
    rw [hwm 4 _ mem4]
    simp only [xC, eval_neg, eval_var, wC31]
  have w5 : w 5 = a + X := by
    rw [hwm 5 _ mem5]
    simp only [xC, eval_add, eval_var, wC30, wC0]
  have w6 : w 6 = u := by
    rw [hw, applyAll_notMem _ subsC 6 fun is his => (subsC_ne his).1, wC6]
  have w7 : w 7 = v := by
    rw [hw, applyAll_notMem _ subsC 7 fun is his => (subsC_ne his).2, wC7]
  have wP : ∀ k ≤ 10, w (8 + k) = evalP k X := by
    intro k hk
    rw [hwm _ _ (memP hk), eval_evalPQC, xC, eval_var, wC0]
  have wQ : ∀ k ≤ 10, w (19 + k) = evalP k Y := by
    intro k hk
    rw [hwm _ _ (memQ hk), eval_evalPQC, xC, eval_var, wC1]
  have hsub : eval (wC a b d u v rho X Y) (chartOf p) = eval w p := by
    rw [chartOf, UProd.eval_substAll' _ subsC _ hs1, ← hw, eval_padC]
  rw [hsub]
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
  · rw [h, w2, uv2]
  · rw [h, w3, uv3]
  · rw [h, w4, uv4]
  · rw [h, w5, uv5]
  · rw [h, w6, uv6]
  · rw [h, w7, uv7]
  · rw [uv_P a b d u v X Y h.1 h.2]
    have e := wP (k - 8) (by omega)
    rw [show 8 + (k - 8) = k by omega] at e
    exact e
  · rw [uv_Q a b d u v X Y h.1 h.2]
    have e := wQ (k - 19) (by omega)
    rw [show 19 + (k - 19) = k by omega] at e
    exact e

/-- `topⱼ = 𝔇^{j+1}` times its lowered form. -/
theorem eval_tops_low (v : ℕ → F) {j : ℕ} (hj : j ∈ [1, 2, 3]) :
    eval v (get tops j) = v 2 ^ (j + 1) * eval v (lowerD (j + 1) (get tops j)) := by
  have e := congrArg (eval v) (low_facts hj)
  rw [eval_normalize, eval_sub, eval_mul, eval_pow, eval_var, eval_nil] at e
  exact sub_eq_zero.mp e

/-- The specialization to a fibre does not change the value at a point whose parameters are the
residues of the fibre. -/
theorem eval_specF (f : Fib) (X Y : F) (p : QPoly) :
    eval (wC (f.a : F) (f.b : F) (f.d : F) (f.u : F) (f.v : F) (f.rho : F) X Y) (specF f p) =
      eval (wC (f.a : F) (f.b : F) (f.d : F) (f.u : F) (f.v : F) (f.rho : F) X Y) p := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → F,
      w = wC (f.a : F) (f.b : F) (f.d : F) (f.u : F) (f.v : F) (f.rho : F) X Y := ⟨_, rfl⟩
  have e30 : eval w (cC f.a) = w 30 := by
    rw [cC, eval_const, algebraMap_F, Rat.cast_natCast, hw, wC30]
  have e31 : eval w (cC f.b) = w 31 := by
    rw [cC, eval_const, algebraMap_F, Rat.cast_natCast, hw, wC31]
  have e32 : eval w (cC f.d) = w 32 := by
    rw [cC, eval_const, algebraMap_F, Rat.cast_natCast, hw, wC32]
  have e6 : eval w (cC f.u) = w 6 := by
    rw [cC, eval_const, algebraMap_F, Rat.cast_natCast, hw, wC6]
  have e7 : eval w (cC f.v) = w 7 := by
    rw [cC, eval_const, algebraMap_F, Rat.cast_natCast, hw, wC7]
  have e33 : eval w (cC f.rho) = w 33 := by
    rw [cC, eval_const, algebraMap_F, Rat.cast_natCast, hw, wC33]
  rw [← hw]
  simp only [specF, substAll]
  rw [eval_substVar, e33, Function.update_eq_self, eval_substVar, e7, Function.update_eq_self,
    eval_substVar, e6, Function.update_eq_self, eval_substVar, e32, Function.update_eq_self,
    eval_substVar, e31, Function.update_eq_self, eval_substVar, e30, Function.update_eq_self]

end Point

/-! ## The derivation of a fibre at a point -/

/-- **A checked fibre has a point, and every point of the fibre is congruent to it.** -/
theorem fibCheckB_sound {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) {bt : Built} {S U : List QPoly}
    (h : fibCheckB bt S U = true) (hS : ∀ s ∈ S, ‖eval w s‖ < 1)
    (hU : ∀ u ∈ U, ‖eval w u‖ = 1) :
    ∃ xy : ℕ × ℕ, bt.pt = some xy ∧ ‖w 0 - (xy.1 : C7)‖ < 1 ∧ ‖w 1 - (xy.2 : C7)‖ < 1 := by
  unfold fibCheckB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h2⟩ := h
  generalize hr : run nvB bt.steps S U = o at h2
  cases o with
  | none => exact absurd h2 Bool.false_ne_true
  | some SU =>
    obtain ⟨S', U'⟩ := SU
    have h3 : endOK bt.pt S' = true := h2
    generalize hp : bt.pt = pt at h3
    cases pt with
    | none =>
      have h4 : decide (const nvB 1 ∈ S') = true := h3
      exact (run_empty hw hr hS hU (of_decide_eq_true h4)).elim
    | some xy =>
      have h4 : (decide (linVar nvB 0 xy.1 ∈ S') && decide (linVar nvB 1 xy.2 ∈ S')) = true := h3
      rw [Bool.and_eq_true] at h4
      exact ⟨xy, rfl, run_point hw hr hS hU (of_decide_eq_true h4.1),
        run_point hw hr hS hU (of_decide_eq_true h4.2)⟩

/-! ## The census -/

theorem specF_eq (a b d u v rho : ℕ) (p : QPoly) :
    specF ⟨a, b, d, u, v, rho⟩ p = specR rho (specUV u v (specABD a b d p)) := by
  simp only [specF, specR, specUV, specABD, substAll]

/-- **The leading census**: a fibre with regular matrix residue is a curve fibre or is checked. -/
theorem fib_ok {a b d u v rho : ℕ} (ha : a < 7) (hb : b < 7) (hd : d < 7) (huv : (u, v) ∈ dirs)
    (hr : rho < 7) (hreg : regular (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) = true) :
    isCurve ⟨a, b, d, u, v, rho⟩ = true ∨ fibCheckW cp0 ⟨a, b, d, u, v, rho⟩ = true := by
  have h0 : censusAll = true := censusAll_ok
  unfold censusAll at h0
  have h1 : censusA cp0 a = true := List.all_eq_true.mp h0 a (List.mem_range.mpr ha)
  unfold censusA at h1
  have h2 : (!regular (a : ZMod 7) (b : ZMod 7) (d : ZMod 7) ||
      censusABD (specABD a b d cp0.E0) (specABD a b d cp0.F2) (specABD a b d cp0.F3)
        (specABD a b d cp0.D) a b d) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h1 b (List.mem_range.mpr hb)) d
      (List.mem_range.mpr hd)
  rw [hreg, Bool.not_true, Bool.false_or] at h2
  unfold censusABD at h2
  have h4 : censusUV (specUV u v (specABD a b d cp0.E0)) (specUV u v (specABD a b d cp0.F2))
      (specUV u v (specABD a b d cp0.F3)) (specUV u v (specABD a b d cp0.D)) a b d u v = true :=
    List.all_eq_true.mp h2 (u, v) huv
  unfold censusUV at h4
  have h5 : (isCurve ⟨a, b, d, u, v, rho⟩ ||
      fibCheckP (specR rho (specUV u v (specABD a b d cp0.E0)))
        (specR rho (specUV u v (specABD a b d cp0.F2)))
        (specR rho (specUV u v (specABD a b d cp0.F3)))
        (specR rho (specUV u v (specABD a b d cp0.D))) ⟨a, b, d, u, v, rho⟩) = true :=
    List.all_eq_true.mp h4 rho (List.mem_range.mpr hr)
  rw [Bool.or_eq_true] at h5
  rcases h5 with h6 | h6
  · exact Or.inl h6
  · right
    rw [fibCheckW, specF_eq, specF_eq, specF_eq, specF_eq]
    exact h6

/-! ## The places -/

/-- A number congruent to an integer is integral. -/
theorem int_of_cong {x : C7} {n : ℕ} (h : ‖x - (n : C7)‖ < 1) : ‖x‖ ≤ 1 := by
  have e : x = (x - (n : C7)) + (n : C7) := by ring
  rw [e]
  exact FlatExtra.nle_add h.le (TPoint.norm_nat_le_one n)

/-- A number congruent to a unit is a unit. -/
theorem unit_of_cong {x y : C7} (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) : ‖x‖ = 1 := by
  have e : x = y + (x - y) := by ring
  have hlt : ‖x - y‖ < ‖y‖ := by
    rw [hy]
    exact h
  rw [e, ultra_norm_add_of_lt hlt, hy]

theorem theta_lt_one {θ : C7} {β : ℝ} (hβ : 1 < β) (hθ : ‖θ‖ * β = 1) : ‖θ‖ < 1 := by
  by_contra h
  have h1 : 1 ≤ ‖θ‖ := not_lt.mp h
  have h2 : β ≤ ‖θ‖ * β := le_mul_of_one_le_left (by linarith) h1
  linarith

/-! ### The point of the chart, coordinate by coordinate

These are proved by an explicit case distinction in a small context: `split_ifs` inside a proof
with many hypotheses is expensive (its discharger tries every hypothesis at every condition). -/

theorem wC_else {F : Type*} [Field F] [CharZero F] (a b d u v rho X Y : F) {i : ℕ}
    (h0 : ¬i = 0) (h1 : ¬i = 1) (h6 : ¬i = 6) (h7 : ¬i = 7) (h30 : ¬i = 30) (h31 : ¬i = 31)
    (h32 : ¬i = 32) (h33 : ¬i = 33) : wC a b d u v rho X Y i = 0 := by
  unfold wC
  rw [if_neg h0, if_neg h1, if_neg h6, if_neg h7, if_neg h30, if_neg h31, if_neg h32, if_neg h33]

/-- An integral point of the chart. -/
theorem wC_le {a b d u v rho X Y : C7} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hr : ‖rho‖ ≤ 1) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ∀ i, ‖wC a b d u v rho X Y i‖ ≤ 1 := by
  intro i
  by_cases h0 : i = 0
  · rw [h0, wC0]
    exact hX
  by_cases h1 : i = 1
  · rw [h1, wC1]
    exact hY
  by_cases h6 : i = 6
  · rw [h6, wC6]
    exact hu
  by_cases h7 : i = 7
  · rw [h7, wC7]
    exact hv
  by_cases h30 : i = 30
  · rw [h30, wC30]
    exact ha
  by_cases h31 : i = 31
  · rw [h31, wC31]
    exact hb
  by_cases h32 : i = 32
  · rw [h32, wC32]
    exact hd
  by_cases h33 : i = 33
  · rw [h33, wC33]
    exact hr
  rw [wC_else a b d u v rho X Y h0 h1 h6 h7 h30 h31 h32 h33, norm_zero]
  exact zero_le_one

/-- Two points of the chart with the same `X, Y` and congruent parameters are congruent. -/
theorem wC_sub_lt {a b d u v rho a' b' d' u' v' rho' X Y : C7} (ha : ‖a - a'‖ < 1)
    (hb : ‖b - b'‖ < 1) (hd : ‖d - d'‖ < 1) (hu : ‖u - u'‖ < 1) (hv : ‖v - v'‖ < 1)
    (hr : ‖rho - rho'‖ < 1) :
    ∀ i, ‖wC a b d u v rho X Y i - wC a' b' d' u' v' rho' X Y i‖ < 1 := by
  intro i
  by_cases h0 : i = 0
  · rw [h0, wC0, wC0, sub_self, norm_zero]
    exact zero_lt_one
  by_cases h1 : i = 1
  · rw [h1, wC1, wC1, sub_self, norm_zero]
    exact zero_lt_one
  by_cases h6 : i = 6
  · rw [h6, wC6, wC6]
    exact hu
  by_cases h7 : i = 7
  · rw [h7, wC7, wC7]
    exact hv
  by_cases h30 : i = 30
  · rw [h30, wC30, wC30]
    exact ha
  by_cases h31 : i = 31
  · rw [h31, wC31, wC31]
    exact hb
  by_cases h32 : i = 32
  · rw [h32, wC32, wC32]
    exact hd
  by_cases h33 : i = 33
  · rw [h33, wC33, wC33]
    exact hr
  rw [wC_else a b d u v rho X Y h0 h1 h6 h7 h30 h31 h32 h33,
    wC_else a' b' d' u' v' rho' X Y h0 h1 h6 h7 h30 h31 h32 h33, sub_self, norm_zero]
  exact zero_lt_one

section Place

variable {a b d u v rho X Y : C7}

/-- From the universal calculator to the chart, dividing out `D^{j+1}`. -/
theorem small_chart_low {j : ℕ} (hj : j ∈ [1, 2, 3]) (hD : ‖hessDet a b d X Y‖ = 1) {c : C7}
    (hs : ‖eval (uval5 a b d u v X Y) (get tops j) - hessDet a b d X Y ^ (j + 1) * c‖ < 1) :
    ‖eval (wC a b d u v rho X Y) (chartOf (lowerD (j + 1) (get tops j))) - c‖ < 1 := by
  rw [eval_chartOf a b d u v rho X Y _ (mid_facts hj)]
  rw [eval_tops_low _ hj, uv2] at hs
  have e : hessDet a b d X Y ^ (j + 1) * eval (uval5 a b d u v X Y) (lowerD (j + 1) (get tops j)) -
      hessDet a b d X Y ^ (j + 1) * c =
      hessDet a b d X Y ^ (j + 1) *
        (eval (uval5 a b d u v X Y) (lowerD (j + 1) (get tops j)) - c) := by ring
  rw [e, norm_mul, norm_pow, hD, one_pow, one_mul] at hs
  exact hs

end Place

/-! The four polynomials of `cp0`. The proofs unfold only `cp0` and the projection: the big
constants `cE0, …` must not be unfolded by the unifier. -/

theorem cp0_E0 : cp0.E0 = cE0 := by
  unfold cp0
  with_reducible rfl

theorem cp0_F2 : cp0.F2 = cF2 := by
  unfold cp0
  with_reducible rfl

theorem cp0_F3 : cp0.F3 = cF3 := by
  unfold cp0
  with_reducible rfl

theorem cp0_D : cp0.D = Dch := by
  unfold cp0
  with_reducible rfl

/-- **A checked fibre at a point.** If the three polynomials of the chart are small and `D` is a
unit at the point `(X, Y)` with the residues of the fibre as parameters, then the fibre has a
point and `(X, Y)` is congruent to it. -/
theorem fibre_point {f : Fib} (hchk : fibCheckW cp0 f = true) {X Y : C7} (hX : ‖X‖ = 1)
    (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1) (hY1 : ‖1 + Y‖ = 1)
    (sE : ‖eval (wC (f.a : C7) (f.b : C7) (f.d : C7) (f.u : C7) (f.v : C7) (f.rho : C7) X Y)
      cE0‖ < 1)
    (s2 : ‖eval (wC (f.a : C7) (f.b : C7) (f.d : C7) (f.u : C7) (f.v : C7) (f.rho : C7) X Y)
      cF2‖ < 1)
    (s3 : ‖eval (wC (f.a : C7) (f.b : C7) (f.d : C7) (f.u : C7) (f.v : C7) (f.rho : C7) X Y)
      cF3‖ < 1)
    (uD : ‖eval (wC (f.a : C7) (f.b : C7) (f.d : C7) (f.u : C7) (f.v : C7) (f.rho : C7) X Y)
      Dch‖ = 1) :
    ∃ xy : ℕ × ℕ, (buildW cp0 f).pt = some xy ∧
      ‖X - (xy.1 : C7)‖ < 1 ∧ ‖Y - (xy.2 : C7)‖ < 1 := by
  obtain ⟨W0, hW0⟩ : ∃ W0 : ℕ → C7, W0 = wC (f.a : C7) (f.b : C7) (f.d : C7) (f.u : C7)
      (f.v : C7) (f.rho : C7) X Y := ⟨_, rfl⟩
  rw [← hW0] at sE s2 s3 uD
  have hW0i : ∀ i, ‖W0 i‖ ≤ 1 := by
    intro i
    rw [hW0]
    unfold wC
    split_ifs
    · exact hX.le
    · exact hY.le
    · exact TPoint.norm_nat_le_one _
    · exact TPoint.norm_nat_le_one _
    · exact TPoint.norm_nat_le_one _
    · exact TPoint.norm_nat_le_one _
    · exact TPoint.norm_nat_le_one _
    · exact TPoint.norm_nat_le_one _
    · rw [norm_zero]
      exact zero_le_one
  have W00 : W0 0 = X := by rw [hW0, wC0]
  have W01 : W0 1 = Y := by rw [hW0, wC1]
  unfold fibCheckW fibCheckP at hchk
  rw [cp0_E0, cp0_F2, cp0_F3, cp0_D] at hchk
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨oE, o2⟩, o3⟩, oD⟩, hB'⟩ := hchk
  have vE : eval W0 (sh (specF f cE0)) = eval W0 cE0 := by
    rw [eval_sh _ _ oE, hW0, eval_specF]
  have v2 : eval W0 (sh (specF f cF2)) = eval W0 cF2 := by
    rw [eval_sh _ _ o2, hW0, eval_specF]
  have v3 : eval W0 (sh (specF f cF3)) = eval W0 cF3 := by
    rw [eval_sh _ _ o3, hW0, eval_specF]
  have vD : eval W0 (sh (specF f Dch)) = eval W0 Dch := by
    rw [eval_sh _ _ oD, hW0, eval_specF]
  have hS : ∀ s ∈ [sh (specF f cE0), sh (specF f cF2), sh (specF f cF3)],
      ‖eval W0 s‖ < 1 := by
    intro s hs
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, vE]
      exact sE
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, v2]
      exact s2
    rw [List.mem_singleton.mp hs, v3]
    exact s3
  have hU : ∀ s ∈ [vX, add vX one, vY, add vY one, sh (specF f Dch)], ‖eval W0 s‖ = 1 := by
    intro s hs
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, vX, eval_var, W00]
      exact hX
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, eval_add, vX, eval_var, W00, one, eval_const, map_one, add_comm]
      exact hX1
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, vY, eval_var, W01]
      exact hY
    rcases List.mem_cons.mp hs with h | hs
    · rw [h, eval_add, vY, eval_var, W01, one, eval_const, map_one, add_comm]
      exact hY1
    rw [List.mem_singleton.mp hs, vD]
    exact uD
  obtain ⟨xy, hpt, hx, hy⟩ := fibCheckB_sound hW0i hB' hS hU
  rw [W00] at hx
  rw [W01] at hy
  refine ⟨xy, ?_, hx, hy⟩
  rw [buildP] at hpt
  rw [buildW, cp0_F2, cp0_F3, cp0_D]
  exact hpt

/-- **The three leading equations in the chart**, at the actual parameters. -/
theorem chart_small {a b d B C X Y θ r : C7} {β : ℝ} (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1)
    (idd : ‖d‖ ≤ 1) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hD : ‖hessDet a b d X Y‖ = 1)
    (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ β)
    (h1 : lam a b d B C X Y 1 = r) (h2 : lam a b d B C X Y 2 = 0)
    (h3 : lam a b d B C X Y 3 = 0) :
    ‖eval (wC a b d (θ * B) (θ * C) (θ ^ 2 * r) X Y) cE0‖ < 1 ∧
      ‖eval (wC a b d (θ * B) (θ * C) (θ ^ 2 * r) X Y) cF2‖ < 1 ∧
      ‖eval (wC a b d (θ * B) (θ * C) (θ ^ 2 * r) X Y) cF3‖ < 1 := by
  have hβ1 : 1 < β := by linarith
  have hθ1 : ‖θ‖ < 1 := theta_lt_one hβ1 hθ
  have hD0 : hessDet a b d X Y ≠ 0 := by
    intro e
    rw [e, norm_zero] at hD
    exact absurd hD zero_ne_one
  have t1 := Lead5.top_one_le ia ib idd hX.le hY.le hD0 hβ1 hθ hB hC h1
  have P2 : Psi a b d B C X Y 2 = 0 := by rw [Psi, h2, mul_zero]
  have P3 : Psi a b d B C X Y 3 = 0 := by rw [Psi, h3, mul_zero]
  have t2 := Lead5.top_le_of_psi_zero ia ib idd hX.le hY.le hD0 hβ1 hθ hB hC (j := 2)
    (Or.inl rfl) (fun _ => hβ) P2
  have t3 := Lead5.top_le_of_psi_zero ia ib idd hX.le hY.le hD0 hβ1 hθ hB hC (j := 3)
    (Or.inr (Or.inl rfl)) (fun _ => hβ) P3
  have m1 : (1 : ℕ) ∈ [1, 2, 3] := by simp
  have m2 : (2 : ℕ) ∈ [1, 2, 3] := by simp
  have m3 : (3 : ℕ) ∈ [1, 2, 3] := by simp
  have e1 : hessDet a b d X Y ^ (1 + 1) * (θ ^ 2 * r * hessDet a b d X Y) =
      θ ^ 2 * (hessDet a b d X Y ^ 3 * r) := by ring
  have q1 : ‖eval (uval5 a b d (θ * B) (θ * C) X Y) (get tops 1) -
      hessDet a b d X Y ^ (1 + 1) * (θ ^ 2 * r * hessDet a b d X Y)‖ < 1 := by
    rw [e1]
    exact lt_of_le_of_lt t1 hθ1
  have q2 : ‖eval (uval5 a b d (θ * B) (θ * C) X Y) (get tops 2) -
      hessDet a b d X Y ^ (2 + 1) * 0‖ < 1 := by
    rw [mul_zero, sub_zero]
    exact lt_of_le_of_lt t2 hθ1
  have q3 : ‖eval (uval5 a b d (θ * B) (θ * C) X Y) (get tops 3) -
      hessDet a b d X Y ^ (3 + 1) * 0‖ < 1 := by
    rw [mul_zero, sub_zero]
    exact lt_of_le_of_lt t3 hθ1
  have s1 := small_chart_low (rho := θ ^ 2 * r) m1 hD q1
  have s2 := small_chart_low (rho := θ ^ 2 * r) m2 hD q2
  have s3 := small_chart_low (rho := θ ^ 2 * r) m3 hD q3
  rw [sub_zero] at s2 s3
  refine ⟨?_, ?_, ?_⟩
  · have e : eval (wC a b d (θ * B) (θ * C) (θ ^ 2 * r) X Y) cE0 =
        eval (wC a b d (θ * B) (θ * C) (θ ^ 2 * r) X Y) cQ1 -
          θ ^ 2 * r * hessDet a b d X Y := by
      rw [cE0, eval_sub, eval_mul, xC, eval_var, wC33, eval_Dch]
    rw [e, cQ1]
    exact s1
  · rw [cF2]
    exact s2
  · rw [cF3]
    exact s3

/-- **The leading census at a place.** Under the hypotheses of the header, the residue point of
`(X, Y)` is the point of the fibre. -/
theorem leading_point {a b d B C X Y θ r : C7} {β : ℝ} {a0 b0 d0 u0 v0 r0 : ℕ}
    (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7) (huv : (u0, v0) ∈ dirs) (hr0 : r0 < 7)
    (hreg : regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hnc : isCurve ⟨a0, b0, d0, u0, v0, r0⟩ = false)
    (ha : ‖a - (a0 : C7)‖ < 1) (hb : ‖b - (b0 : C7)‖ < 1) (hd : ‖d - (d0 : C7)‖ < 1)
    (hu : ‖θ * B - (u0 : C7)‖ < 1) (hv : ‖θ * C - (v0 : C7)‖ < 1)
    (hρ : ‖θ ^ 2 * r - (r0 : C7)‖ < 1)
    (hX : ‖X‖ = 1) (hX1 : ‖1 + X‖ = 1) (hY : ‖Y‖ = 1) (hY1 : ‖1 + Y‖ = 1)
    (hD : ‖hessDet a b d X Y‖ = 1) (hβ : 7 ≤ β) (hθ : ‖θ‖ * β = 1) (hB : ‖B‖ ≤ β)
    (hC : ‖C‖ ≤ β) (h1 : lam a b d B C X Y 1 = r) (h2 : lam a b d B C X Y 2 = 0)
    (h3 : lam a b d B C X Y 3 = 0) :
    ∃ xy : ℕ × ℕ, (buildW cp0 ⟨a0, b0, d0, u0, v0, r0⟩).pt = some xy ∧
      ‖X - (xy.1 : C7)‖ < 1 ∧ ‖Y - (xy.2 : C7)‖ < 1 := by
  obtain ⟨-, -, -, hiE, hi2, hi3, hiD, -⟩ := chart_facts
  have ia := int_of_cong ha
  have ib := int_of_cong hb
  have idd := int_of_cong hd
  have iu := int_of_cong hu
  have iv := int_of_cong hv
  have iρ := int_of_cong hρ
  obtain ⟨sE, sF2, sF3⟩ := chart_small ia ib idd hX hY hD hβ hθ hB hC h1 h2 h3
  obtain ⟨W, hW⟩ : ∃ W : ℕ → C7, W = wC a b d (θ * B) (θ * C) (θ ^ 2 * r) X Y := ⟨_, rfl⟩
  obtain ⟨W0, hW0⟩ : ∃ W0 : ℕ → C7, W0 = wC (a0 : C7) (b0 : C7) (d0 : C7) (u0 : C7)
      (v0 : C7) (r0 : C7) X Y := ⟨_, rfl⟩
  have uD : ‖eval W Dch‖ = 1 := by rw [hW, eval_Dch, hD]
  rw [← hW] at sE sF2 sF3
  have hWi : ∀ i, ‖W i‖ ≤ 1 := by
    rw [hW]
    exact wC_le ia ib idd iu iv iρ hX.le hY.le
  have hW0i : ∀ i, ‖W0 i‖ ≤ 1 := by
    rw [hW0]
    exact wC_le (TPoint.norm_nat_le_one a0) (TPoint.norm_nat_le_one b0)
      (TPoint.norm_nat_le_one d0) (TPoint.norm_nat_le_one u0) (TPoint.norm_nat_le_one v0)
      (TPoint.norm_nat_le_one r0) hX.le hY.le
  have hWd : ∀ i, ‖W i - W0 i‖ < 1 := by
    rw [hW0, hW]
    exact wC_sub_lt ha hb hd hu hv hρ
  have cong : ∀ p : QPoly, intOK p = true → ‖eval W p - eval W0 p‖ < 1 :=
    fun p hp => UCensus.norm_eval_sub_lt hWi hW0i hWd p hp
  have hchk : fibCheckW cp0 ⟨a0, b0, d0, u0, v0, r0⟩ = true := by
    rcases fib_ok ha0 hb0 hd0 huv hr0 hreg with h | h
    · rw [hnc] at h
      exact absurd h Bool.false_ne_true
    · exact h
  have tE : ‖eval W0 cE0‖ < 1 := small_of_sub sE (cong cE0 hiE)
  have t2 : ‖eval W0 cF2‖ < 1 := small_of_sub sF2 (cong cF2 hi2)
  have t3 : ‖eval W0 cF3‖ < 1 := small_of_sub sF3 (cong cF3 hi3)
  have tD : ‖eval W0 Dch‖ = 1 := by
    have h := cong Dch hiD
    rw [norm_sub_rev] at h
    exact unit_of_cong uD h
  rw [hW0] at tE t2 t3 tD
  exact fibre_point hchk hX hX1 hY hY1 tE t2 t3 tD

end NahmDR.Cen22
