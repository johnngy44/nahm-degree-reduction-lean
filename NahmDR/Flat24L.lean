import NahmDR.Flat24LData
import NahmDR.Wt22

/-!
# The flat fibres: the exact loci

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 15.13.
The check `locusOK` (`Flat24LDefs.lean`) says that the universal `Ψⱼ`, at the point of the locus
of family `f` (matrix `(lA, lB; lB, t)`, shifts `(lBs, lCs)`), vanish identically on `XY = 1`
(resp. `t Ψ₁ − R* D³` for `j = 1`). `locus` is the statement for the values `Psi`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Calc NahmDR.QPoly NahmDR.Univ NahmDR.Top5 NahmDR.Cen22 NahmDR.Wt22

namespace NahmDR.Con24

namespace Flat

/-! ## The loci in `ℂ₇` -/

/-- `a = t α*`. -/
def lA (f : ℕ) (t : C7) : C7 := if f ≤ 2 then 0 else t

/-- `b = 1 + t β*`. -/
def lB (f : ℕ) (t : C7) : C7 := if f ≤ 2 then 1 else 1 - t

/-- `B*`. -/
def lBs (f : ℕ) (c : C7) : C7 :=
  if f = 1 then 1 else if f = 2 then 2 else if f = 3 then -c else -(2⁻¹)

/-- `C*` (`c` is the `C` of the datum for families `1, 3`). -/
def lCs (f : ℕ) (t c : C7) : C7 :=
  if f = 1 ∨ f = 3 then c else if f = 2 then t - 2⁻¹ else -(2⁻¹)

/-- `R* = t/24 + C*²/2`. -/
def lR (f : ℕ) (t c : C7) : C7 := t * 24⁻¹ + lCs f t c ^ 2 * 2⁻¹

/-- The point of the locus polynomials: `X = x₀`, `Y = x₁ = x₂₆`, `t = x₃₂`, `c = x₃₃`. -/
def lpt (X Y t c : C7) (i : ℕ) : C7 :=
  if i = 0 then X else if i = 1 then Y else if i = 26 then Y else if i = 32 then t else
    if i = 33 then c else 0

theorem lp0 (X Y t c : C7) : lpt X Y t c 0 = X := by simp [lpt]

theorem lp1 (X Y t c : C7) : lpt X Y t c 1 = Y := by simp [lpt]

theorem lp26 (X Y t c : C7) : lpt X Y t c 26 = Y := by simp [lpt]

theorem lp32 (X Y t c : C7) : lpt X Y t c 32 = t := by simp [lpt]

theorem lp33 (X Y t c : C7) : lpt X Y t c 33 = c := by simp [lpt]

theorem ev_lT (X Y t c : C7) : eval (lpt X Y t c) lT = t := by
  rw [lT, xC, eval_var, lp32]

theorem ev_lC (X Y t c : C7) : eval (lpt X Y t c) lC = c := by
  rw [lC, xC, eval_var, lp33]

theorem ev_x0 (X Y t c : C7) : eval (lpt X Y t c) (xC 0) = X := by
  rw [xC, eval_var, lp0]

theorem ev_x1 (X Y t c : C7) : eval (lpt X Y t c) (xC 1) = Y := by
  rw [xC, eval_var, lp1]

theorem ev_x26 (X Y t c : C7) : eval (lpt X Y t c) (xC 26) = Y := by
  rw [xC, eval_var, lp26]

theorem ev_lK (v : ℕ → C7) (q : ℚ) : eval v (lK q) = algebraMap ℚ C7 q := by
  rw [lK, eval_const]

theorem half_eq : algebraMap ℚ C7 (1 / 2) = 2⁻¹ := by
  rw [map_div₀, map_one, map_ofNat, one_div]

theorem mhalf_eq : algebraMap ℚ C7 (-1 / 2) = -(2⁻¹) := by
  rw [map_div₀, map_neg, map_one, map_ofNat, neg_div, one_div]

theorem t24_eq : algebraMap ℚ C7 (1 / 24) = 24⁻¹ := by
  rw [map_div₀, map_one, map_ofNat, one_div]

theorem ev_locA (f : ℕ) (X Y t c : C7) : eval (lpt X Y t c) (locA f) = lA f t := by
  unfold locA lA
  split_ifs
  · rfl
  · exact ev_lT X Y t c

theorem ev_locB (f : ℕ) (X Y t c : C7) : eval (lpt X Y t c) (locB f) = lB f t := by
  unfold locB lB
  split_ifs
  · rw [ev_lK, map_one]
  · rw [eval_sub, ev_lK, map_one, ev_lT]

theorem ev_locBs (f : ℕ) (X Y t c : C7) : eval (lpt X Y t c) (locBs f) = lBs f c := by
  unfold locBs lBs
  split_ifs
  · rw [ev_lK, map_one]
  · rw [ev_lK, map_ofNat]
  · rw [eval_neg, ev_lC]
  · rw [ev_lK, mhalf_eq]

theorem ev_locCs (f : ℕ) (X Y t c : C7) : eval (lpt X Y t c) (locCs f) = lCs f t c := by
  unfold locCs lCs
  split_ifs
  · exact ev_lC X Y t c
  · rw [eval_sub, ev_lT, ev_lK, half_eq]
  · rw [ev_lK, mhalf_eq]

theorem ev_locR (f : ℕ) (X Y t c : C7) : eval (lpt X Y t c) (locR f) = lR f t c := by
  rw [locR, eval_add, eval_smul, eval_smul, eval_mul, ev_lT, ev_locCs, t24_eq, half_eq, lR]
  ring

theorem ev_locDet (f : ℕ) (X Y t c : C7) :
    eval (lpt X Y t c) (locDet f) = hessDet (lA f t) (lB f t) t X Y := by
  rw [locDet, eval_sub, eval_mul, eval_mul, eval_add, eval_add, ev_locA, ev_x0, ev_lT, ev_x1,
    ev_locB, hessDet]
  ring

/-! ## The substitution of the locus -/

theorem mem_locR (f : ℕ) {x : ℕ × QPoly}
    (hx : x ∈ [(7, locCs f), (6, locBs f), (5, add (locA f) (xC 0)), (4, neg (locB f)),
      (3, add lT (xC 1)), (2, locDet f)]) : x ∈ locSubs f := by
  unfold locSubs
  exact List.mem_append_right _ hx

theorem mem_locSubs (f : ℕ) :
    (2, locDet f) ∈ locSubs f ∧ (3, add lT (xC 1)) ∈ locSubs f ∧
      (4, neg (locB f)) ∈ locSubs f ∧ (5, add (locA f) (xC 0)) ∈ locSubs f ∧
        (∀ k ≤ 10, (8 + k, evalPQ nvC k (xC 0)) ∈ locSubs f) ∧
          ∀ k ≤ 10, (19 + k, evalPQ nvC k (xC 1)) ∈ locSubs f := by
  refine ⟨mem_locR f (by simp), mem_locR f (by simp), mem_locR f (by simp),
    mem_locR f (by simp), ?_, ?_⟩
  · intro k hk
    unfold locSubs
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
  · intro k hk
    unfold locSubs
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

theorem mem_locSubs67 (f : ℕ) : (6, locBs f) ∈ locSubs f ∧ (7, locCs f) ∈ locSubs f :=
  ⟨mem_locR f (by simp), mem_locR f (by simp)⟩

/-- **The substitution of the locus** is evaluation at the universal point of the locus. -/
theorem eval_locSubs {f : ℕ} (hs : subsChk 2 30 (locSubs f) = true) (X Y t c : C7)
    (p : QPoly) (hp : midChk p = true) :
    eval (lpt X Y t c) (substAll (locSubs f) (padC p)) =
      eval (uval5 (lA f t) (lB f t) t (lBs f c) (lCs f t c) X Y) p := by
  obtain ⟨hs1, hnd⟩ := subsChk_facts hs
  obtain ⟨m2, m3, m4, m5, mP, mQ⟩ := mem_locSubs f
  obtain ⟨m6, m7⟩ := mem_locSubs67 f
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7, w = applyAll (lpt X Y t c) (locSubs f) := ⟨_, rfl⟩
  have hwm : ∀ i s, (i, s) ∈ locSubs f → w i = eval (lpt X Y t c) s := by
    rw [hw]
    exact applyAll_mem _ (locSubs f) hnd
  have w2 : w 2 = hessDet (lA f t) (lB f t) t X Y := by rw [hwm 2 _ m2, ev_locDet]
  have w3 : w 3 = t + Y := by rw [hwm 3 _ m3, eval_add, ev_lT, ev_x1]
  have w4 : w 4 = -lB f t := by rw [hwm 4 _ m4, eval_neg, ev_locB]
  have w5 : w 5 = lA f t + X := by rw [hwm 5 _ m5, eval_add, ev_locA, ev_x0]
  have w6 : w 6 = lBs f c := by rw [hwm 6 _ m6, ev_locBs]
  have w7 : w 7 = lCs f t c := by rw [hwm 7 _ m7, ev_locCs]
  have wP : ∀ k ≤ 10, w (8 + k) = evalP k X := by
    intro k hk
    rw [hwm _ _ (mP k hk), eval_evalPQC, ev_x0]
  have wQ : ∀ k ≤ 10, w (19 + k) = evalP k Y := by
    intro k hk
    rw [hwm _ _ (mQ k hk), eval_evalPQC, ev_x1]
  have hsub : eval (lpt X Y t c) (substAll (locSubs f) (padC p)) = eval w p := by
    rw [UProd.eval_substAll' _ (locSubs f) _ hs1, ← hw, eval_padC]
  rw [hsub]
  refine eval_congr p fun tt ht k hk => ?_
  have hm : (decide (tt.1.length = 30) && decide (tt.1.getD 0 0 = 0) &&
      decide (tt.1.getD 1 0 = 0)) = true := List.all_eq_true.mp hp tt ht
  rw [Bool.and_eq_true, Bool.and_eq_true] at hm
  obtain ⟨⟨hl, h0⟩, h1⟩ := hm
  have hl' : tt.1.length = 30 := of_decide_eq_true hl
  have h0' : tt.1.getD 0 0 = 0 := of_decide_eq_true h0
  have h1' : tt.1.getD 1 0 = 0 := of_decide_eq_true h1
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
    exact hk (getD_of_length_le tt.1 k (by omega))
  have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ (8 ≤ k ∧ k ≤ 18) ∨
      (19 ≤ k ∧ k ≤ 29) := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · rw [h, w2, uv2]
  · rw [h, w3, uv3]
  · rw [h, w4, uv4]
  · rw [h, w5, uv5]
  · rw [h, w6, uv6]
  · rw [h, w7, uv7]
  · rw [uv_P _ _ _ _ _ X Y h.1 h.2]
    have e := wP (k - 8) (by omega)
    rw [show 8 + (k - 8) = k by omega] at e
    exact e
  · rw [uv_Q _ _ _ _ _ X Y h.1 h.2]
    have e := wQ (k - 19) (by omega)
    rw [show 19 + (k - 19) = k by omega] at e
    exact e

theorem eval_allZero {v : ℕ → C7} : ∀ p : QPoly, allZero p = true → eval v p = 0
  | [] => fun _ => rfl
  | (m, c) :: p => fun h => by
    unfold allZero at h
    rw [List.all_cons, Bool.and_eq_true] at h
    have hc : c = 0 := of_decide_eq_true h.1
    rw [eval_cons, hc, map_zero, zero_mul, zero_add]
    exact eval_allZero p h.2

/-- **The exact loci** (Proposition 15.13): on the locus of family `f`, at `XY = 1`,
`Ψ₂ = Ψ₃ = Ψ₄ = 0` and `t Ψ₁ = R* D³`. -/
theorem locus {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {j : ℕ} (hj : j ∈ [1, 2, 3, 4])
    (t c X : C7) (hX : X ≠ 0) (hD : hessDet (lA f t) (lB f t) t X X⁻¹ ≠ 0) :
    (if j = 1 then t * Psi (lA f t) (lB f t) t (lBs f c) (lCs f t c) X X⁻¹ 1 -
        lR f t c * hessDet (lA f t) (lB f t) t X X⁻¹ ^ 3
      else Psi (lA f t) (lB f t) t (lBs f c) (lCs f t c) X X⁻¹ j) = 0 := by
  have hfam : locusFam f = true := by
    refine List.all_eq_true.mp locusOK_ok f ?_
    rcases hf with rfl | rfl | rfl | rfl <;> simp
  unfold locusFam at hfam
  rw [Bool.and_eq_true] at hfam
  obtain ⟨hs, hjs⟩ := hfam
  have hj2 := List.all_eq_true.mp hjs j hj
  rw [Bool.and_eq_true] at hj2
  obtain ⟨hmid, hz⟩ := hj2
  obtain ⟨v, hv⟩ : ∃ v : ℕ → C7, v = lpt X X⁻¹ t c := ⟨_, rfl⟩
  have hv0 : v 0 * v 26 = 1 := by
    rw [hv, lp0, lp26]
    exact mul_inv_cancel₀ hX
  have hupd : Function.update v 1 (eval v (xC 26)) = v := by
    funext i
    by_cases hi : i = 1
    · rw [hi, Function.update_self, hv, ev_x26, lp1]
    · rw [Function.update_of_ne hi]
  have e0 : eval v (locRaw f j) = 0 := by
    have e1 := eval_allZero (v := v) (locPoly f j) hz
    rw [locPoly, UProd.eval_cancelXW _ hv0, eval_substVar, hupd] at e1
    exact e1
  have hpsi : eval v (substAll (locSubs f) (padC (get psi4s j))) =
      Psi (lA f t) (lB f t) t (lBs f c) (lCs f t c) X X⁻¹ j := by
    rw [hv, eval_locSubs hs X X⁻¹ t c _ hmid, eval_psi4 hD hj]
  by_cases hj1 : j = 1
  · subst hj1
    rw [if_pos rfl]
    have e2 : eval v (locRaw f 1) =
        t * Psi (lA f t) (lB f t) t (lBs f c) (lCs f t c) X X⁻¹ 1 -
          lR f t c * hessDet (lA f t) (lB f t) t X X⁻¹ ^ 3 := by
      rw [locRaw, if_pos rfl, eval_sub, eval_mul, eval_mul, eval_pow, hpsi, hv, ev_lT,
        ev_locR, ev_locDet]
    rw [← e2]
    exact e0
  · rw [if_neg hj1]
    have e2 : eval v (locRaw f j) = Psi (lA f t) (lB f t) t (lBs f c) (lCs f t c) X X⁻¹ j := by
      rw [locRaw, if_neg hj1, hpsi]
    rw [← e2]
    exact e0

end Flat

end NahmDR.Con24
