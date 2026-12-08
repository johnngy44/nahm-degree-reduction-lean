import NahmDR.Trunc16Defs

/-!
# The first-order chain with `T W = 1` cancelled

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 16. The
semantics of `Trunc16Defs.lean`.

* `eval_cancel01`: where `T W = 1` (the variables `0` and `1`), `cancel01` changes no value.
* `substAllC_ok`: a flag that is `true` at the end was `true` at the start.
* `approx_substAllC`: `Trunc22.approx_substAllJ` for the chain with the cancellations, at a point
  with `T W = 1` whose substituted variables lie in `[lo, n)` with `2 ≤ lo` (so the substitutions
  leave `T` and `W` alone).
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Deriv7 NahmDR.FlatExtra NahmDR.Trunc22

namespace NahmDR.Trunc16

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem evalMon_cancel01 (v : ℕ → R) (h : v 0 * v 1 = 1) :
    ∀ m : Mon, evalMon v (cancelMon01 m) = evalMon v m
  | [] => rfl
  | [_] => rfl
  | b :: a :: es => by
    have e1 : evalMon v (b :: a :: es) = v 0 ^ b * (v 1 ^ a * evalMonAux v 2 es) := rfl
    have e2 : evalMon v (cancelMon01 (b :: a :: es)) =
        v 0 ^ (b - min a b) * (v 1 ^ (a - min a b) * evalMonAux v 2 es) := rfl
    have hk1 : min a b ≤ a := min_le_left _ _
    have hk2 : min a b ≤ b := min_le_right _ _
    have hb : v 0 ^ b = v 0 ^ (b - min a b) * v 0 ^ min a b := by
      rw [← pow_add, Nat.sub_add_cancel hk2]
    have ha : v 1 ^ a = v 1 ^ (a - min a b) * v 1 ^ min a b := by
      rw [← pow_add, Nat.sub_add_cancel hk1]
    have hone : v 0 ^ min a b * v 1 ^ min a b = 1 := by rw [← mul_pow, h, one_pow]
    rw [e1, e2, hb, ha]
    linear_combination (-(v 0 ^ (b - min a b) * v 1 ^ (a - min a b) *
      evalMonAux v 2 es)) * hone

/-- **Cancelling `T W = 1` does not change the value where `T W = 1`.** -/
theorem eval_cancel01 (v : ℕ → R) (h : v 0 * v 1 = 1) (p : QPoly) :
    eval v (cancel01 p) = eval v p := by
  rw [cancel01, eval_normalize, eval_eq_sum, eval_eq_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨m, c⟩ := t
  simp only [Function.comp_apply]
  rw [evalMon_cancel01 v h]

end Alg

/-- One step of the chain, unfolded. -/
theorem substAllC_cons (L : List ℕ) (i : ℕ) (s : QPoly) (S : List (ℕ × QPoly))
    (p : QPoly × QPoly) (ok : Bool) {q q' : QPoly × QPoly}
    (hq : q = substVarJ i (partL L 0 s) (partL L 1 s) p) (hq' : q' = (cancel01 q.1, cancel01 q.2)) :
    substAllC L ((i, s) :: S) p ok = substAllC L S q' (ok && pairOK L q') := by
  rw [hq', hq]
  rfl

/-- A flag that is `true` at the end was `true` at the start. -/
theorem substAllC_ok {L : List ℕ} :
    ∀ (S : List (ℕ × QPoly)) (p : QPoly × QPoly) (ok : Bool),
      (substAllC L S p ok).2 = true → ok = true
  | [], _, _, h => h
  | (i, s) :: S, p, ok, h => by
    obtain ⟨q, hq⟩ : ∃ q : QPoly × QPoly, q = substVarJ i (partL L 0 s) (partL L 1 s) p :=
      ⟨_, rfl⟩
    obtain ⟨q', hq'⟩ : ∃ q' : QPoly × QPoly, q' = (cancel01 q.1, cancel01 q.2) := ⟨_, rfl⟩
    rw [substAllC_cons L i s S p ok hq hq'] at h
    have h' := substAllC_ok S q' _ h
    rw [Bool.and_eq_true] at h'
    exact h'.1

/-- **The chain with the cancellations.** As `Trunc22.approx_substAllJ`, at a point with
`T W = 1`: the variables of `[lo, n)` are replaced by `7`-integral polynomials in the other
variables, `2 ≤ lo`, the small variables are outside `[lo, n)`, and the flag is `true`. Then the
value of the resulting pair differs from the value of the exact chain by at most `ε²`. -/
theorem approx_substAllC {w : ℕ → C7} {ε : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {L : List ℕ} (hnd : L.Nodup) (hL : ∀ i ∈ L, ‖w i‖ ≤ ε) {lo n : ℕ}
    (hout : ∀ i ∈ L, i < lo ∨ n ≤ i) (hlo : 2 ≤ lo) (h01 : w 0 * w 1 = 1) :
    ∀ (S : List (ℕ × QPoly)) (p : QPoly × QPoly) (ok : Bool),
      (∀ is ∈ S, ((lo ≤ is.1 ∧ is.1 < n) ∧
        ∀ t ∈ is.2, ∀ k, lo ≤ k → k < n → t.1.getD k 0 = 0) ∧ intOK is.2 = true) →
      pairOK L p = true → (substAllC L S p ok).2 = true →
      ‖eval w (substAllC L S p ok).1.1 + eval w (substAllC L S p ok).1.2 -
        (eval w (substAll S p.1) + eval w (substAll S p.2))‖ ≤ ε ^ 2
  | [], p, ok, _, _, _ => by
    have e : eval w (substAllC L [] p ok).1.1 + eval w (substAllC L [] p ok).1.2 -
        (eval w (substAll [] p.1) + eval w (substAll [] p.2)) = 0 := sub_self _
    rw [e, norm_zero]
    exact sq_nonneg ε
  | (i, s) :: S, p, ok, h, hp, hflag => by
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
    obtain ⟨q', hq'⟩ : ∃ q' : QPoly × QPoly, q' = (cancel01 q.1, cancel01 q.2) := ⟨_, rfl⟩
    have eA := substAllC_cons L i s S p ok hq hq'
    have eB1 : substAll ((i, s) :: S) p.1 = substAll S (substVar i s p.1) := rfl
    have eB2 : substAll ((i, s) :: S) p.2 = substAll S (substVar i s p.2) := rfl
    rw [eA] at hflag
    have hok := substAllC_ok S q' _ hflag
    rw [Bool.and_eq_true] at hok
    have ih := approx_substAllC hw hε0 hε1 hnd hL hout hlo h01 S q' _ hS hok.2 hflag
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
    have h01' : w2 0 * w2 1 = 1 := by
      rw [hw2, UProd.applyAll_of_out w S (fun is his => (hS' is his).1) 0 (Or.inl (by omega)),
        UProd.applyAll_of_out w S (fun is his => (hS' is his).1) 1 (Or.inl (by omega))]
      exact h01
    have tr : ‖eval w2 q.1 + eval w2 q.2 -
        (eval w2 (substVar i s p.1) + eval w2 (substVar i s p.2))‖ ≤ ε ^ 2 := by
      rw [hq]
      exact approx_substVarJ hw2le hε0 hε1 hnd hw2L hiL s hsi p hp
    have e1 : eval w (substAll S q'.1) = eval w2 q.1 := by
      rw [UProd.eval_substAll' w S _ hS', ← hw2, hq']
      exact eval_cancel01 w2 h01' q.1
    have e1' : eval w (substAll S q'.2) = eval w2 q.2 := by
      rw [UProd.eval_substAll' w S _ hS', ← hw2, hq']
      exact eval_cancel01 w2 h01' q.2
    have e2 : eval w (substAll S (substVar i s p.1)) = eval w2 (substVar i s p.1) := by
      rw [hw2]
      exact UProd.eval_substAll' w S _ hS'
    have e2' : eval w (substAll S (substVar i s p.2)) = eval w2 (substVar i s p.2) := by
      rw [hw2]
      exact UProd.eval_substAll' w S _ hS'
    rw [e1, e1'] at ih
    rw [eA, eB1, eB2, e2, e2']
    have e3 : eval w (substAllC L S q' (ok && pairOK L q')).1.1 +
        eval w (substAllC L S q' (ok && pairOK L q')).1.2 -
        (eval w2 (substVar i s p.1) + eval w2 (substVar i s p.2)) =
        (eval w (substAllC L S q' (ok && pairOK L q')).1.1 +
          eval w (substAllC L S q' (ok && pairOK L q')).1.2 - (eval w2 q.1 + eval w2 q.2)) +
        (eval w2 q.1 + eval w2 q.2 -
          (eval w2 (substVar i s p.1) + eval w2 (substVar i s p.2))) := by ring
    rw [e3]
    exact nle_add ih tr

end NahmDR.Trunc16
