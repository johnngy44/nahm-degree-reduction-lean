import NahmDR.BP24Val

/-!
# The boundary pairs: homogeneity and the first-order computation

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.18.

* **Homogeneity** (`eval_scale`). `KA j` has weight exactly `2j` in `A₁, …, A₄` and no `D, η`;
  at `Aₖ = t αₖ` its value is `t^{2j}` times its value at `α = (ℓ² + εa, ℓ + εb, 1, Q)`.
* **Change of variables** (`eval_transKA`): `transKA` renames the variables of `KA` into those of
  the first-order computation.
* **The first-order computation** (`val_linK`, `val_e0x`): the truncated substitutions of
  `linK` and the truncated product `e0x = R X³ δ³` are exact up to one remainder in `dropL`
  (terms with `u`, `τ` or `t`, or of degree at least two in `Q, εa, εb, εR`), the same at all
  points of a family.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24

namespace NahmDR.BP

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*}

/-! ## Monomials -/

theorem evalMon_congr {v v' : ℕ → R} {m : Mon} (h : ∀ k, m.getD k 0 ≠ 0 → v k = v' k) :
    evalMon v m = evalMon v' m := by
  have := eval_congr (v := v) (v' := v') [(m, 1)] fun t ht k hk => by
    simp only [List.mem_singleton] at ht
    subst ht
    exact h k hk
  simpa using this

theorem evalMonAux_one (v : ℕ → R) :
    ∀ (m : Mon) (i : ℕ), (∀ k, m.getD k 0 = 0 ∨ v (i + k) = 1) → evalMonAux v i m = 1
  | [], _, _ => rfl
  | e :: es, i, h => by
    have ih := evalMonAux_one v es (i + 1) fun k => by
      rcases h (k + 1) with h1 | h1
      · left
        simpa using h1
      · right
        rw [show i + 1 + k = i + (k + 1) by omega]
        exact h1
    rw [evalMonAux, ih, mul_one]
    rcases h 0 with h0 | h0
    · have he : e = 0 := by simpa using h0
      rw [he, pow_zero]
    · have hv : v i = 1 := by simpa using h0
      rw [hv, one_pow]

/-! ## Homogeneity -/

/-- Scaling the first four variables by `c`. -/
theorem evalMon_scale {v v' : ℕ → R} {c : R} (hs : ∀ k, k ≤ 3 → v k = c * v' k)
    (ho : ∀ k, 3 < k → v k = v' k) (m : Mon) (h4 : m.getD 4 0 = 0) :
    evalMon v m = c ^ wdegA m * evalMon v' m := by
  have hnd : [0, 1, 2, 3].Nodup := by decide
  rw [evalMon_prodL v _ m hnd, evalMon_prodL v' _ m hnd]
  have hc : evalMon v (clearL [0, 1, 2, 3] m) = evalMon v' (clearL [0, 1, 2, 3] m) :=
    evalMon_congr fun k hk => by
      have hk' : k ∉ [0, 1, 2, 3] := fun hm => hk (getD_clearL _ m k hm)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk'
      exact ho k (by omega)
  rw [hc]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    hs 0 (by norm_num), hs 1 (by norm_num), hs 2 (by norm_num), hs 3 (by norm_num), wdegA, h4,
    add_zero, mul_pow, pow_add]
  ring

/-- **Homogeneity.** -/
theorem eval_scale {v v' : ℕ → R} {c : R} (hs : ∀ k, k ≤ 3 → v k = c * v' k)
    (ho : ∀ k, 3 < k → v k = v' k) {M : ℕ} (p : QPoly)
    (hp : ∀ t ∈ p, wdegA t.1 = M ∧ t.1.getD 4 0 = 0) : eval v p = c ^ M * eval v' p := by
  rw [eval_eq_sum, eval_eq_sum, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  rw [evalMon_scale hs ho t.1 (hp t ht).2, (hp t ht).1]
  ring

/-! ## The change of variables -/

theorem evalMon_transMon {w v : ℕ → R} (hv : ∀ k, 10 ≤ k → v k = 1) (e0 : w 0 = v 6)
    (e1 : w 1 = v 9) (e3 : w 3 = v 8) (e9 : w 9 = v 0) (e10 : w 10 = v 1) (e11 : w 11 = v 2)
    (e12 : w 12 = v 3) (e13 : w 13 = v 7) (m : Mon) (h4 : m.getD 4 0 = 0)
    (h5 : m.getD 5 0 = 0) : evalMon w (transMon m) = evalMon v m := by
  have hnd : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].Nodup := by decide
  rw [evalMon_prodL v _ m hnd]
  have hz : evalMon v (clearL [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] m) = 1 := by
    refine evalMonAux_one v _ 0 fun k => ?_
    by_cases hk : k < 10
    · left
      exact getD_clearL _ m k (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    · right
      rw [zero_add]
      exact hv k (by omega)
  rw [hz, mul_one]
  simp only [transMon, evalMon, evalMonAux, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, h4, h5, pow_zero, mul_one, one_mul]
  rw [e0, e1, e3, e9, e10, e11, e12, e13]
  ring

/-- **The change of variables** `transKA`. -/
theorem eval_transKA {w v : ℕ → R} (hv : ∀ k, 10 ≤ k → v k = 1) (e0 : w 0 = v 6)
    (e1 : w 1 = v 9) (e3 : w 3 = v 8) (e9 : w 9 = v 0) (e10 : w 10 = v 1) (e11 : w 11 = v 2)
    (e12 : w 12 = v 3) (e13 : w 13 = v 7) (p : QPoly)
    (hp : ∀ t ∈ p, t.1.getD 4 0 = 0 ∧ t.1.getD 5 0 = 0) : eval w (transKA p) = eval v p := by
  rw [transKA, eval_normalize, eval_eq_sum, eval_eq_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨m, c⟩ := t
  simp only [Function.comp_apply]
  rw [evalMon_transMon hv e0 e1 e3 e9 e10 e11 e12 e13 m (hp _ ht).1 (hp _ ht).2]

/-! ## The truncation `dropL` -/

theorem dropL_mulMon (m m' : Mon) (h : dropL m = true) :
    dropL (mulMon m m') = true ∧ dropL (mulMon m' m) = true := by
  simp only [dropL, edeg, getD_mulMon, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  constructor <;> omega

theorem upClosed_dropL : UpClosed dropL := fun m m' h => dropL_mulMon m m' h

theorem dropL_of_keep (s : Mon × ℚ) (hs : (fun t : Mon × ℚ => !dropL t.1) s = false) :
    dropL s.1 = true := by
  simpa using hs

theorem repF_tmulLF {v : ι → ℕ → R} {x y : ι → R} {A B : QPoly × Bool}
    (hA : RepF dropL v x A) (hB : RepF dropL v y B) :
    RepF dropL v (fun n => x n * y n) (tmulLF A B) := by
  intro hf
  have hf' : A.2 = true ∧ B.2 = true ∧ intOK (tmulL A.1 B.1) = true := by
    simp only [tmulLF, Bool.and_eq_true] at hf
    exact ⟨hf.1.1, hf.1.2, hf.2⟩
  obtain ⟨r1, i1⟩ := hA hf'.1
  obtain ⟨r2, i2⟩ := hB hf'.2.1
  have ht : (tmulLF A B).1 = tmulL A.1 B.1 := rfl
  have e : tmulL A.1 B.1 = tmulK (fun t => !dropL t.1) A.1 B.1 := rfl
  refine ⟨?_, by rw [ht]; exact hf'.2.2⟩
  rw [ht, e]
  exact repI_tmulK upClosed_dropL dropL_of_keep r1 r2 i1 i2

theorem repF_hornL (v : ι → ℕ → R) (s : QPoly) :
    ∀ gs : List QPoly, RepF dropL v
      (fun n => TData.hval (eval (v n) s) (gs.map (eval (v n)))) (hornL s gs)
  | [] => fun _ => ⟨repI_eq (repI_exact _ v []) fun n => by simp [TData.hval], rfl⟩
  | g :: gs => by
    intro hf
    have hr := repF_tmulLF (repF_hornL v s gs) (repF_exact dropL v s)
    have hf' : (tmulLF (hornL s gs) (s, intOK s)).2 = true ∧ intOK g = true ∧
        intOK (add g (tmulLF (hornL s gs) (s, intOK s)).1) = true := by
      simp only [hornL, Bool.and_eq_true] at hf
      exact ⟨hf.1.1, hf.1.2, hf.2⟩
    obtain ⟨r1, -⟩ := hr hf'.1
    have ht : (hornL s (g :: gs)).1 = add g (tmulLF (hornL s gs) (s, intOK s)).1 := rfl
    refine ⟨?_, by rw [ht]; exact hf'.2.2⟩
    rw [ht]
    refine repI_eq (repI_add (repI_exact _ v g) r1) fun n => ?_
    simp only [List.map_cons, TData.hval]
    ring

theorem repF_substL {v : ι → ℕ → R} {x : ι → R} {A : QPoly × Bool}
    (hA : RepF dropL v x A) (i : ℕ) (s : QPoly) (hs : ∀ n, v n i = eval (v n) s) :
    RepF dropL v x (substL i s A) := by
  intro hf
  have hf' : A.2 = true ∧ (hornL s (groupsOf i A.1)).2 = true := by
    simp only [substL, Bool.and_eq_true] at hf
    exact hf
  obtain ⟨⟨R1, h1, e1⟩, -⟩ := hA hf'.1
  obtain ⟨⟨R2, h2, e2⟩, i2⟩ := repF_hornL v s (groupsOf i A.1) hf'.2
  have ht : (substL i s A).1 = (hornL s (groupsOf i A.1)).1 := rfl
  refine ⟨?_, by rw [ht]; exact i2⟩
  rw [ht]
  refine ⟨R2 ++ R1, rawOK_append h2 h1, fun n => ?_⟩
  rw [eval_append]
  have hv := hval_groupsOf (v n) i s (hs n) A.1
  linear_combination e1 n + e2 n - hv

theorem eval_xL (w : ℕ → R) (i : ℕ) : eval w (xL i) = w i := eval_var w nvL i

theorem eval_cL (w : ℕ → R) (c : ℚ) : eval w (cL c) = algebraMap ℚ R c := eval_const w nvL c

/-! ## The first-order part of `KA` -/

/-- **The truncated substitution `A = (ℓ² + εa, ℓ + εb, 1, Q)`, `τB`.** -/
theorem val_linK (z : ℕ) (K : QPoly × Bool) (w : ι → ℕ → R)
    (h9 : ∀ n, w n 9 = eval (w n) (add (mul (ellL z) (ellL z)) (xL 6)))
    (h10 : ∀ n, w n 10 = eval (w n) (add (ellL z) (xL 7)))
    (h11 : ∀ n, w n 11 = eval (w n) (cL 1)) (h12 : ∀ n, w n 12 = eval (w n) (xL 5))
    (h13 : ∀ n, w n 13 = eval (w n) (bpL z)) :
    RepF dropL w (fun n => eval (w n) (transKA K.1)) (linK z K) := by
  have h0 : RepF dropL w (fun n => eval (w n) (transKA K.1))
      (transKA K.1, K.2 && intOK (transKA K.1)) := fun hf =>
    ⟨repI_exact _ w _, by simp only [Bool.and_eq_true] at hf; exact hf.2⟩
  exact repF_substL (repF_substL (repF_substL (repF_substL (repF_substL h0 9 _ h9) 10 _ h10)
    11 _ h11) 12 _ h12) 13 _ h13

/-! ## `R X³ δ³` -/

theorem eval_cancelL (w : ℕ → R) (h : w 0 * w 1 = 1) (p : QPoly) :
    eval w (cancelL p) = eval w p := by
  rw [cancelL, eval_normalize, eval_eq_sum, eval_eq_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨m, c⟩ := t
  simp only [Function.comp_apply]
  have e : cancelMonL m = cancelPair 0 1 m := rfl
  rw [e, Recip.evalMon_cancelPair w 0 1 (by norm_num) h]

/-- The truncated product of `e0x`, with `X · (1/X)` cancelled. -/
def mulCL (p q : QPoly × Bool) : QPoly × Bool :=
  let r := cancelL (tmulL p.1 q.1)
  (r, p.2 && q.2 && intOK r)

theorem repF_mulCL {v : ι → ℕ → R} (hc : ∀ n, v n 0 * v n 1 = 1) {x y : ι → R}
    {A B : QPoly × Bool} (hA : RepF dropL v x A) (hB : RepF dropL v y B) :
    RepF dropL v (fun n => x n * y n) (mulCL A B) := by
  intro hf
  have hf' : A.2 = true ∧ B.2 = true ∧ intOK (cancelL (tmulL A.1 B.1)) = true := by
    simp only [mulCL, Bool.and_eq_true] at hf
    exact ⟨hf.1.1, hf.1.2, hf.2⟩
  obtain ⟨r1, i1⟩ := hA hf'.1
  obtain ⟨r2, i2⟩ := hB hf'.2.1
  have ht : (mulCL A B).1 = cancelL (tmulL A.1 B.1) := rfl
  have e : tmulL A.1 B.1 = tmulK (fun t => !dropL t.1) A.1 B.1 := rfl
  refine ⟨?_, by rw [ht]; exact hf'.2.2⟩
  rw [ht]
  refine repI_congr (repI_tmulK upClosed_dropL dropL_of_keep r1 r2 i1 i2) fun n => ?_
  rw [← e, eval_cancelL (v n) (hc n)]

theorem intOK_x3 : intOK (pow nvL (xL 0) 3) = true := by native_decide

theorem e0x_eq (z : ℕ) : e0x z = mulCL (mulCL (sR, intOK sR) (pow nvL (xL 0) 3, true))
    (mulCL (mulCL (sDel z, intOK (sDel z)) (sDel z, intOK (sDel z))) (sDel z, intOK (sDel z))) :=
  rfl

/-- **`e0x` is `R X³ δ³` up to a remainder in `dropL`.** -/
theorem val_e0x (z : ℕ) (w : ι → ℕ → R) (hc : ∀ n, w n 0 * w n 1 = 1) :
    RepF dropL w (fun n => eval (w n) sR * w n 0 ^ 3 *
      (eval (w n) (sDel z) * eval (w n) (sDel z) * eval (w n) (sDel z))) (e0x z) := by
  rw [e0x_eq]
  have hx : RepF dropL w (fun n => w n 0 ^ 3) (pow nvL (xL 0) 3, true) := fun _ =>
    ⟨repI_eq (repI_exact _ w _) fun n => by
      show eval (w n) (pow nvL (xL 0) 3) = w n 0 ^ 3
      rw [eval_pow, eval_xL], intOK_x3⟩
  have hd := repF_exact dropL w (sDel z)
  exact repF_mulCL hc (repF_mulCL hc (repF_exact dropL w sR) hx)
    (repF_mulCL hc (repF_mulCL hc hd hd) hd)

end Alg

end NahmDR.BP
