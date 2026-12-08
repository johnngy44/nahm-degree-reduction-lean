import NahmDR.BP24Rem
import NahmDR.BPPsiData
import NahmDR.Recip

/-!
# The boundary pairs: the value of the computation in the four small variables

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections
24.17–24.18. The computation `KA j` of `BP24Defs.lean` keeps, in every product, the terms of
weight at most `2j` in `A₁ = a`, `A₂ = b − 1`, `A₃ = d`, `A₄ = XY − 1` and `D = 𝔇`. This file shows
that it is exact up to a remainder of weight at least `2j + 1`:

  `τ^{j+1} X^{3j} Ψⱼ = KAⱼ(v) + Rm(v)`,

at every point `v` of the chart (`ChartA`: `v₀ = a`, …, `v₄ = 𝔇`, `v₅ = Y`, `v₆ = X`, `v₇ = τB`,
`v₈ = τ`, `X v₉ = 1`, `τC = 1`), **with the same remainder `Rm` at all points of a family**
(`RepI`, indexed by any type `ι`): the dropped terms are syntactic, so two points (the place and
its base point) share them, and `BP24Rem.norm_eval_sub_raw` bounds the difference.

* `RepI D v x A`: `x n = A(v n) + Rm(v n)` for all `n`, one remainder `Rm` in `D`.
* `RepF`: the flagged version (a computation whose flag is `true`).
* `val_KA`: the value of `KA j`.
-/

namespace NahmDR

namespace BP

open Calc QPoly Univ Univ5 Deriv7 Soft24

/-- The literal `Ψⱼ` has the shape that `termA` needs: no `𝔇`-free leftovers, at most `30`
variables, no `u, v`, and `deg_B + deg_C ≤ j + 1`. -/
def psiLitChk : Bool := [1, 2, 3, 4].all fun j => psiChk j (psiLit j)

theorem psiLitChk_ok : psiLitChk = true := by native_decide

end BP

end NahmDR

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24

namespace NahmDR.BP

/-! ## Weights -/

theorem getD_mulMon : ∀ (m m' : Mon) (i : ℕ), (mulMon m m').getD i 0 = m.getD i 0 + m'.getD i 0
  | [], m', i => by
    cases m' <;> simp [mulMon]
  | a :: as, [], i => by
    show (a :: as).getD i 0 = (a :: as).getD i 0 + ([] : Mon).getD i 0
    simp
  | a :: as, b :: bs, 0 => by
    show a + b = a + b
    rfl
  | a :: as, b :: bs, i + 1 => by
    show (mulMon as bs).getD i 0 = as.getD i 0 + bs.getD i 0
    exact getD_mulMon as bs i

theorem wdegA_mulMon (m m' : Mon) : wdegA (mulMon m m') = wdegA m + wdegA m' := by
  simp only [wdegA, getD_mulMon]
  omega

/-- The terms of weight above `M`. -/
def dropA (M : ℕ) (m : Mon) : Bool := decide (M + 1 ≤ wdegA m)

theorem upClosed_dropA (M : ℕ) : UpClosed (dropA M) := by
  intro m m' h
  simp only [dropA, decide_eq_true_eq, wdegA_mulMon] at h ⊢
  constructor <;> omega

theorem dropA_of_keep (M : ℕ) (s : Mon × ℚ)
    (hs : (fun t : Mon × ℚ => decide (wdegA t.1 ≤ M)) s = false) : dropA M s.1 = true := by
  simp only [decide_eq_false_iff_not, not_le] at hs
  simp only [dropA, decide_eq_true_eq]
  omega

/-! ## One remainder for a family of points -/

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*}

/-- **`x n` is the value of `A` at `v n` plus one remainder in `D`, for every `n`.** -/
def RepI (D : Mon → Bool) (v : ι → ℕ → R) (x : ι → R) (A : QPoly) : Prop :=
  ∃ Rm : QPoly, RawOK D Rm ∧ ∀ n, x n = eval (v n) A + eval (v n) Rm

theorem repI_exact (D : Mon → Bool) (v : ι → ℕ → R) (A : QPoly) :
    RepI D v (fun n => eval (v n) A) A :=
  ⟨[], rawOK_nil D, fun n => by simp⟩

theorem repI_eq {D : Mon → Bool} {v : ι → ℕ → R} {x x' : ι → R} {A : QPoly}
    (h : RepI D v x A) (e : ∀ n, x n = x' n) : RepI D v x' A := by
  obtain ⟨Rm, hR, hx⟩ := h
  exact ⟨Rm, hR, fun n => by rw [← e n, hx n]⟩

theorem repI_congr {D : Mon → Bool} {v : ι → ℕ → R} {x : ι → R} {A A' : QPoly}
    (h : RepI D v x A) (e : ∀ n, eval (v n) A = eval (v n) A') : RepI D v x A' := by
  obtain ⟨Rm, hR, hx⟩ := h
  exact ⟨Rm, hR, fun n => by rw [hx n, e n]⟩

theorem repI_add {D : Mon → Bool} {v : ι → ℕ → R} {x y : ι → R} {A B : QPoly}
    (hA : RepI D v x A) (hB : RepI D v y B) : RepI D v (fun n => x n + y n) (add A B) := by
  obtain ⟨R1, h1, e1⟩ := hA
  obtain ⟨R2, h2, e2⟩ := hB
  refine ⟨R1 ++ R2, rawOK_append h1 h2, fun n => ?_⟩
  rw [eval_add, eval_append]
  linear_combination e1 n + e2 n

/-- **The truncated product.** -/
theorem repI_tmulK {D : Mon → Bool} (hD : UpClosed D) {k : Mon × ℚ → Bool}
    (hk : ∀ s, k s = false → D s.1 = true) {v : ι → ℕ → R} {x y : ι → R} {A B : QPoly}
    (hA : RepI D v x A) (hB : RepI D v y B) (iA : intOK A = true) (iB : intOK B = true) :
    RepI D v (fun n => x n * y n) (tmulK k A B) := by
  obtain ⟨R1, h1, e1⟩ := hA
  obtain ⟨R2, h2, e2⟩ := hB
  have iA' := intQ_of_intOK iA
  have iB' := intQ_of_intOK iB
  refine ⟨dropK k A B ++ (rawMul R1 B ++ (rawMul A R2 ++ rawMul R1 R2)),
    rawOK_append (rawOK_dropK hk iA' iB') (rawOK_append (rawOK_rawMul_left hD h1 iB')
      (rawOK_append (rawOK_rawMul_right hD iA' h2) (rawOK_rawMul_left hD h1
        fun t ht => (h2 t ht).2))), fun n => ?_⟩
  have hs := eval_tmulK_add_dropK (v n) k B A
  rw [eval_append, eval_append, eval_append, eval_rawMul, eval_rawMul, eval_rawMul]
  have ex := e1 n
  have ey := e2 n
  show x n * y n = _
  rw [ex, ey]
  linear_combination (-1 : R) * hs

/-- A flagged computation: if the flag is `true`, a representation with a `7`-integral
polynomial. -/
def RepF (D : Mon → Bool) (v : ι → ℕ → R) (x : ι → R) (A : QPoly × Bool) : Prop :=
  A.2 = true → RepI D v x A.1 ∧ intOK A.1 = true

theorem repF_false (D : Mon → Bool) (v : ι → ℕ → R) (x : ι → R) (q : QPoly) :
    RepF D v x (q, false) := fun h => absurd h (by simp)

theorem repF_exact (D : Mon → Bool) (v : ι → ℕ → R) (q : QPoly) :
    RepF D v (fun n => eval (v n) q) (q, intOK q) := fun h => ⟨repI_exact D v q, h⟩

theorem repF_eq {D : Mon → Bool} {v : ι → ℕ → R} {x x' : ι → R} {A : QPoly × Bool}
    (h : RepF D v x A) (e : ∀ n, x n = x' n) : RepF D v x' A :=
  fun hf => ⟨repI_eq (h hf).1 e, (h hf).2⟩

/-! ## The truncated products of `KA` -/

theorem repF_tmulAF {M : ℕ} {v : ι → ℕ → R} {x y : ι → R} {A B : QPoly × Bool}
    (hA : RepF (dropA M) v x A) (hB : RepF (dropA M) v y B) :
    RepF (dropA M) v (fun n => x n * y n) (tmulAF M A B) := by
  intro hf
  have hf' : A.2 = true ∧ B.2 = true ∧ intOK (tmulA M A.1 B.1) = true := by
    simp only [tmulAF, Bool.and_eq_true] at hf
    exact ⟨hf.1.1, hf.1.2, hf.2⟩
  obtain ⟨r1, i1⟩ := hA hf'.1
  obtain ⟨r2, i2⟩ := hB hf'.2.1
  have ht : (tmulAF M A B).1 = tmulA M A.1 B.1 := rfl
  have e : tmulA M A.1 B.1 = tmulK (fun t => decide (wdegA t.1 ≤ M)) A.1 B.1 := rfl
  refine ⟨?_, by rw [ht]; exact hf'.2.2⟩
  rw [ht, e]
  exact repI_tmulK (upClosed_dropA M) (dropA_of_keep M) r1 r2 i1 i2

theorem eval_cA (w : ℕ → R) (c : ℚ) : eval w (cA c) = algebraMap ℚ R c := eval_const w nvA c

theorem eval_xA (w : ℕ → R) (i : ℕ) : eval w (xA i) = w i := eval_var w nvA i

theorem intOK_cA_one : intOK (cA 1) = true := by
  decide

theorem repF_tpowA (M : ℕ) (v : ι → ℕ → R) (b : QPoly) :
    ∀ k, RepF (dropA M) v (fun n => eval (v n) b ^ k) (tpowA M b k)
  | 0 => by
    intro _
    refine ⟨repI_eq (repI_exact _ v (cA 1)) fun n => ?_, intOK_cA_one⟩
    show eval (v n) (cA 1) = eval (v n) b ^ 0
    rw [eval_cA, map_one, pow_zero]
  | k + 1 => repF_eq (repF_tmulAF (repF_tpowA M v b k) (repF_exact _ v b))
      fun n => (pow_succ _ _).symm

theorem look_tabA (M : ℕ) (b : QPoly) (N k : ℕ) (hk : k ≤ N) :
    look (tabA M b N) k = tpowA M b k := by
  have h : k < N + 1 := by omega
  unfold look tabA
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem look_tabA_out (M : ℕ) (b : QPoly) (N k : ℕ) (hk : N < k) :
    look (tabA M b N) k = ([], false) := by
  unfold look tabA
  apply List.getD_eq_default
  simp only [List.length_map, List.length_range]
  omega

theorem repF_look (M : ℕ) (v : ι → ℕ → R) (b : QPoly) (N k : ℕ) :
    RepF (dropA M) v (fun n => eval (v n) b ^ k) (look (tabA M b N) k) := by
  by_cases hk : k ≤ N
  · rw [look_tabA M b N k hk]
    exact repF_tpowA M v b k
  · rw [look_tabA_out M b N k (by omega)]
    exact repF_false _ _ _ _

theorem tablesA_get (j : ℕ) (q : QPoly) {i : ℕ} (hi : i < 30) :
    (tablesA j q).getD i [] = tabA (2 * j) (baseA i) (maxExp i q) := by
  unfold tablesA
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem varsB_lt : ∀ i ∈ varsB, i < 30 := by decide

/-- One step of the fold of `termA`. -/
abbrev stepA (j : ℕ) (T : List (List (QPoly × Bool))) (m : Mon) (acc : QPoly × Bool) (i : ℕ) :
    QPoly × Bool :=
  if m.getD i 0 = 0 then acc else tmulAF (2 * j) acc (look (T.getD i []) (m.getD i 0))

theorem repF_fold (j : ℕ) (v : ι → ℕ → R) (q : QPoly) (m : Mon) :
    ∀ (L : List ℕ), (∀ i ∈ L, i < 30) → ∀ (x : ι → R) (A : QPoly × Bool),
      RepF (dropA (2 * j)) v x A →
      RepF (dropA (2 * j)) v
        (fun n => x n * (L.map fun i => eval (v n) (baseA i) ^ m.getD i 0).prod)
        (L.foldl (stepA j (tablesA j q) m) A)
  | [], _, x, A, hA => repF_eq hA fun n => by simp
  | i :: L, hL, x, A, hA => by
    have hi : i < 30 := hL i (List.mem_cons.mpr (Or.inl rfl))
    have hL' : ∀ k ∈ L, k < 30 := fun k hk => hL k (List.mem_cons_of_mem _ hk)
    rw [List.foldl_cons]
    by_cases h0 : m.getD i 0 = 0
    · have es : stepA j (tablesA j q) m A i = A := by rw [stepA, if_pos h0]
      rw [es]
      refine repF_eq (repF_fold j v q m L hL' x A hA) fun n => ?_
      simp only [List.map_cons, List.prod_cons, h0, pow_zero, one_mul]
    · have es : stepA j (tablesA j q) m A i =
          tmulAF (2 * j) A (look ((tablesA j q).getD i []) (m.getD i 0)) := by
        rw [stepA, if_neg h0]
      rw [es]
      have hB : RepF (dropA (2 * j)) v (fun n => eval (v n) (baseA i) ^ m.getD i 0)
          (look ((tablesA j q).getD i []) (m.getD i 0)) := by
        rw [tablesA_get j q hi]
        exact repF_look _ v _ _ _
      refine repF_eq (repF_fold j v q m L hL' _ _ (repF_tmulAF hA hB)) fun n => ?_
      simp only [List.map_cons, List.prod_cons]
      ring

theorem eval_startA (w : ℕ → R) (j : ℕ) (t : Mon × ℚ) :
    eval w (smul t.2 (mul (pow nvA (xA 6) (3 * j))
      (pow nvA (xA 8) (j + 1 - t.1.getD 6 0 - t.1.getD 7 0)))) =
      algebraMap ℚ R t.2 * (w 6 ^ (3 * j) * w 8 ^ (j + 1 - t.1.getD 6 0 - t.1.getD 7 0)) := by
  rw [eval_smul, eval_mul, eval_pow, eval_pow, eval_xA, eval_xA]

set_option maxHeartbeats 1000000 in
/-- **One term of the universal `Ψⱼ`.** -/
theorem repF_termA (j : ℕ) (v : ι → ℕ → R) (q : QPoly) (t : Mon × ℚ) :
    RepF (dropA (2 * j)) v (fun n => algebraMap ℚ R t.2 * (v n 6 ^ (3 * j) *
        v n 8 ^ (j + 1 - t.1.getD 6 0 - t.1.getD 7 0)) * v n 7 ^ t.1.getD 6 0 *
        (varsB.map fun i => eval (v n) (baseA i) ^ t.1.getD i 0).prod)
      (termA j (tablesA j q) (tabA (2 * j) (xA 7) (j + 1)) t) := by
  have h0 := repF_exact (dropA (2 * j)) v (smul t.2 (mul (pow nvA (xA 6) (3 * j))
    (pow nvA (xA 8) (j + 1 - t.1.getD 6 0 - t.1.getD 7 0))))
  have h1 := repF_tmulAF h0 (repF_look (2 * j) v (xA 7) (j + 1) (t.1.getD 6 0))
  have e : termA j (tablesA j q) (tabA (2 * j) (xA 7) (j + 1)) t =
      List.foldl (stepA j (tablesA j q) t.1)
        (tmulAF (2 * j) (smul t.2 (mul (pow nvA (xA 6) (3 * j))
          (pow nvA (xA 8) (j + 1 - t.1.getD 6 0 - t.1.getD 7 0))), intOK (smul t.2 (mul
            (pow nvA (xA 6) (3 * j)) (pow nvA (xA 8) (j + 1 - t.1.getD 6 0 - t.1.getD 7 0)))))
          (look (tabA (2 * j) (xA 7) (j + 1)) (t.1.getD 6 0))) varsB := by
    unfold termA
    rfl
  rw [e]
  refine repF_eq (repF_fold j v q t.1 varsB varsB_lt _ _ h1) fun n => ?_
  simp only [eval_startA, eval_xA]

/-- **A sum of terms.** -/
theorem repI_sum {D : Mon → Bool} (v : ι → ℕ → R) (f : Mon × ℚ → ι → R)
    (g : Mon × ℚ → QPoly × Bool) :
    ∀ L : List (Mon × ℚ), (∀ t ∈ L, RepF D v (f t) (g t)) → (L.map g).all Prod.snd = true →
      ∃ Rm : QPoly, RawOK D Rm ∧ ∀ n,
        (L.map fun t => f t n).sum = (L.map fun t => eval (v n) (g t).1).sum + eval (v n) Rm
  | [], _, _ => ⟨[], rawOK_nil D, fun n => by simp⟩
  | t :: L, hap, hall => by
    have hall' : (g t).2 = true ∧ (L.map g).all Prod.snd = true := by
      simpa [List.map_cons, List.all_cons] using hall
    obtain ⟨⟨R1, h1, e1⟩, -⟩ := (hap t (List.mem_cons.mpr (Or.inl rfl))) hall'.1
    obtain ⟨R2, h2, e2⟩ := repI_sum v f g L (fun s hs => hap s (List.mem_cons_of_mem _ hs))
      hall'.2
    refine ⟨R1 ++ R2, rawOK_append h1 h2, fun n => ?_⟩
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, eval_append]
    linear_combination e1 n + e2 n

/-- **Stage one.** -/
theorem repF_KA1 (j : ℕ) (v : ι → ℕ → R) :
    RepF (dropA (2 * j)) v (fun n => ((psiLit j).map fun t => algebraMap ℚ R t.2 *
        (v n 6 ^ (3 * j) * v n 8 ^ (j + 1 - t.1.getD 6 0 - t.1.getD 7 0)) *
        v n 7 ^ t.1.getD 6 0 * (varsB.map fun i => eval (v n) (baseA i) ^ t.1.getD i 0).prod).sum)
      (KA1 j) := by
  intro hflag
  have hf : (((psiLit j).map (termA j (tablesA j (psiLit j)) (tabA (2 * j) (xA 7) (j + 1)))).all
      Prod.snd && intOK (TData.bsum 30 (((psiLit j).map (termA j (tablesA j (psiLit j))
        (tabA (2 * j) (xA 7) (j + 1)))).map Prod.fst))) = true := hflag
  rw [Bool.and_eq_true] at hf
  have ht : (KA1 j).1 = TData.bsum 30 (((psiLit j).map (termA j (tablesA j (psiLit j))
      (tabA (2 * j) (xA 7) (j + 1)))).map Prod.fst) := rfl
  refine ⟨?_, by rw [ht]; exact hf.2⟩
  rw [ht]
  obtain ⟨Rm, hR, e⟩ := repI_sum v (fun t n => algebraMap ℚ R t.2 *
      (v n 6 ^ (3 * j) * v n 8 ^ (j + 1 - t.1.getD 6 0 - t.1.getD 7 0)) *
      v n 7 ^ t.1.getD 6 0 * (varsB.map fun i => eval (v n) (baseA i) ^ t.1.getD i 0).prod)
    (termA j (tablesA j (psiLit j)) (tabA (2 * j) (xA 7) (j + 1))) (psiLit j)
    (fun t _ => repF_termA j v (psiLit j) t) hf.1
  refine ⟨Rm, hR, fun n => ?_⟩
  have hb : eval (v n) (TData.bsum 30 (((psiLit j).map (termA j (tablesA j (psiLit j))
      (tabA (2 * j) (xA 7) (j + 1)))).map Prod.fst)) =
      ((psiLit j).map fun t => eval (v n) (termA j (tablesA j (psiLit j))
        (tabA (2 * j) (xA 7) (j + 1)) t).1).sum := by
    rw [TData.eval_bsum, List.map_map, List.map_map]
    rfl
  rw [hb]
  exact e n

/-! ## Horner's rule and the substitutions -/

theorem repF_hornA (M : ℕ) (v : ι → ℕ → R) (s : QPoly) :
    ∀ gs : List QPoly, RepF (dropA M) v
      (fun n => TData.hval (eval (v n) s) (gs.map (eval (v n)))) (hornA M s gs)
  | [] => fun _ => ⟨repI_eq (repI_exact _ v []) fun n => by simp [TData.hval], rfl⟩
  | g :: gs => by
    intro hf
    have hr := repF_tmulAF (repF_hornA M v s gs) (repF_exact (dropA M) v s)
    have hf' : (tmulAF M (hornA M s gs) (s, intOK s)).2 = true ∧ intOK g = true ∧
        intOK (add g (tmulAF M (hornA M s gs) (s, intOK s)).1) = true := by
      simp only [hornA, Bool.and_eq_true] at hf
      exact ⟨hf.1.1, hf.1.2, hf.2⟩
    obtain ⟨r1, -⟩ := hr hf'.1
    have ht : (hornA M s (g :: gs)).1 = add g (tmulAF M (hornA M s gs) (s, intOK s)).1 := rfl
    refine ⟨?_, by rw [ht]; exact hf'.2.2⟩
    rw [ht]
    refine repI_eq (repI_add (repI_exact _ v g) r1) fun n => ?_
    simp only [List.map_cons, TData.hval]
    ring

/-- Cancelling `X · (1/X)`. -/
theorem eval_cancelA (w : ℕ → R) (h : w 6 * w 9 = 1) (p : QPoly) :
    eval w (cancelA p) = eval w p := by
  rw [cancelA, eval_normalize, eval_eq_sum, eval_eq_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨m, c⟩ := t
  simp only [Function.comp_apply]
  have e : cancelMonA m = cancelPair 6 9 m := rfl
  rw [e, Recip.evalMon_cancelPair w 6 9 (by norm_num) h]

theorem repF_tmulACF {M : ℕ} {v : ι → ℕ → R} (hc : ∀ n, v n 6 * v n 9 = 1) {x y : ι → R}
    {A B : QPoly × Bool} (hA : RepF (dropA M) v x A) (hB : RepF (dropA M) v y B) :
    RepF (dropA M) v (fun n => x n * y n) (tmulACF M A B) := by
  intro hf
  have hf' : A.2 = true ∧ B.2 = true ∧ intOK (cancelA (tmulA M A.1 B.1)) = true := by
    simp only [tmulACF, Bool.and_eq_true] at hf
    exact ⟨hf.1.1, hf.1.2, hf.2⟩
  obtain ⟨r1, i1⟩ := hA hf'.1
  obtain ⟨r2, i2⟩ := hB hf'.2.1
  have ht : (tmulACF M A B).1 = cancelA (tmulA M A.1 B.1) := rfl
  have e : tmulA M A.1 B.1 = tmulK (fun t => decide (wdegA t.1 ≤ M)) A.1 B.1 := rfl
  refine ⟨?_, by rw [ht]; exact hf'.2.2⟩
  rw [ht]
  refine repI_congr (repI_tmulK (upClosed_dropA M) (dropA_of_keep M) r1 r2 i1 i2) fun n => ?_
  rw [← e, eval_cancelA (v n) (hc n)]

theorem repF_hornAC (M : ℕ) (v : ι → ℕ → R) (hc : ∀ n, v n 6 * v n 9 = 1) (s : QPoly) :
    ∀ gs : List QPoly, RepF (dropA M) v
      (fun n => TData.hval (eval (v n) s) (gs.map (eval (v n)))) (hornAC M s gs)
  | [] => fun _ => ⟨repI_eq (repI_exact _ v []) fun n => by simp [TData.hval], rfl⟩
  | g :: gs => by
    intro hf
    have hr := repF_tmulACF hc (repF_hornAC M v hc s gs) (repF_exact (dropA M) v s)
    have hf' : (tmulACF M (hornAC M s gs) (s, intOK s)).2 = true ∧ intOK g = true ∧
        intOK (add g (tmulACF M (hornAC M s gs) (s, intOK s)).1) = true := by
      simp only [hornAC, Bool.and_eq_true] at hf
      exact ⟨hf.1.1, hf.1.2, hf.2⟩
    obtain ⟨r1, -⟩ := hr hf'.1
    have ht : (hornAC M s (g :: gs)).1 =
        add g (tmulACF M (hornAC M s gs) (s, intOK s)).1 := rfl
    refine ⟨?_, by rw [ht]; exact hf'.2.2⟩
    rw [ht]
    refine repI_eq (repI_add (repI_exact _ v g) r1) fun n => ?_
    simp only [List.map_cons, TData.hval]
    ring

theorem hval_groupsOf (w : ℕ → R) (i : ℕ) (s : QPoly) (hs : w i = eval w s) (p : QPoly) :
    TData.hval (eval w s) ((groupsOf i p).map (eval w)) = eval w p := by
  unfold groupsOf
  rw [List.map_map]
  have h := Trunc22.hval_groups w i (eval w s) p (maxExp i p + 1) (Nat.lt_succ_self _)
  have hu : Function.update w i (eval w s) = w := by
    rw [← hs]
    exact Function.update_eq_self i w
  rw [hu] at h
  exact h

/-- **Substituting the value of a variable.** -/
theorem repF_substA {M : ℕ} {v : ι → ℕ → R} {x : ι → R} {A : QPoly × Bool}
    (hA : RepF (dropA M) v x A) (i : ℕ) (s : QPoly) (hs : ∀ n, v n i = eval (v n) s) :
    RepF (dropA M) v x (substA M i s A) := by
  intro hf
  have hf' : A.2 = true ∧ (hornA M s (groupsOf i A.1)).2 = true := by
    simp only [substA, Bool.and_eq_true] at hf
    exact hf
  obtain ⟨⟨R1, h1, e1⟩, -⟩ := hA hf'.1
  obtain ⟨⟨R2, h2, e2⟩, i2⟩ := repF_hornA M v s (groupsOf i A.1) hf'.2
  have ht : (substA M i s A).1 = (hornA M s (groupsOf i A.1)).1 := rfl
  refine ⟨?_, by rw [ht]; exact i2⟩
  rw [ht]
  refine ⟨R2 ++ R1, rawOK_append h2 h1, fun n => ?_⟩
  rw [eval_append]
  have hv := hval_groupsOf (v n) i s (hs n) A.1
  linear_combination e1 n + e2 n - hv

theorem repF_substAC {M : ℕ} {v : ι → ℕ → R} (hc : ∀ n, v n 6 * v n 9 = 1) {x : ι → R}
    {A : QPoly × Bool} (hA : RepF (dropA M) v x A) (i : ℕ) (s : QPoly)
    (hs : ∀ n, v n i = eval (v n) s) : RepF (dropA M) v x (substAC M i s A) := by
  intro hf
  have hf' : A.2 = true ∧ (hornAC M s (groupsOf i A.1)).2 = true := by
    simp only [substAC, Bool.and_eq_true] at hf
    exact hf
  obtain ⟨⟨R1, h1, e1⟩, -⟩ := hA hf'.1
  obtain ⟨⟨R2, h2, e2⟩, i2⟩ := repF_hornAC M v hc s (groupsOf i A.1) hf'.2
  have ht : (substAC M i s A).1 = (hornAC M s (groupsOf i A.1)).1 := rfl
  refine ⟨?_, by rw [ht]; exact i2⟩
  rw [ht]
  refine ⟨R2 ++ R1, rawOK_append h2 h1, fun n => ?_⟩
  rw [eval_append]
  have hv := hval_groupsOf (v n) i s (hs n) A.1
  linear_combination e1 n + e2 n - hv

end Alg

/-! ## The chart -/

section Chart

variable {ι : Type*} {a b d B C X Y τ : C7}

/-- The point of the computation in the four small variables. -/
structure ChartA (v : ℕ → C7) (a b d B C X Y τ : C7) : Prop where
  h0 : v 0 = a
  h1 : v 1 = b - 1
  h2 : v 2 = d
  h3 : v 3 = X * Y - 1
  h4 : v 4 = hessDet a b d X Y
  h5 : v 5 = Y
  h6 : v 6 = X
  h7 : v 7 = τ * B
  h8 : v 8 = τ
  h9 : X * v 9 = 1
  hC : τ * C = 1

theorem eval_evalPQA (w : ℕ → C7) (k : ℕ) (q : QPoly) :
    eval w (evalPQ nvA k q) = evalP k (eval w q) := by
  rw [evalPQ, eval_hornerQ, evalP_eq_hornerVal]

theorem chart_baseA {v : ℕ → C7} (H : ChartA v a b d B C X Y τ) {i : ℕ} (hi : i ∈ varsB) :
    eval v (baseA i) = Top5.uval5 a b d B C X Y i := by
  have hi' : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ (8 ≤ i ∧ i ≤ 18) ∨ (19 ≤ i ∧ i ≤ 29) := by
    simp only [varsB, List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil,
      or_false] at hi
    omega
  rcases hi' with rfl | rfl | rfl | rfl | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have e : baseA 2 = xA 4 := rfl
    rw [e, eval_xA, H.h4, Top5.uv2]
  · have e : baseA 3 = add (xA 2) (xA 5) := rfl
    rw [e, eval_add, eval_xA, eval_xA, H.h2, H.h5, Top5.uv3]
  · have e : baseA 4 = neg (add (cA 1) (xA 1)) := rfl
    rw [e, eval_neg, eval_add, eval_cA, eval_xA, H.h1, map_one, Top5.uv4]
    ring
  · have e : baseA 5 = add (xA 0) (xA 6) := rfl
    rw [e, eval_add, eval_xA, eval_xA, H.h0, H.h6, Top5.uv5]
  · have e : baseA i = evalPQ nvA (i - 8) (xA 6) := by
      simp only [baseA, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
        if_neg (show i ≠ 4 by omega), if_neg (show i ≠ 5 by omega), if_pos (And.intro k1 k2)]
    rw [e, eval_evalPQA, eval_xA, H.h6, Top5.uv_P a b d B C X Y k1 k2]
  · have e : baseA i = evalPQ nvA (i - 19) (xA 5) := by
      simp only [baseA, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
        if_neg (show i ≠ 4 by omega), if_neg (show i ≠ 5 by omega),
        if_neg (show ¬ (8 ≤ i ∧ i ≤ 18) by omega), if_pos (And.intro k1 k2)]
    rw [e, eval_evalPQA, eval_xA, H.h5, Top5.uv_Q a b d B C X Y k1 k2]

/-- **The value of one term.** -/
theorem term_valueA {v : ℕ → C7} (H : ChartA v a b d B C X Y τ) {j : ℕ} (t : Mon × ℚ)
    (hlen : t.1.length ≤ 30) (h0 : t.1.getD 0 0 = 0) (h1 : t.1.getD 1 0 = 0)
    (hsd : t.1.getD 6 0 + t.1.getD 7 0 ≤ j + 1) :
    τ ^ (j + 1) * X ^ (3 * j) * (algebraMap ℚ C7 t.2 * evalMon (Top5.uval5 a b d B C X Y) t.1) =
      algebraMap ℚ C7 t.2 * (v 6 ^ (3 * j) * v 8 ^ (j + 1 - t.1.getD 6 0 - t.1.getD 7 0)) *
        v 7 ^ t.1.getD 6 0 * (varsB.map fun i => eval v (baseA i) ^ t.1.getD i 0).prod := by
  obtain ⟨m, c⟩ := t
  simp only at hlen h0 h1 hsd ⊢
  have hm := evalMon_prodL (Top5.uval5 a b d B C X Y) allL m allL_nodup
  have hz : evalMon (Top5.uval5 a b d B C X Y) (clearL allL m) = 1 := by
    refine evalMonAux_zero _ _ 0 fun k => ?_
    by_cases hk : k < 30
    · exact getD_clearL allL m k (allL_cover k hk)
    · have hk' : k ∉ allL := fun hmem => by
        have := List.mem_append.mp hmem
        simp only [varsS, List.mem_cons, List.mem_append, List.mem_range'_1,
          List.not_mem_nil, or_false] at this
        omega
      rw [getD_clearL_out allL m k hk']
      apply List.getD_eq_default
      omega
  have hvars : (varsB.map fun i => eval v (baseA i) ^ m.getD i 0) =
      varsS.map fun i => Top5.uval5 a b d B C X Y i ^ m.getD i 0 :=
    List.map_congr_left fun i hi => by rw [chart_baseA H hi]
  have hp : (allL.map fun i => Top5.uval5 a b d B C X Y i ^ m.getD i 0).prod =
      B ^ m.getD 6 0 * C ^ m.getD 7 0 *
        (varsS.map fun i => Top5.uval5 a b d B C X Y i ^ m.getD i 0).prod := by
    rw [allL, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h0, h1, pow_zero]
    rw [Top5.uv6, Top5.uv7]
    ring
  rw [hm, hz, mul_one, hp, hvars, H.h6, H.h7, H.h8]
  generalize (varsS.map fun i => Top5.uval5 a b d B C X Y i ^ m.getD i 0).prod = P
  obtain ⟨r, hr⟩ : ∃ r, r = j + 1 - m.getD 6 0 - m.getD 7 0 := ⟨_, rfl⟩
  have er2 : j + 1 = r + m.getD 6 0 + m.getD 7 0 := by omega
  rw [← hr, er2]
  have hC' : τ ^ m.getD 7 0 * C ^ m.getD 7 0 = 1 := by rw [← mul_pow, H.hC, one_pow]
  linear_combination (algebraMap ℚ C7 c * X ^ (3 * j) * τ ^ r * τ ^ m.getD 6 0 *
    B ^ m.getD 6 0 * P) * hC'

theorem eval_psiLit {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) (w : ℕ → C7) :
    eval w (psiLit j) = eval w (get Wt22.psi4s j) := by
  have h := List.all_eq_true.mp psiLit_ok j hj
  have h0 : normalize (sub (psiLit j) (get Wt22.psi4s j)) = [] := List.isEmpty_iff.mp h
  have e := eval_normalize w (sub (psiLit j) (get Wt22.psi4s j))
  rw [h0, eval_nil, eval_sub] at e
  exact sub_eq_zero.mp e.symm

theorem psiChk_lit {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) : psiChk j (psiLit j) = true :=
  List.all_eq_true.mp psiLitChk_ok j hj

/-- **Stage one has the value `τ^{j+1} X^{3j} Ψⱼ`.** -/
theorem val_KA1 {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) (v : ι → ℕ → C7) (a b d B C X Y τ : ι → C7)
    (H : ∀ n, ChartA (v n) (a n) (b n) (d n) (B n) (C n) (X n) (Y n) (τ n))
    (hD : ∀ n, hessDet (a n) (b n) (d n) (X n) (Y n) ≠ 0) :
    RepF (dropA (2 * j)) v (fun n => τ n ^ (j + 1) * X n ^ (3 * j) *
      Psi (a n) (b n) (d n) (B n) (C n) (X n) (Y n) j) (KA1 j) := by
  refine repF_eq (repF_KA1 j v) fun n => ?_
  try dsimp only
  have hpsi := Wt22.eval_psi4 (B := B n) (C := C n) (hD n) hj
  have hchk := psiChk_lit hj
  simp only [psiChk, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨_, hterms⟩ := hchk
  rw [← hpsi, ← eval_psiLit hj,
    eval_eq_sum (Top5.uval5 (a n) (b n) (d n) (B n) (C n) (X n) (Y n)) (psiLit j),
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have h := hterms t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (term_valueA (H n) t h.1.1.1 h.1.1.2 h.1.2 h.2).symm

/-- **The value of the computation in the four small variables.** At every point of the chart,
`τ^{j+1} X^{3j} Ψⱼ` is `KAⱼ` plus one remainder of weight at least `2j + 1`. -/
theorem val_KA {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) (v : ι → ℕ → C7) (a b d B C X Y τ : ι → C7)
    (H : ∀ n, ChartA (v n) (a n) (b n) (d n) (B n) (C n) (X n) (Y n) (τ n))
    (hD : ∀ n, hessDet (a n) (b n) (d n) (X n) (Y n) ≠ 0) (hflag : (KA j).2 = true) :
    RepI (dropA (2 * j)) v (fun n => τ n ^ (j + 1) * X n ^ (3 * j) *
      Psi (a n) (b n) (d n) (B n) (C n) (X n) (Y n) j) (KA j).1 := by
  have h1 := val_KA1 hj v a b d B C X Y τ H hD
  have hsD : ∀ n, v n 4 = eval (v n) sDA := by
    intro n
    simp only [sDA, eval_sub, eval_mul, eval_add, eval_xA, eval_cA, map_one]
    rw [(H n).h4, (H n).h0, (H n).h1, (H n).h2, (H n).h5, (H n).h6, hessDet]
    ring
  have hsY : ∀ n, v n 5 = eval (v n) sYA := by
    intro n
    simp only [sYA, eval_mul, eval_add, eval_xA, eval_cA, map_one]
    rw [(H n).h5, (H n).h3]
    linear_combination (-(Y n)) * (H n).h9
  have hc : ∀ n, v n 6 * v n 9 = 1 := fun n => by rw [(H n).h6]; exact (H n).h9
  have h2 := repF_substA h1 4 sDA hsD
  have h3 := repF_substAC hc h2 5 sYA hsY
  exact (h3 hflag).1

end Chart

end NahmDR.BP
