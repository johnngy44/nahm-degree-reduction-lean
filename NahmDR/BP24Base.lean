import NahmDR.BP24Val

/-!
# The boundary pairs: the value of the exact base computation

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.17. On
the base family `a = tℓ²`, `b = 1 + tℓ`, `d = t`, `Y = 1/X` (`τB = τ + u` or `u − 1`, `τC = 1`)
the computation `baseP z j` of `BP24Defs.lean` is exact: every factor is multiplied by the power
of `X` that clears its denominator (`X s₁₁ = tX + 1`, `X^{k+1} qₖ = Pₖ*(X)`, `X𝔇 = t(X − ℓ)²`), so

  `baseP z j = X^N τ^{j+1} X^{3j} Ψⱼ`,   `N = wMax Ψⱼ`   (`val_baseP`).

The reversed polynomial is `Pₖ*(X) = X^{k+1} Pₖ(1/X)` since `Pₖ` has `k + 2` coefficients
(`length_pnc`, `hornerVal_reverse`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24

namespace NahmDR.BP

/-! ## Exact products -/

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem eval_tmulZ (w : ℕ → R) (p q : QPoly) : eval w (tmulZ p q) = eval w p * eval w q := by
  have h : ∀ p : QPoly, (p.map fun t => eval w (mulTerm t.1 t.2 q)).sum =
      eval w p * eval w q := by
    intro p
    induction p with
    | nil => simp
    | cons t p ih =>
      obtain ⟨m, c⟩ := t
      rw [List.map_cons, List.sum_cons, ih, eval_mulTerm, eval_cons]
      ring
  rw [tmulZ, TData.eval_bsum, List.map_map]
  exact h p

theorem eval_xZ (w : ℕ → R) (i : ℕ) : eval w (xZ i) = w i := eval_var w nvZ i

theorem eval_cZ (w : ℕ → R) (c : ℚ) : eval w (cZ c) = algebraMap ℚ R c := eval_const w nvZ c

theorem eval_tpowZ (w : ℕ → R) (b : QPoly) : ∀ k, eval w (tpowZ b k) = eval w b ^ k
  | 0 => by rw [tpowZ, eval_cZ, map_one, pow_zero]
  | k + 1 => by rw [tpowZ, eval_tmulZ, eval_tpowZ w b k, pow_succ]

/-- The exact fold over the substituted variables. -/
theorem eval_foldZ (w : ℕ → R) (T : List (List QPoly)) (f : ℕ → QPoly) (m : Mon) :
    ∀ L : List ℕ, (∀ i ∈ L, (T.getD i []).getD (m.getD i 0) [] = tpowZ (f i) (m.getD i 0)) →
      ∀ acc : QPoly, eval w (L.foldl (fun acc i => if m.getD i 0 = 0 then acc else
        tmulZ acc ((T.getD i []).getD (m.getD i 0) [])) acc) =
          eval w acc * (L.map fun i => eval w (f i) ^ m.getD i 0).prod
  | [], _, acc => by simp
  | i :: L, hL, acc => by
    simp only [List.foldl_cons]
    rw [eval_foldZ w T f m L (fun k hk => hL k (List.mem_cons_of_mem _ hk)), List.map_cons,
      List.prod_cons]
    by_cases h0 : m.getD i 0 = 0
    · rw [if_pos h0, h0, pow_zero, one_mul]
    · rw [if_neg h0, eval_tmulZ, hL i (List.mem_cons.mpr (Or.inl rfl)), eval_tpowZ]
      ring

theorem le_maxExp (i : ℕ) : ∀ (p : QPoly) (t : Mon × ℚ), t ∈ p → t.1.getD i 0 ≤ maxExp i p
  | [], t, h => by simp at h
  | s :: p, t, h => by
    have e : maxExp i (s :: p) = max (s.1.getD i 0) (maxExp i p) := rfl
    rw [e]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact (le_maxExp i p t h').trans (le_max_right _ _)

theorem le_wMax : ∀ (p : QPoly) (t : Mon × ℚ), t ∈ p → wZ t.1 ≤ wMax p
  | [], t, h => by simp at h
  | s :: p, t, h => by
    have e : wMax (s :: p) = max (wZ s.1) (wMax p) := rfl
    rw [e]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact (le_wMax p t h').trans (le_max_right _ _)

theorem getD_map_range {α : Type*} (f : ℕ → α) {n i : ℕ} (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The value of one term of the base computation. -/
theorem eval_termZ (w : ℕ → R) (z j N : ℕ) (T : List (List QPoly)) (TB : List QPoly)
    (t : Mon × ℚ)
    (hT : ∀ i ∈ varsB, (T.getD i []).getD (t.1.getD i 0) [] = tpowZ (baseZ z i) (t.1.getD i 0))
    (hTB : TB.getD (t.1.getD 6 0) [] = tpowZ (bpZ z) (t.1.getD 6 0)) :
    eval w (termZ j N T TB t) = algebraMap ℚ R t.2 * (w 3 ^ (3 * j + N - wZ t.1) *
      w 2 ^ (j + 1 - t.1.getD 6 0 - t.1.getD 7 0)) * eval w (bpZ z) ^ t.1.getD 6 0 *
        (varsB.map fun i => eval w (baseZ z i) ^ t.1.getD i 0).prod := by
  have e : termZ j N T TB t = varsB.foldl (fun acc i => if t.1.getD i 0 = 0 then acc else
      tmulZ acc ((T.getD i []).getD (t.1.getD i 0) [])) (tmulZ (smul t.2 (mul
        (pow nvZ (xZ 3) (3 * j + N - wZ t.1)) (pow nvZ (xZ 2) (j + 1 - t.1.getD 6 0 -
          t.1.getD 7 0)))) (TB.getD (t.1.getD 6 0) [])) := by
    unfold termZ
    rfl
  rw [e, eval_foldZ w T (baseZ z) t.1 varsB hT, eval_tmulZ, hTB, eval_tpowZ, eval_smul, eval_mul,
    eval_pow, eval_pow, eval_xZ, eval_xZ]

end Alg

/-! ## The reversed polynomials -/

section Rev

theorem length_derivAux : ∀ (i : ℕ) (l : List ℤ), (derivAux i l).length = l.length
  | _, [] => rfl
  | i, _ :: cs => by simp [derivAux, length_derivAux (i + 1) cs]

theorem length_addL : ∀ (a b : List ℤ), (addL a b).length = max a.length b.length
  | [], l => by simp [addL]
  | _ :: _, [] => by simp [addL]
  | _ :: as, _ :: bs => by
    simp only [addL, List.length_cons, length_addL as bs]
    rw [Nat.max_def, Nat.max_def]
    split_ifs <;> omega

theorem length_pnc : ∀ k : ℕ, (pnc k).length = k + 2
  | 0 => rfl
  | k + 1 => by
    have ih := length_pnc k
    have e : pnc (k + 1) = xMul (derivL (pnc k)) := rfl
    simp only [e, xMul, length_addL, List.length_cons, derivL, length_derivAux, List.length_tail,
      ih]
    rw [Nat.max_def]
    split_ifs <;> omega

variable {F : Type*} [Field F]

theorem hornerVal_append (x : F) :
    ∀ (A B : List ℤ), hornerVal x (A ++ B) = hornerVal x A + x ^ A.length * hornerVal x B
  | [], B => by simp [hornerVal]
  | c :: A, B => by
    simp only [List.cons_append, hornerVal, List.length_cons]
    rw [hornerVal_append x A B, pow_succ]
    ring

/-- `x · Σ cᵢ x^{n−i} = x^{n+1} Σ cᵢ x^{−i}`. -/
theorem hornerVal_reverse {x : F} (hx : x ≠ 0) :
    ∀ l : List ℤ, hornerVal x l.reverse * x = x ^ l.length * hornerVal x⁻¹ l
  | [] => by simp [hornerVal]
  | c :: cs => by
    have ih := hornerVal_reverse hx cs
    have hxi : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    rw [List.reverse_cons, hornerVal_append, List.length_reverse]
    simp only [hornerVal, List.length_cons]
    linear_combination ih - x ^ cs.length * hornerVal x⁻¹ cs * hxi

end Rev

/-! ## The base chart -/

section Chart

variable {w : ℕ → C7} {z : ℕ} {t u τ X ℓ B C : C7}

/-- The point of the base computation: `t, u, τ, X, X𝔇` with `X ≠ 0`, `ℓ`, `τB`, `τC = 1`. -/
structure ChartZ (w : ℕ → C7) (z : ℕ) (t u τ X ℓ B C : C7) : Prop where
  h0 : w 0 = t
  h1 : w 1 = u
  h2 : w 2 = τ
  h3 : w 3 = X
  h4 : w 4 = X * hessDet (t * ℓ ^ 2) (1 + t * ℓ) t X X⁻¹
  hX : X ≠ 0
  hl : eval w (ellZ z) = ℓ
  hB : τ * B = eval w (bpZ z)
  hC : τ * C = 1

/-- The power of `X` that clears the denominator of a substituted variable. -/
def wtZ (i : ℕ) : ℕ := if i = 2 then 1 else if i = 3 then 1 else if 19 ≤ i ∧ i ≤ 29 then i - 18 else 0

theorem wsum_varsB (m : Mon) : (varsB.map fun i => wtZ i * m.getD i 0).sum = wZ m := by
  have e1 : varsB = [2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25, 26, 27, 28, 29] := rfl
  have e2 : List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
  rw [e1, wZ, e2]
  simp [wtZ] <;> ring

theorem eval_revPQ (k : ℕ) (hX : X ≠ 0) (hw : w 3 = X) :
    eval w (revPQ nvZ k (xZ 3)) = X ^ (k + 1) * evalP k X⁻¹ := by
  rw [revPQ, eval_hornerQ, eval_xZ, hw, evalP_eq_hornerVal]
  have h := hornerVal_reverse hX (pnc k)
  rw [length_pnc] at h
  have h' : hornerVal X (pnc k).reverse * X = (X ^ (k + 1) * hornerVal X⁻¹ (pnc k)) * X := by
    rw [h]
    ring
  exact mul_right_cancel₀ hX h'

theorem chart_baseZ (H : ChartZ w z t u τ X ℓ B C) {i : ℕ} (hi : i ∈ varsB) :
    eval w (baseZ z i) = X ^ wtZ i * Top5.uval5 (t * ℓ ^ 2) (1 + t * ℓ) t B C X X⁻¹ i := by
  have hi' : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ (8 ≤ i ∧ i ≤ 18) ∨ (19 ≤ i ∧ i ≤ 29) := by
    simp only [varsB, List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil,
      or_false] at hi
    omega
  have hXi : X * X⁻¹ = 1 := mul_inv_cancel₀ H.hX
  rcases hi' with rfl | rfl | rfl | rfl | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have e : baseZ z 2 = xZ 4 := rfl
    have ew : wtZ 2 = 1 := rfl
    rw [e, eval_xZ, H.h4, Top5.uv2, ew, pow_one]
  · have e : baseZ z 3 = add (mul (xZ 0) (xZ 3)) (cZ 1) := rfl
    have ew : wtZ 3 = 1 := rfl
    rw [e, eval_add, eval_mul, eval_xZ, eval_xZ, eval_cZ, map_one, H.h0, H.h3, Top5.uv3, ew,
      pow_one]
    linear_combination -hXi
  · have e : baseZ z 4 = neg (add (cZ 1) (mul (xZ 0) (ellZ z))) := rfl
    have ew : wtZ 4 = 0 := rfl
    rw [e, eval_neg, eval_add, eval_mul, eval_cZ, eval_xZ, map_one, H.h0, H.hl, Top5.uv4, ew,
      pow_zero, one_mul]
  · have e : baseZ z 5 = add (mul (xZ 0) (mul (ellZ z) (ellZ z))) (xZ 3) := rfl
    have ew : wtZ 5 = 0 := rfl
    rw [e, eval_add, eval_mul, eval_mul, eval_xZ, eval_xZ, H.h0, H.h3, H.hl, Top5.uv5, ew,
      pow_zero, one_mul]
    ring
  · have e : baseZ z i = evalPQ nvZ (i - 8) (xZ 3) := by
      simp only [baseZ, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
        if_neg (show i ≠ 4 by omega), if_neg (show i ≠ 5 by omega), if_pos (And.intro k1 k2)]
    have ew : wtZ i = 0 := by
      simp only [wtZ, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
        if_neg (show ¬ (19 ≤ i ∧ i ≤ 29) by omega)]
    rw [e, evalPQ, eval_hornerQ, eval_xZ, H.h3, ← evalP_eq_hornerVal, ew, pow_zero, one_mul,
      Top5.uv_P _ _ _ _ _ _ _ k1 k2]
  · have e : baseZ z i = revPQ nvZ (i - 19) (xZ 3) := by
      simp only [baseZ, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
        if_neg (show i ≠ 4 by omega), if_neg (show i ≠ 5 by omega),
        if_neg (show ¬ (8 ≤ i ∧ i ≤ 18) by omega), if_pos (And.intro k1 k2)]
    have ew : wtZ i = i - 19 + 1 := by
      simp only [wtZ, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
        if_pos (And.intro k1 k2)]
      omega
    rw [e, eval_revPQ (i - 19) H.hX H.h3, ew, Top5.uv_Q _ _ _ _ _ _ _ k1 k2]

/-- `∏ (X^{wᵢ} gᵢ)^{eᵢ} = X^{Σ wᵢ eᵢ} ∏ gᵢ^{eᵢ}`. -/
theorem prod_pow_mul (L : List ℕ) (f g : ℕ → C7) (wt e : ℕ → ℕ) (x : C7)
    (h : ∀ i ∈ L, f i = x ^ wt i * g i) :
    (L.map fun i => f i ^ e i).prod =
      x ^ (L.map fun i => wt i * e i).sum * (L.map fun i => g i ^ e i).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hi := h i (List.mem_cons.mpr (Or.inl rfl))
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.sum_cons,
      List.prod_cons, hi, ih fun k hk => h k (List.mem_cons_of_mem _ hk), mul_pow, ← pow_mul,
      pow_add]
    ring

theorem prod_baseZ (H : ChartZ w z t u τ X ℓ B C) (m : Mon) :
    (varsB.map fun i => eval w (baseZ z i) ^ m.getD i 0).prod =
      X ^ wZ m * (varsB.map fun i =>
        Top5.uval5 (t * ℓ ^ 2) (1 + t * ℓ) t B C X X⁻¹ i ^ m.getD i 0).prod := by
  rw [← wsum_varsB m]
  exact prod_pow_mul varsB (fun i => eval w (baseZ z i))
    (Top5.uval5 (t * ℓ ^ 2) (1 + t * ℓ) t B C X X⁻¹) wtZ (fun i => m.getD i 0) X
    (fun i hi => chart_baseZ H hi)

/-- A universal monomial (no `u, v`, at most `30` variables) at `uval5`. -/
theorem evalMon_uval5 (a b d B C X Y : C7) (m : Mon) (hlen : m.length ≤ 30)
    (h0 : m.getD 0 0 = 0) (h1 : m.getD 1 0 = 0) :
    evalMon (Top5.uval5 a b d B C X Y) m =
      B ^ m.getD 6 0 * C ^ m.getD 7 0 *
        (varsB.map fun i => Top5.uval5 a b d B C X Y i ^ m.getD i 0).prod := by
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
  have hp : (allL.map fun i => Top5.uval5 a b d B C X Y i ^ m.getD i 0).prod =
      B ^ m.getD 6 0 * C ^ m.getD 7 0 *
        (varsS.map fun i => Top5.uval5 a b d B C X Y i ^ m.getD i 0).prod := by
    rw [allL, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h0, h1, pow_zero]
    rw [Top5.uv6, Top5.uv7]
    ring
  rw [hm, hz, mul_one, hp]
  rfl

/-- **The value of one base term.** -/
theorem term_valueZ (H : ChartZ w z t u τ X ℓ B C) {j N : ℕ} (tm : Mon × ℚ)
    (hlen : tm.1.length ≤ 30) (h0 : tm.1.getD 0 0 = 0) (h1 : tm.1.getD 1 0 = 0)
    (hsd : tm.1.getD 6 0 + tm.1.getD 7 0 ≤ j + 1) (hN : wZ tm.1 ≤ N) :
    X ^ N * (τ ^ (j + 1) * X ^ (3 * j) * (algebraMap ℚ C7 tm.2 *
        evalMon (Top5.uval5 (t * ℓ ^ 2) (1 + t * ℓ) t B C X X⁻¹) tm.1)) =
      algebraMap ℚ C7 tm.2 * (w 3 ^ (3 * j + N - wZ tm.1) *
        w 2 ^ (j + 1 - tm.1.getD 6 0 - tm.1.getD 7 0)) * eval w (bpZ z) ^ tm.1.getD 6 0 *
          (varsB.map fun i => eval w (baseZ z i) ^ tm.1.getD i 0).prod := by
  obtain ⟨m, c⟩ := tm
  simp only at hlen h0 h1 hsd hN ⊢
  rw [evalMon_uval5 _ _ _ _ _ _ _ m hlen h0 h1, prod_baseZ H m, H.h3, H.h2, ← H.hB]
  generalize (varsB.map fun i =>
    Top5.uval5 (t * ℓ ^ 2) (1 + t * ℓ) t B C X X⁻¹ i ^ m.getD i 0).prod = P
  obtain ⟨r, hr⟩ : ∃ r, r = j + 1 - m.getD 6 0 - m.getD 7 0 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 3 * j + N - wZ m := ⟨_, rfl⟩
  have er2 : j + 1 = r + m.getD 6 0 + m.getD 7 0 := by omega
  have hx : X ^ N * X ^ (3 * j) = X ^ s * X ^ wZ m := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [← hr, ← hs, er2]
  have hC' : τ ^ m.getD 7 0 * C ^ m.getD 7 0 = 1 := by rw [← mul_pow, H.hC, one_pow]
  linear_combination (algebraMap ℚ C7 c * τ ^ r * τ ^ m.getD 6 0 * B ^ m.getD 6 0 * P *
      (τ ^ m.getD 7 0 * C ^ m.getD 7 0)) * hx +
    (algebraMap ℚ C7 c * X ^ s * X ^ wZ m * τ ^ r * τ ^ m.getD 6 0 * B ^ m.getD 6 0 * P) * hC'

/-- `X𝔇 = t(X − ℓ)²` on the base family. -/
theorem base_hessDet (H : ChartZ w z t u τ X ℓ B C) : w 4 = eval w (sDZ z) := by
  have hXi : X * X⁻¹ = 1 := mul_inv_cancel₀ H.hX
  rw [sDZ, eval_mul, eval_mul, eval_sub, eval_xZ, eval_xZ, H.h0, H.h3, H.hl, H.h4, hessDet]
  linear_combination (t * ℓ ^ 2 + X) * hXi

/-- **The exact base computation.** -/
theorem val_baseP {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) (H : ChartZ w z t u τ X ℓ B C)
    (hD : hessDet (t * ℓ ^ 2) (1 + t * ℓ) t X X⁻¹ ≠ 0) :
    eval w (baseP z j) = X ^ wMax (psiLit j) * (τ ^ (j + 1) * X ^ (3 * j) *
      Psi (t * ℓ ^ 2) (1 + t * ℓ) t B C X X⁻¹ j) := by
  have e : baseP z j = substZ 4 (sDZ z) (TData.bsum 30 ((psiLit j).map (termZ j (wMax (psiLit j))
      ((List.range 30).map fun i => (List.range (maxExp i (psiLit j) + 1)).map
        (tpowZ (baseZ z i))) ((List.range (j + 2)).map (tpowZ (bpZ z)))))) := rfl
  rw [e, substZ, TData.eval_hornerL, hval_groupsOf w 4 (sDZ z) (base_hessDet H),
    TData.eval_bsum, List.map_map]
  have hpsi := Wt22.eval_psi4 (B := B) (C := C) hD hj
  have hchk := psiChk_lit hj
  simp only [psiChk, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨_, hterms⟩ := hchk
  rw [← hpsi, ← eval_psiLit hj,
    eval_eq_sum (Top5.uval5 (t * ℓ ^ 2) (1 + t * ℓ) t B C X X⁻¹) (psiLit j),
    ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun tm htm => ?_
  have h := hterms tm htm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [Function.comp_apply, eval_termZ w z j _ _ _ tm]
  · exact (term_valueZ H tm h.1.1.1 h.1.1.2 h.1.2 h.2 (le_wMax _ tm htm)).symm
  · intro i hi
    rw [getD_map_range _ _ (varsB_lt i hi),
      getD_map_range _ _ (Nat.lt_succ_of_le (le_maxExp i _ tm htm))]
  · have h2 := h.2
    rw [getD_map_range _ _ (by omega : tm.1.getD 6 0 < j + 2)]

end Chart

end NahmDR.BP
