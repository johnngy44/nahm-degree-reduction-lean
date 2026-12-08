import NahmDR.BP24Base
import NahmDR.FP24Defs

/-!
# The five flat pairs: the value of the exact base computation

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.13. On
the base family `a = tℓ²`, `b = 1 + tℓ`, `d = t`, `Y = 1/X`, `τB = ℓ`, `τC = 1`, with
`ℓ = u + z` (`z = 1, …, 5`), the computation `basePF z j` of `FP24Defs.lean` is exact:

  `basePF z j = X^N τ^{j+1} X^{3j} Ψⱼ`,   `N = wMax Ψⱼ`   (`val_basePF`).

This is `BP24Base.lean` with the family of `FP24Defs.lean`; the lemmas on exact products and on
the reversed polynomials are those of `BP24Base.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.BP

namespace NahmDR.FP

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The value of one term of the base computation. -/
theorem eval_termF (w : ℕ → R) (z j N : ℕ) (T : List (List QPoly)) (TB : List QPoly)
    (t : Mon × ℚ)
    (hT : ∀ i ∈ varsB, (T.getD i []).getD (t.1.getD i 0) [] = tpowZ (baseF z i) (t.1.getD i 0))
    (hTB : TB.getD (t.1.getD 6 0) [] = tpowZ (ellF z) (t.1.getD 6 0)) :
    eval w (termZ j N T TB t) = algebraMap ℚ R t.2 * (w 3 ^ (3 * j + N - wZ t.1) *
      w 2 ^ (j + 1 - t.1.getD 6 0 - t.1.getD 7 0)) * eval w (ellF z) ^ t.1.getD 6 0 *
        (varsB.map fun i => eval w (baseF z i) ^ t.1.getD i 0).prod := by
  have e : termZ j N T TB t = varsB.foldl (fun acc i => if t.1.getD i 0 = 0 then acc else
      tmulZ acc ((T.getD i []).getD (t.1.getD i 0) [])) (tmulZ (smul t.2 (mul
        (pow nvZ (xZ 3) (3 * j + N - wZ t.1)) (pow nvZ (xZ 2) (j + 1 - t.1.getD 6 0 -
          t.1.getD 7 0)))) (TB.getD (t.1.getD 6 0) [])) := by
    unfold termZ
    rfl
  rw [e, eval_foldZ w T (baseF z) t.1 varsB hT, eval_tmulZ, hTB, eval_tpowZ, eval_smul, eval_mul,
    eval_pow, eval_pow, eval_xZ, eval_xZ]

end Alg

/-! ## The base chart -/

section Chart

variable {w : ℕ → C7} {z : ℕ} {t u τ X ℓ B C : C7}

/-- The point of the base computation: `t, u, τ, X, X𝔇` with `X ≠ 0`, `ℓ`, `τB`, `τC = 1`. -/
structure ChartF (w : ℕ → C7) (z : ℕ) (t u τ X ℓ B C : C7) : Prop where
  h0 : w 0 = t
  h1 : w 1 = u
  h2 : w 2 = τ
  h3 : w 3 = X
  h4 : w 4 = X * hessDet (t * ℓ ^ 2) (1 + t * ℓ) t X X⁻¹
  hX : X ≠ 0
  hl : eval w (ellF z) = ℓ
  hB : τ * B = eval w (ellF z)
  hC : τ * C = 1

theorem chart_baseF (H : ChartF w z t u τ X ℓ B C) {i : ℕ} (hi : i ∈ varsB) :
    eval w (baseF z i) = X ^ wtZ i * Top5.uval5 (t * ℓ ^ 2) (1 + t * ℓ) t B C X X⁻¹ i := by
  have hi' : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ (8 ≤ i ∧ i ≤ 18) ∨ (19 ≤ i ∧ i ≤ 29) := by
    simp only [varsB, List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil,
      or_false] at hi
    omega
  have hXi : X * X⁻¹ = 1 := mul_inv_cancel₀ H.hX
  rcases hi' with rfl | rfl | rfl | rfl | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have e : baseF z 2 = xZ 4 := rfl
    have ew : wtZ 2 = 1 := rfl
    rw [e, eval_xZ, H.h4, Top5.uv2, ew, pow_one]
  · have e : baseF z 3 = add (mul (xZ 0) (xZ 3)) (cZ 1) := rfl
    have ew : wtZ 3 = 1 := rfl
    rw [e, eval_add, eval_mul, eval_xZ, eval_xZ, eval_cZ, map_one, H.h0, H.h3, Top5.uv3, ew,
      pow_one]
    linear_combination -hXi
  · have e : baseF z 4 = neg (add (cZ 1) (mul (xZ 0) (ellF z))) := rfl
    have ew : wtZ 4 = 0 := rfl
    rw [e, eval_neg, eval_add, eval_mul, eval_cZ, eval_xZ, map_one, H.h0, H.hl, Top5.uv4, ew,
      pow_zero, one_mul]
  · have e : baseF z 5 = add (mul (xZ 0) (mul (ellF z) (ellF z))) (xZ 3) := rfl
    have ew : wtZ 5 = 0 := rfl
    rw [e, eval_add, eval_mul, eval_mul, eval_xZ, eval_xZ, H.h0, H.h3, H.hl, Top5.uv5, ew,
      pow_zero, one_mul]
    ring
  · have e : baseF z i = evalPQ nvZ (i - 8) (xZ 3) := by
      simp only [baseF, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
        if_neg (show i ≠ 4 by omega), if_neg (show i ≠ 5 by omega), if_pos (And.intro k1 k2)]
    have ew : wtZ i = 0 := by
      simp only [wtZ, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
        if_neg (show ¬ (19 ≤ i ∧ i ≤ 29) by omega)]
    rw [e, evalPQ, eval_hornerQ, eval_xZ, H.h3, ← evalP_eq_hornerVal, ew, pow_zero, one_mul,
      Top5.uv_P _ _ _ _ _ _ _ k1 k2]
  · have e : baseF z i = revPQ nvZ (i - 19) (xZ 3) := by
      simp only [baseF, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
        if_neg (show i ≠ 4 by omega), if_neg (show i ≠ 5 by omega),
        if_neg (show ¬ (8 ≤ i ∧ i ≤ 18) by omega), if_pos (And.intro k1 k2)]
    have ew : wtZ i = i - 19 + 1 := by
      simp only [wtZ, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
        if_pos (And.intro k1 k2)]
      omega
    rw [e, eval_revPQ (i - 19) H.hX H.h3, ew, Top5.uv_Q _ _ _ _ _ _ _ k1 k2]

theorem prod_baseF (H : ChartF w z t u τ X ℓ B C) (m : Mon) :
    (varsB.map fun i => eval w (baseF z i) ^ m.getD i 0).prod =
      X ^ wZ m * (varsB.map fun i =>
        Top5.uval5 (t * ℓ ^ 2) (1 + t * ℓ) t B C X X⁻¹ i ^ m.getD i 0).prod := by
  rw [← wsum_varsB m]
  exact prod_pow_mul varsB (fun i => eval w (baseF z i))
    (Top5.uval5 (t * ℓ ^ 2) (1 + t * ℓ) t B C X X⁻¹) wtZ (fun i => m.getD i 0) X
    (fun i hi => chart_baseF H hi)

/-- **The value of one base term.** -/
theorem term_valueF (H : ChartF w z t u τ X ℓ B C) {j N : ℕ} (tm : Mon × ℚ)
    (hlen : tm.1.length ≤ 30) (h0 : tm.1.getD 0 0 = 0) (h1 : tm.1.getD 1 0 = 0)
    (hsd : tm.1.getD 6 0 + tm.1.getD 7 0 ≤ j + 1) (hN : wZ tm.1 ≤ N) :
    X ^ N * (τ ^ (j + 1) * X ^ (3 * j) * (algebraMap ℚ C7 tm.2 *
        evalMon (Top5.uval5 (t * ℓ ^ 2) (1 + t * ℓ) t B C X X⁻¹) tm.1)) =
      algebraMap ℚ C7 tm.2 * (w 3 ^ (3 * j + N - wZ tm.1) *
        w 2 ^ (j + 1 - tm.1.getD 6 0 - tm.1.getD 7 0)) * eval w (ellF z) ^ tm.1.getD 6 0 *
          (varsB.map fun i => eval w (baseF z i) ^ tm.1.getD i 0).prod := by
  obtain ⟨m, c⟩ := tm
  simp only at hlen h0 h1 hsd hN ⊢
  rw [evalMon_uval5 _ _ _ _ _ _ _ m hlen h0 h1, prod_baseF H m, H.h3, H.h2, ← H.hB]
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
theorem base_hessDetF (H : ChartF w z t u τ X ℓ B C) : w 4 = eval w (sDF z) := by
  have hXi : X * X⁻¹ = 1 := mul_inv_cancel₀ H.hX
  rw [sDF, eval_mul, eval_mul, eval_sub, eval_xZ, eval_xZ, H.h0, H.h3, H.hl, H.h4, hessDet]
  linear_combination (t * ℓ ^ 2 + X) * hXi

/-- **The exact base computation.** -/
theorem val_basePF {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) (H : ChartF w z t u τ X ℓ B C)
    (hD : hessDet (t * ℓ ^ 2) (1 + t * ℓ) t X X⁻¹ ≠ 0) :
    eval w (basePF z j) = X ^ wMax (psiLit j) * (τ ^ (j + 1) * X ^ (3 * j) *
      Psi (t * ℓ ^ 2) (1 + t * ℓ) t B C X X⁻¹ j) := by
  have e : basePF z j = substZ 4 (sDF z) (TData.bsum 30 ((psiLit j).map (termZ j (wMax (psiLit j))
      ((List.range 30).map fun i => (List.range (maxExp i (psiLit j) + 1)).map
        (tpowZ (baseF z i))) ((List.range (j + 2)).map (tpowZ (ellF z)))))) := rfl
  rw [e, substZ, TData.eval_hornerL, hval_groupsOf w 4 (sDF z) (base_hessDetF H),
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
  rw [Function.comp_apply, eval_termF w z j _ _ _ tm]
  · exact (term_valueF H tm h.1.1.1 h.1.1.2 h.1.2 h.2 (le_wMax _ tm htm)).symm
  · intro i hi
    rw [getD_map_range _ _ (varsB_lt i hi),
      getD_map_range _ _ (Nat.lt_succ_of_le (BP.le_maxExp i _ tm htm))]
  · have h2 := h.2
    rw [getD_map_range _ _ (by omega : tm.1.getD 6 0 < j + 2)]

end Chart

end NahmDR.FP
