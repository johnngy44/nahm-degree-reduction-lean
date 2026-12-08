import NahmDR.Soft24Defs
import NahmDR.Wt22
import NahmDR.UFlat
import NahmDR.Trunc22

/-!
# Theorem 24.1: the truncation error

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.1. The
computation of `Soft24Defs.lean` drops, in every product, the terms whose record dominates a
generator of `gensS j`. This file bounds the error.

Fix a point `w` of `ℂ₇` with integral coordinates, `w₃₃ w₃₄ = 1`, and bounds

  `‖a‖, ‖b - 1‖, ‖d‖ ≤ u`,  `‖D‖ ≤ δ`,  `‖Z‖ ≤ ζ`,  `‖π‖ ≤ p`

(`a = w₃₀, …`; `Pt`), and a number `ρ` with `u^{g₁} δ^{g₂} ζ^{g₃} p^{g₄} ≤ ρ` for every generator
`g`. A dropped term then has value at most `ρ` (`norm_drop`), and a truncated product of two
approximations within `ρ` is an approximation within `ρ` (`ap_tmulF`). Since the universal
`Ψⱼ` evaluates to `Ψⱼ` (`Wt22.eval_psi4`), the truncated `Pⱼ` is within `ρ` of
`π^{j+1} b^{j+1} h^{3j} Ψⱼ`, at the chart

  `X = h - a`,  `Y = (b² + D)/h - d`,  `bπB = Z + hV`,  `πC = V`,  `ξ = w₃₉ = X`,  `η = w₄₀ = Y`.

Stage one (`approx_TS1`) treats `ξ, η` as variables; the truncated Horner substitutions of stage
two (`ap_hornS`) keep the approximation, since `w₄₀` and `w₃₉` are the values of the substituted
polynomials (`approx_TS`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7

namespace NahmDR.Soft24

/-! ## Monomials -/

section Mon

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem set_comm' : ∀ (m : Mon) (i k x y : ℕ), i ≠ k → (m.set i x).set k y = (m.set k y).set i x
  | [], _, _, _, _, _ => rfl
  | _ :: _, 0, 0, _, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _, _ => rfl
  | e :: es, i + 1, k + 1, x, y, h => congrArg (e :: ·) (set_comm' es i k x y (by omega))

theorem set_set' : ∀ (m : Mon) (i x y : ℕ), (m.set i x).set i y = m.set i y
  | [], _, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | e :: es, i + 1, x, y => congrArg (e :: ·) (set_set' es i x y)

theorem getD_set_le' : ∀ (m : Mon) (i x : ℕ), x ≤ m.getD i 0 → (m.set i x).getD i 0 = x
  | [], i, x, h => by
    have h1 : ([] : Mon).getD i 0 = 0 := rfl
    rw [h1] at h
    have h0 : x = 0 := Nat.le_zero.mp h
    rw [h0]
    rfl
  | _ :: _, 0, _, _ => rfl
  | _ :: es, i + 1, x, h => getD_set_le' es i x h

/-- **Cancelling `h · (1/h)`.** -/
theorem evalMon_cancelS (v : ℕ → R) (hv : v 33 * v 34 = 1) (m : Mon) :
    evalMon v (cancelMonS m) = evalMon v m := by
  obtain ⟨a, ha⟩ : ∃ a, a = m.getD 33 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = m.getD 34 0 := ⟨_, rfl⟩
  have hk1 : min a b ≤ a := min_le_left _ _
  have hk2 : min a b ≤ b := min_le_right _ _
  have ec : cancelMonS m = (m.set 33 (a - min a b)).set 34 (b - min a b) := by
    rw [ha, hb]
    rfl
  -- the cancelled monomial
  have g33 : ((m.set 33 (a - min a b)).set 34 (b - min a b)).getD 33 0 = a - min a b := by
    rw [getD_set_ne _ 34 33 _ (by norm_num)]
    exact getD_set_le' m 33 _ (by rw [← ha]; exact Nat.sub_le _ _)
  have s33 : ((m.set 33 (a - min a b)).set 34 (b - min a b)).set 33 0 =
      (m.set 33 0).set 34 (b - min a b) := by
    rw [set_comm' _ 34 33 _ _ (by norm_num), set_set']
  have g34 : ((m.set 33 0).set 34 (b - min a b)).getD 34 0 = b - min a b := by
    refine getD_set_le' _ 34 _ ?_
    rw [getD_set_ne m 33 34 0 (by norm_num), ← hb]
    exact Nat.sub_le _ _
  have s34 : ((m.set 33 0).set 34 (b - min a b)).set 34 0 = (m.set 33 0).set 34 0 := set_set' _ _ _ _
  have x1 := evalMon_extract v ((m.set 33 (a - min a b)).set 34 (b - min a b)) 33
  rw [g33, s33] at x1
  have x2 := evalMon_extract v ((m.set 33 0).set 34 (b - min a b)) 34
  rw [g34, s34] at x2
  -- the original monomial
  have y1 := evalMon_extract v m 33
  have y2 := evalMon_extract v (m.set 33 0) 34
  rw [getD_set_ne m 33 34 0 (by norm_num)] at y2
  rw [← ha] at y1
  rw [← hb] at y2
  have hav : v 33 ^ a = v 33 ^ (a - min a b) * v 33 ^ min a b := by
    rw [← pow_add, Nat.sub_add_cancel hk1]
  have hbv : v 34 ^ b = v 34 ^ (b - min a b) * v 34 ^ min a b := by
    rw [← pow_add, Nat.sub_add_cancel hk2]
  have hone : v 33 ^ min a b * v 34 ^ min a b = 1 := by rw [← mul_pow, hv, one_pow]
  rw [ec, x1, x2, y1, y2, hav, hbv]
  linear_combination (-(v 33 ^ (a - min a b) * v 34 ^ (b - min a b) *
    evalMon v ((m.set 33 0).set 34 0))) * hone

theorem eval_cancelS (v : ℕ → R) (hv : v 33 * v 34 = 1) (p : QPoly) :
    eval v (cancelS p) = eval v p := by
  rw [cancelS, eval_normalize, eval_eq_sum, eval_eq_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨m, c⟩ := t
  simp only [Function.comp_apply]
  rw [evalMon_cancelS v hv]

/-- Splitting by a predicate. -/
theorem eval_filter_split (v : ℕ → R) (f : Mon × ℚ → Bool) :
    ∀ p : QPoly, eval v (p.filter f) + eval v (p.filter fun t => !f t) = eval v p
  | [] => by simp
  | (m, c) :: p => by
    have ih := eval_filter_split v f p
    cases hf : f (m, c) with
    | true =>
      have e1 : List.filter f ((m, c) :: p) = (m, c) :: List.filter f p := by
        simp [List.filter_cons, hf]
      have e2 : List.filter (fun t => !f t) ((m, c) :: p) = List.filter (fun t => !f t) p := by
        simp [List.filter_cons, hf]
      rw [e1, e2, eval_cons, eval_cons, ← ih]
      ring
    | false =>
      have e1 : List.filter f ((m, c) :: p) = List.filter f p := by
        simp [List.filter_cons, hf]
      have e2 : List.filter (fun t => !f t) ((m, c) :: p) =
          (m, c) :: List.filter (fun t => !f t) p := by
        simp [List.filter_cons, hf]
      rw [e1, e2, eval_cons, eval_cons, ← ih]
      ring

/-- The product over a list of variables, extracted from a monomial. -/
def clearL (L : List ℕ) (m : Mon) : Mon := L.foldl (fun m' i => m'.set i 0) m

theorem evalMon_prodL (v : ℕ → R) :
    ∀ (L : List ℕ) (m : Mon), L.Nodup →
      evalMon v m = (L.map fun i => v i ^ m.getD i 0).prod * evalMon v (clearL L m)
  | [], m, _ => by simp [clearL]
  | i :: L, m, hnd => by
    have hi : i ∉ L := (List.nodup_cons.mp hnd).1
    have ih := evalMon_prodL v L (m.set i 0) (List.nodup_cons.mp hnd).2
    have hmap : (L.map fun k => v k ^ (m.set i 0).getD k 0) = L.map fun k => v k ^ m.getD k 0 :=
      List.map_congr_left fun k hk => by
        rw [getD_set_ne m i k 0 (fun h => hi (h ▸ hk))]
    have ec : clearL (i :: L) m = clearL L (m.set i 0) := rfl
    rw [evalMon_extract v m i, ih, hmap, ec, List.map_cons, List.prod_cons]
    ring

theorem getD_clearL_out : ∀ (L : List ℕ) (m : Mon) (k : ℕ), k ∉ L →
    (clearL L m).getD k 0 = m.getD k 0
  | [], _, _, _ => rfl
  | i :: L, m, k, h => by
    have ec : clearL (i :: L) m = clearL L (m.set i 0) := rfl
    have hk : k ∉ L := fun hk => h (List.mem_cons_of_mem _ hk)
    have hki : k ≠ i := fun hki => h (by rw [hki]; exact List.mem_cons.mpr (Or.inl rfl))
    rw [ec, getD_clearL_out L (m.set i 0) k hk, getD_set_ne m i k 0 hki]

theorem getD_clearL : ∀ (L : List ℕ) (m : Mon) (k : ℕ), k ∈ L → (clearL L m).getD k 0 = 0
  | [], _, _, h => absurd h (by simp)
  | i :: L, m, k, h => by
    have ec : clearL (i :: L) m = clearL L (m.set i 0) := rfl
    rw [ec]
    by_cases hk : k ∈ L
    · exact getD_clearL L (m.set i 0) k hk
    · have hki : k = i := by
        rcases List.mem_cons.mp h with h1 | h1
        · exact h1
        · exact absurd h1 hk
      rw [getD_clearL_out L (m.set i 0) k hk, hki]
      exact getD_set_self m i

theorem evalMonAux_zero (v : ℕ → R) :
    ∀ (m : Mon) (j : ℕ), (∀ k, m.getD k 0 = 0) → evalMonAux v j m = 1
  | [], _, _ => rfl
  | e :: es, j, h => by
    have h0 : e = 0 := h 0
    rw [evalMonAux, h0, pow_zero, one_mul]
    exact evalMonAux_zero v es (j + 1) fun k => h (k + 1)

end Mon

/-! ## The point and the dropped terms -/

/-- The hypotheses on the point: integral coordinates, `h · (1/h) = 1`, and the bounds. -/
structure Pt (j : ℕ) (w : ℕ → C7) (ρ u δ ζ p : ℝ) : Prop where
  hw : ∀ i, ‖w i‖ ≤ 1
  hh : w 33 * w 34 = 1
  hu0 : 0 ≤ u
  hu1 : u ≤ 1
  hδ0 : 0 ≤ δ
  hδ1 : δ ≤ 1
  hζ0 : 0 ≤ ζ
  hζ1 : ζ ≤ 1
  hp0 : 0 ≤ p
  hp1 : p ≤ 1
  na : ‖w 30‖ ≤ u
  nb : ‖w 31‖ ≤ u
  nd : ‖w 32‖ ≤ u
  nD : ‖w 35‖ ≤ δ
  nZ : ‖w 36‖ ≤ ζ
  np : ‖w 38‖ ≤ p
  hρ : 0 ≤ ρ
  hgen : ∀ g ∈ gensS j, u ^ g.1 * δ ^ g.2.1 * ζ ^ g.2.2.1 * p ^ g.2.2.2 ≤ ρ

variable {j : ℕ} {w : ℕ → C7} {ρ u δ ζ p : ℝ}

/-- The size of a monomial is bounded by its record. -/
theorem norm_evalMon_rec (P : Pt j w ρ u δ ζ p) (m : Mon) :
    ‖evalMon w m‖ ≤ u ^ (recOf m).1 * δ ^ (recOf m).2.1 * ζ ^ (recOf m).2.2.1 *
      p ^ (recOf m).2.2.2 := by
  have hnd : [30, 31, 32, 35, 36, 38].Nodup := by decide
  have e0 := evalMon_prodL w [30, 31, 32, 35, 36, 38] m hnd
  have e : evalMon w m = w 30 ^ m.getD 30 0 * w 31 ^ m.getD 31 0 * w 32 ^ m.getD 32 0 *
      w 35 ^ m.getD 35 0 * w 36 ^ m.getD 36 0 * w 38 ^ m.getD 38 0 *
        evalMon w (clearL [30, 31, 32, 35, 36, 38] m) := by
    rw [e0]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hr : ‖evalMon w (clearL [30, 31, 32, 35, 36, 38] m)‖ ≤ 1 :=
    norm_evalMonAux_le_one P.hw _ 0
  have b1 := pow_le_pow_left₀ (norm_nonneg _) P.na (m.getD 30 0)
  have b2 := pow_le_pow_left₀ (norm_nonneg _) P.nb (m.getD 31 0)
  have b3 := pow_le_pow_left₀ (norm_nonneg _) P.nd (m.getD 32 0)
  have b4 := pow_le_pow_left₀ (norm_nonneg _) P.nD (m.getD 35 0)
  have b5 := pow_le_pow_left₀ (norm_nonneg _) P.nZ (m.getD 36 0)
  have b6 := pow_le_pow_left₀ (norm_nonneg _) P.np (m.getD 38 0)
  have p1 : 0 ≤ u ^ m.getD 30 0 := pow_nonneg P.hu0 _
  have p2 : 0 ≤ u ^ m.getD 31 0 := pow_nonneg P.hu0 _
  have p3 : 0 ≤ u ^ m.getD 32 0 := pow_nonneg P.hu0 _
  have p4 : 0 ≤ δ ^ m.getD 35 0 := pow_nonneg P.hδ0 _
  have p5 : 0 ≤ ζ ^ m.getD 36 0 := pow_nonneg P.hζ0 _
  have p6 : 0 ≤ p ^ m.getD 38 0 := pow_nonneg P.hp0 _
  have q1 := norm_nonneg (w 30 ^ m.getD 30 0)
  have q2 := norm_nonneg (w 31 ^ m.getD 31 0)
  have q3 := norm_nonneg (w 32 ^ m.getD 32 0)
  have q4 := norm_nonneg (w 35 ^ m.getD 35 0)
  have q5 := norm_nonneg (w 36 ^ m.getD 36 0)
  have q6 := norm_nonneg (w 38 ^ m.getD 38 0)
  rw [norm_pow] at q1 q2 q3 q4 q5 q6
  rw [e, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_pow, norm_pow, norm_pow, norm_pow]
  have c1 := mul_le_mul b1 b2 q2 p1
  have c2 := mul_le_mul c1 b3 q3 (mul_nonneg p1 p2)
  have c3 := mul_le_mul c2 b4 q4 (mul_nonneg (mul_nonneg p1 p2) p3)
  have c4 := mul_le_mul c3 b5 q5 (mul_nonneg (mul_nonneg (mul_nonneg p1 p2) p3) p4)
  have c5 := mul_le_mul c4 b6 q6
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 p2) p3) p4) p5)
  have c6 := mul_le_mul c5 hr (norm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p1 p2) p3) p4) p5) p6)
  refine c6.trans (le_of_eq ?_)
  simp only [recOf]
  rw [pow_add, pow_add]
  ring

/-- A record that dominates a generator gives a small monomial. -/
theorem mon_le_of_ge (P : Pt j w ρ u δ ζ p) {e g : ℕ × ℕ × ℕ × ℕ} (h : geR e g = true) :
    u ^ e.1 * δ ^ e.2.1 * ζ ^ e.2.2.1 * p ^ e.2.2.2 ≤
      u ^ g.1 * δ ^ g.2.1 * ζ ^ g.2.2.1 * p ^ g.2.2.2 := by
  simp only [geR, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have c1 := pow_le_pow_of_le_one P.hu0 P.hu1 h1
  have c2 := pow_le_pow_of_le_one P.hδ0 P.hδ1 h2
  have c3 := pow_le_pow_of_le_one P.hζ0 P.hζ1 h3
  have c4 := pow_le_pow_of_le_one P.hp0 P.hp1 h4
  have q1 := pow_nonneg P.hu0 e.1
  have q2 := pow_nonneg P.hδ0 e.2.1
  have q3 := pow_nonneg P.hζ0 e.2.2.1
  have q4 := pow_nonneg P.hp0 e.2.2.2
  have r1 := mul_le_mul c1 c2 q2 (pow_nonneg P.hu0 _)
  have r2 := mul_le_mul r1 c3 q3 (mul_nonneg (pow_nonneg P.hu0 _) (pow_nonneg P.hδ0 _))
  exact mul_le_mul r2 c4 q4
    (mul_nonneg (mul_nonneg (pow_nonneg P.hu0 _) (pow_nonneg P.hδ0 _)) (pow_nonneg P.hζ0 _))

/-- **A dropped monomial is at most `ρ`.** -/
theorem norm_drop (P : Pt j w ρ u δ ζ p) {m : Mon} (hm : dropS j m = true) :
    ‖evalMon w m‖ ≤ ρ := by
  obtain ⟨g, hg, hge⟩ := List.any_eq_true.mp hm
  exact (norm_evalMon_rec P m).trans ((mon_le_of_ge P hge).trans (P.hgen g hg))

theorem intOK_mem {p : QPoly} (hp : intOK p = true) {t : Mon × ℚ} (ht : t ∈ p) :
    ¬ 7 ∣ t.2.den :=
  of_decide_eq_true (List.all_eq_true.mp hp t ht)

theorem norm_eval_int (P : Pt j w ρ u δ ζ p) {q : QPoly} (hq : intOK q = true) :
    ‖eval w q‖ ≤ 1 :=
  UFlat.norm_eval_le_one' P.hw q fun t ht => intOK_mem hq ht

/-- The terms dropped from the partial products. -/
theorem norm_mul_drop (P : Pt j w ρ u δ ζ p) {q : QPoly} (hq : intOK q = true) :
    ∀ p' : QPoly, intOK p' = true →
      ‖eval w p' * eval w q - (p'.map fun t => eval w (keepS j (mulTerm t.1 t.2 q))).sum‖ ≤ ρ
  | [], _ => by simp [P.hρ]
  | (m, c) :: p', hp => by
    have hp' : intOK p' = true := by
      simp only [intOK, List.all_cons, Bool.and_eq_true] at hp ⊢
      exact hp.2
    have hc : ¬ 7 ∣ c.den := intOK_mem hp (List.mem_cons.mpr (Or.inl rfl))
    have ih := norm_mul_drop P hq p' hp'
    have hsplit : eval w ((mulTerm m c q).filter fun t => !dropS j t.1) +
        eval w ((mulTerm m c q).filter fun t => !!dropS j t.1) = eval w (mulTerm m c q) :=
      eval_filter_split w (fun t => !dropS j t.1) (mulTerm m c q)
    have hdrop : ‖eval w ((mulTerm m c q).filter fun t => !!dropS j t.1)‖ ≤ ρ := by
      refine Top5.norm_eval_le_of_terms P.hρ _ fun t ht => ?_
      have ht' := List.mem_filter.mp ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht'.1
      have hd : dropS j (mulMon m s.1) = true := by simpa using ht'.2
      have hs' : ¬ 7 ∣ s.2.den := intOK_mem hq hs
      show ‖algebraMap ℚ C7 (c * s.2)‖ * ‖evalMon w (mulMon m s.1)‖ ≤ ρ
      rw [map_mul, norm_mul]
      have c1 := UTop.norm_coeff_le hc
      have c2 := UTop.norm_coeff_le hs'
      have c3 := norm_drop P hd
      calc ‖algebraMap ℚ C7 c‖ * ‖algebraMap ℚ C7 s.2‖ * ‖evalMon w (mulMon m s.1)‖
          ≤ 1 * 1 * ρ :=
            mul_le_mul (mul_le_mul c1 c2 (norm_nonneg _) zero_le_one) c3 (norm_nonneg _)
              (by norm_num)
        _ = ρ := by ring
    have e : eval w ((m, c) :: p') * eval w q -
        (((m, c) :: p').map fun t => eval w (keepS j (mulTerm t.1 t.2 q))).sum =
        eval w ((mulTerm m c q).filter fun t => !!dropS j t.1) +
          (eval w p' * eval w q - (p'.map fun t => eval w (keepS j (mulTerm t.1 t.2 q))).sum) := by
      have hs : (((m, c) :: p').map fun t => eval w (keepS j (mulTerm t.1 t.2 q))).sum =
          eval w (keepS j (mulTerm m c q)) +
            (p'.map fun t => eval w (keepS j (mulTerm t.1 t.2 q))).sum := by
        rw [List.map_cons, List.sum_cons]
      have em := eval_mulTerm w m c q
      have hk : keepS j (mulTerm m c q) = (mulTerm m c q).filter fun t => !dropS j t.1 := rfl
      rw [hs, eval_cons, hk]
      linear_combination -em - hsplit
    rw [e]
    exact FlatExtra.nle_add hdrop ih

theorem eval_tmul (P : Pt j w ρ u δ ζ p) (p' q : QPoly) :
    eval w (tmul j p' q) = (p'.map fun t => eval w (keepS j (mulTerm t.1 t.2 q))).sum := by
  rw [tmul, eval_cancelS w P.hh, TData.eval_bsum, List.map_map]
  rfl

/-! ## Approximations -/

/-- `x` is approximated by the flagged polynomial `P` within `ρ`. -/
def Ap (w : ℕ → C7) (ρ : ℝ) (x : C7) (A : QPoly × Bool) : Prop :=
  A.2 = true → ‖x - eval w A.1‖ ≤ ρ ∧ intOK A.1 = true ∧ ‖x‖ ≤ 1

theorem ap_exact (P : Pt j w ρ u δ ζ p) (q : QPoly) : Ap w ρ (eval w q) (q, intOK q) := by
  intro h
  refine ⟨?_, h, norm_eval_int P h⟩
  show ‖eval w q - eval w q‖ ≤ ρ
  rw [sub_self, norm_zero]
  exact P.hρ

theorem ap_false (x : C7) (q : QPoly) : Ap w ρ x (q, false) := fun h => absurd h (by simp)

/-- **The truncated product.** -/
theorem ap_tmulF (P : Pt j w ρ u δ ζ p) {x y : C7} {A B : QPoly × Bool} (hA : Ap w ρ x A)
    (hB : Ap w ρ y B) : Ap w ρ (x * y) (tmulF j A B) := by
  intro hf
  have hf' : A.2 = true ∧ B.2 = true ∧ intOK (tmul j A.1 B.1) = true := by
    simp only [tmulF, Bool.and_eq_true] at hf
    exact ⟨hf.1.1, hf.1.2, hf.2⟩
  obtain ⟨e1, i1, n1⟩ := hA hf'.1
  obtain ⟨e2, i2, n2⟩ := hB hf'.2.1
  have hQ : ‖eval w B.1‖ ≤ 1 := norm_eval_int P i2
  have hd := norm_mul_drop P i2 A.1 i1
  have ht : (tmulF j A B).1 = tmul j A.1 B.1 := rfl
  refine ⟨?_, by rw [ht]; exact hf'.2.2, ?_⟩
  · rw [ht, eval_tmul P]
    have e : x * y - (A.1.map fun t => eval w (keepS j (mulTerm t.1 t.2 B.1))).sum =
        x * (y - eval w B.1) + ((x - eval w A.1) * eval w B.1 +
          (eval w A.1 * eval w B.1 -
            (A.1.map fun t => eval w (keepS j (mulTerm t.1 t.2 B.1))).sum)) := by ring
    rw [e]
    refine FlatExtra.nle_add ?_ (FlatExtra.nle_add ?_ hd)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) n1).trans e2
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hQ).trans e1
  · rw [norm_mul]
    exact mul_le_one₀ n1 (norm_nonneg _) n2

theorem intOK_cS_one : intOK (cS 1) = true := by
  first | decide | simp [cS, const, intOK]

/-- **Truncated powers.** -/
theorem ap_tpow (P : Pt j w ρ u δ ζ p) (b : QPoly) :
    ∀ k, Ap w ρ (eval w b ^ k) (tpow j b k)
  | 0 => by
    intro _
    have e : eval w (cS 1) = 1 := by rw [cS, eval_const, map_one]
    refine ⟨?_, intOK_cS_one, ?_⟩
    · show ‖eval w b ^ 0 - eval w (cS 1)‖ ≤ ρ
      rw [e, pow_zero, sub_self, norm_zero]
      exact P.hρ
    · simp
  | k + 1 => by
    rw [pow_succ]
    exact ap_tmulF P (ap_tpow P b k) (ap_exact P b)

theorem look_tab (j : ℕ) (b : QPoly) (N k : ℕ) (hk : k ≤ N) :
    look (tabOf j b N) k = tpow j b k := by
  have h : k < N + 1 := by omega
  unfold look tabOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem look_tab_out (j : ℕ) (b : QPoly) (N k : ℕ) (hk : N < k) :
    look (tabOf j b N) k = ([], false) := by
  unfold look tabOf
  apply List.getD_eq_default
  simp only [List.length_map, List.length_range]
  omega

/-- **The table of powers.** -/
theorem ap_look (P : Pt j w ρ u δ ζ p) (b : QPoly) (N k : ℕ) :
    Ap w ρ (eval w b ^ k) (look (tabOf j b N) k) := by
  by_cases hk : k ≤ N
  · rw [look_tab j b N k hk]
    exact ap_tpow P b k
  · rw [look_tab_out j b N k (by omega)]
    exact ap_false _ _

theorem tables_get (j : ℕ) (q : QPoly) {i : ℕ} (hi : i < 30) :
    (tablesS j q).getD i [] = tabOf j (baseS i) (maxExp i q) := by
  unfold tablesS
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem varsS_lt : ∀ i ∈ varsS, i < 30 := by decide

/-- One step of the fold of `termT`. -/
abbrev stepS (j : ℕ) (T : List (List (QPoly × Bool))) (m : Mon) (acc : QPoly × Bool) (i : ℕ) :
    QPoly × Bool :=
  if m.getD i 0 = 0 then acc else tmulF j acc (look (T.getD i []) (m.getD i 0))

/-- The fold over the substituted variables. -/
theorem ap_fold (P : Pt j w ρ u δ ζ p) (q : QPoly) (m : Mon) :
    ∀ (L : List ℕ), (∀ i ∈ L, i < 30) → ∀ (x : C7) (A : QPoly × Bool), Ap w ρ x A →
      Ap w ρ (x * (L.map fun i => eval w (baseS i) ^ m.getD i 0).prod)
        (L.foldl (stepS j (tablesS j q) m) A)
  | [], _, x, A, hA => by simpa using hA
  | i :: L, hL, x, A, hA => by
    have hi : i < 30 := hL i (List.mem_cons.mpr (Or.inl rfl))
    have hL' : ∀ k ∈ L, k < 30 := fun k hk => hL k (List.mem_cons_of_mem _ hk)
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    by_cases h0 : m.getD i 0 = 0
    · have es : stepS j (tablesS j q) m A i = A := by rw [stepS, if_pos h0]
      rw [es, h0, pow_zero, mul_one]
      exact ap_fold P q m L hL' x A hA
    · have es : stepS j (tablesS j q) m A i =
          tmulF j A (look ((tablesS j q).getD i []) (m.getD i 0)) := by rw [stepS, if_neg h0]
      rw [es]
      refine ap_fold P q m L hL' _ _ (ap_tmulF P hA ?_)
      rw [tables_get j q hi]
      exact ap_look P _ _ _

/-! ## One term -/

/-- The value of the start of a term. -/
theorem eval_start (t : Mon × ℚ) :
    eval w (smul t.2 (mul (pow nvS sh (3 * j)) (mul (pow nvS sV (t.1.getD 7 0))
      (pow nvS sp (j + 1 - t.1.getD 6 0 - t.1.getD 7 0))))) =
      algebraMap ℚ C7 t.2 * (w 33 ^ (3 * j) * (w 37 ^ t.1.getD 7 0 *
        w 38 ^ (j + 1 - t.1.getD 6 0 - t.1.getD 7 0))) := by
  rw [eval_smul, eval_mul, eval_mul, eval_pow, eval_pow, eval_pow, sh, sV, sp, xS, xS, xS,
    eval_var, eval_var, eval_var]

set_option maxHeartbeats 1000000 in
/-- **One term of the universal `Ψⱼ`, truncated.** -/
theorem ap_termT (P : Pt j w ρ u δ ζ p) (q : QPoly) (t : Mon × ℚ) :
    Ap w ρ (algebraMap ℚ C7 t.2 * (w 33 ^ (3 * j) * (w 37 ^ t.1.getD 7 0 *
        w 38 ^ (j + 1 - t.1.getD 6 0 - t.1.getD 7 0))) * eval w sb ^ (j + 1 - t.1.getD 6 0) *
        eval w sU ^ t.1.getD 6 0 * (varsS.map fun i => eval w (baseS i) ^ t.1.getD i 0).prod)
      (termT j (tablesS j q) (tabOf j sb (j + 1)) (tabOf j sU (j + 1)) t) := by
  have h0 := ap_exact P (smul t.2 (mul (pow nvS sh (3 * j)) (mul (pow nvS sV (t.1.getD 7 0))
      (pow nvS sp (j + 1 - t.1.getD 6 0 - t.1.getD 7 0)))))
  rw [eval_start] at h0
  have h1 := ap_tmulF P h0 (ap_look P sb (j + 1) (j + 1 - t.1.getD 6 0))
  have h2 := ap_tmulF P h1 (ap_look P sU (j + 1) (t.1.getD 6 0))
  have e : termT j (tablesS j q) (tabOf j sb (j + 1)) (tabOf j sU (j + 1)) t =
      List.foldl (stepS j (tablesS j q) t.1)
        (tmulF j (tmulF j (smul t.2 (mul (pow nvS sh (3 * j)) (mul (pow nvS sV (t.1.getD 7 0))
          (pow nvS sp (j + 1 - t.1.getD 6 0 - t.1.getD 7 0)))), intOK (smul t.2
            (mul (pow nvS sh (3 * j)) (mul (pow nvS sV (t.1.getD 7 0))
              (pow nvS sp (j + 1 - t.1.getD 6 0 - t.1.getD 7 0))))))
          (look (tabOf j sb (j + 1)) (j + 1 - t.1.getD 6 0)))
          (look (tabOf j sU (j + 1)) (t.1.getD 6 0))) varsS := by
    unfold termT
    rfl
  rw [e]
  exact ap_fold P q t.1 varsS varsS_lt _ _ h2

/-! ## The values of the substituted variables -/

section Chart

variable {a b d B C X Y : C7}

theorem eval_evalPQS (v : ℕ → C7) (k : ℕ) (q : QPoly) :
    eval v (evalPQ nvS k q) = evalP k (eval v q) := by
  rw [evalPQ, eval_hornerQ, evalP_eq_hornerVal]

theorem eval_sb : eval w sb = 1 + w 31 := by
  rw [sb, eval_add, cS, eval_const, map_one, sbp, xS, eval_var]

theorem eval_sU : eval w sU = w 36 + w 33 * w 37 := by
  rw [sU, eval_add, eval_mul, sZ, sh, sV, xS, xS, xS, eval_var, eval_var, eval_var]

theorem eval_sS11 : eval w sS11 = ((1 + w 31) * (1 + w 31) + w 35) * w 34 := by
  rw [sS11, eval_mul, eval_add, eval_mul, eval_sb, sD, shi, xS, xS, eval_var, eval_var]

theorem eval_sX : eval w sX = w 33 - w 30 := by
  rw [sX, eval_sub, sh, sa, xS, xS, eval_var, eval_var]

theorem eval_sY : eval w sY = ((1 + w 31) * (1 + w 31) + w 35) * w 34 - w 32 := by
  rw [sY, eval_sub, eval_sS11, sd, xS, eval_var]

/-- The chart at the point `w`. -/
structure Chart (w : ℕ → C7) (a b d B C X Y : C7) : Prop where
  ha : w 30 = a
  hb : w 31 = b - 1
  hd : w 32 = d
  hξ : w 39 = X
  hη : w 40 = Y
  hX : X = w 33 - a
  hY : Y = (b ^ 2 + w 35) * w 34 - d
  hD : hessDet a b d X Y = w 35
  hB : B * (b * w 38) = w 36 + w 33 * w 37
  hC : C * w 38 = w 37

theorem chart_base (H : Chart w a b d B C X Y) {i : ℕ} (hi : i ∈ varsS) :
    eval w (baseS i) = Top5.uval5 a b d B C X Y i := by
  have hi' : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ (8 ≤ i ∧ i ≤ 18) ∨ (19 ≤ i ∧ i ≤ 29) := by
    simp only [varsS, List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil,
      or_false] at hi
    omega
  have hX' : a + X = w 33 := by rw [H.hX]; ring
  rcases hi' with rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : baseS 2 = sD := rfl
    rw [e, Top5.uv2, H.hD, sD, xS, eval_var]
  · have e : baseS 3 = add sEta sd := rfl
    rw [e, eval_add, sEta, sd, xS, xS, eval_var, eval_var, H.hη, H.hd, Top5.uv3]
    ring
  · have e : baseS 4 = neg sb := rfl
    rw [e, eval_neg, eval_sb, H.hb, Top5.uv4]
    ring
  · have e : baseS 5 = sh := rfl
    rw [e, sh, xS, eval_var, Top5.uv5]
    exact hX'.symm
  · have e : baseS i = evalPQ nvS (i - 8) sXi := by
      simp only [baseS, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
        if_neg (show i ≠ 4 by omega), if_neg (show i ≠ 5 by omega), if_pos (And.intro h1 h2)]
    rw [e, eval_evalPQS, sXi, xS, eval_var, H.hξ, Top5.uv_P a b d B C X Y h1 h2]
  · have e : baseS i = evalPQ nvS (i - 19) sEta := by
      simp only [baseS, if_neg (show i ≠ 2 by omega), if_neg (show i ≠ 3 by omega),
        if_neg (show i ≠ 4 by omega), if_neg (show i ≠ 5 by omega),
        if_neg (show ¬ (8 ≤ i ∧ i ≤ 18) by omega), if_pos (And.intro h1 h2)]
    rw [e, eval_evalPQS, sEta, xS, eval_var, H.hη, Top5.uv_Q a b d B C X Y h1 h2]

/-- The variables of a universal monomial. -/
def allL : List ℕ := [0, 1, 6, 7] ++ varsS

theorem allL_nodup : allL.Nodup := by decide

theorem allL_cover : ∀ k < 30, k ∈ allL := by decide

/-- **The value of one term.** -/
theorem term_value (H : Chart w a b d B C X Y) (t : Mon × ℚ) (hlen : t.1.length ≤ 30)
    (h0 : t.1.getD 0 0 = 0) (h1 : t.1.getD 1 0 = 0) (hsd : t.1.getD 6 0 + t.1.getD 7 0 ≤ j + 1) :
    w 38 ^ (j + 1) * b ^ (j + 1) * w 33 ^ (3 * j) *
        (algebraMap ℚ C7 t.2 * evalMon (Top5.uval5 a b d B C X Y) t.1) =
      algebraMap ℚ C7 t.2 * (w 33 ^ (3 * j) * (w 37 ^ t.1.getD 7 0 *
        w 38 ^ (j + 1 - t.1.getD 6 0 - t.1.getD 7 0))) * eval w sb ^ (j + 1 - t.1.getD 6 0) *
        eval w sU ^ t.1.getD 6 0 * (varsS.map fun i => eval w (baseS i) ^ t.1.getD i 0).prod := by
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
  have hvars : (varsS.map fun i => eval w (baseS i) ^ m.getD i 0) =
      varsS.map fun i => Top5.uval5 a b d B C X Y i ^ m.getD i 0 :=
    List.map_congr_left fun i hi => by rw [chart_base H hi]
  have hp : (allL.map fun i => Top5.uval5 a b d B C X Y i ^ m.getD i 0).prod =
      B ^ m.getD 6 0 * C ^ m.getD 7 0 *
        (varsS.map fun i => Top5.uval5 a b d B C X Y i ^ m.getD i 0).prod := by
    rw [allL, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h0, h1, pow_zero]
    rw [Top5.uv6, Top5.uv7]
    ring
  rw [hm, hz, mul_one, hp, hvars, eval_sb, eval_sU, H.hb]
  obtain ⟨r, hr⟩ : ∃ r, r = j + 1 - m.getD 6 0 - m.getD 7 0 := ⟨_, rfl⟩
  have er1 : j + 1 - m.getD 6 0 = r + m.getD 7 0 := by omega
  have er2 : j + 1 = r + m.getD 6 0 + m.getD 7 0 := by omega
  rw [← hr, er1, er2]
  have hB := H.hB
  have hC := H.hC
  rw [← hB, ← hC]
  ring

end Chart

/-! ## The sum -/

theorem approx_sum (P : Pt j w ρ u δ ζ p) (f : Mon × ℚ → C7) (g : Mon × ℚ → QPoly × Bool) :
    ∀ L : List (Mon × ℚ), (∀ t ∈ L, Ap w ρ (f t) (g t)) → (L.map g).all Prod.snd = true →
      ‖(L.map f).sum - (L.map fun t => eval w (g t).1).sum‖ ≤ ρ
  | [], _, _ => by simp [P.hρ]
  | t :: L, hap, hall => by
    have hall' : (g t).2 = true ∧ (L.map g).all Prod.snd = true := by
      simpa [List.map_cons, List.all_cons] using hall
    have ht := (hap t (List.mem_cons.mpr (Or.inl rfl))) hall'.1
    have ih := approx_sum P f g L (fun s hs => hap s (List.mem_cons_of_mem _ hs)) hall'.2
    have e : ((t :: L).map f).sum - ((t :: L).map fun t => eval w (g t).1).sum =
        (f t - eval w (g t).1) + ((L.map f).sum - (L.map fun t => eval w (g t).1).sum) := by
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      ring
    rw [e]
    exact FlatExtra.nle_add ht.1 ih

/-- The approximated values are integral, so their sum is too. -/
theorem norm_sum_ap (f : Mon × ℚ → C7) (g : Mon × ℚ → QPoly × Bool) :
    ∀ L : List (Mon × ℚ), (∀ t ∈ L, Ap w ρ (f t) (g t)) → (L.map g).all Prod.snd = true →
      ‖(L.map f).sum‖ ≤ 1
  | [], _, _ => by simp
  | t :: L, hap, hall => by
    have hall' : (g t).2 = true ∧ (L.map g).all Prod.snd = true := by
      simpa [List.map_cons, List.all_cons] using hall
    have ht := (hap t (List.mem_cons.mpr (Or.inl rfl))) hall'.1
    have ih := norm_sum_ap f g L (fun s hs => hap s (List.mem_cons_of_mem _ hs)) hall'.2
    rw [List.map_cons, List.sum_cons]
    exact FlatExtra.nle_add ht.2.2 ih

/-- **Stage one approximates `π^{j+1} b^{j+1} h^{3j} Ψⱼ` within `ρ`.** -/
theorem approx_TS1 (P : Pt j w ρ u δ ζ p) {a b d B C X Y : C7} (H : Chart w a b d B C X Y)
    (hD : hessDet a b d X Y ≠ 0) (hj : j ∈ [1, 2, 3, 4])
    (hchk : psiChk j (get Wt22.psi4s j) = true) :
    Ap w ρ (w 38 ^ (j + 1) * b ^ (j + 1) * w 33 ^ (3 * j) * Psi a b d B C X Y j) (TS1 j) := by
  intro hflag
  simp only [TS1, Bool.and_eq_true] at hflag
  have hpsi := Wt22.eval_psi4 (B := B) (C := C) hD hj
  simp only [psiChk, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨_, hterms⟩ := hchk
  have hv : ∀ t ∈ get Wt22.psi4s j,
      w 38 ^ (j + 1) * b ^ (j + 1) * w 33 ^ (3 * j) *
          (algebraMap ℚ C7 t.2 * evalMon (Top5.uval5 a b d B C X Y) t.1) =
        algebraMap ℚ C7 t.2 * (w 33 ^ (3 * j) * (w 37 ^ t.1.getD 7 0 *
          w 38 ^ (j + 1 - t.1.getD 6 0 - t.1.getD 7 0))) * eval w sb ^ (j + 1 - t.1.getD 6 0) *
          eval w sU ^ t.1.getD 6 0 *
            (varsS.map fun i => eval w (baseS i) ^ t.1.getD i 0).prod := by
    intro t ht
    have h := hterms t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact term_value H t h.1.1.1 h.1.1.2 h.1.2 h.2
  have e1 : w 38 ^ (j + 1) * b ^ (j + 1) * w 33 ^ (3 * j) * Psi a b d B C X Y j =
      ((get Wt22.psi4s j).map fun t => algebraMap ℚ C7 t.2 * (w 33 ^ (3 * j) *
        (w 37 ^ t.1.getD 7 0 * w 38 ^ (j + 1 - t.1.getD 6 0 - t.1.getD 7 0))) *
          eval w sb ^ (j + 1 - t.1.getD 6 0) * eval w sU ^ t.1.getD 6 0 *
            (varsS.map fun i => eval w (baseS i) ^ t.1.getD i 0).prod).sum := by
    rw [← hpsi, eval_eq_sum (Top5.uval5 a b d B C X Y) (get Wt22.psi4s j),
      ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left hv
  have e2 : eval w (TS1 j).1 = ((get Wt22.psi4s j).map fun t =>
      eval w (termT j (tablesS j (get Wt22.psi4s j)) (tabOf j sb (j + 1))
        (tabOf j sU (j + 1)) t).1).sum := by
    show eval w (TData.bsum 30 (((get Wt22.psi4s j).map (termT j (tablesS j (get Wt22.psi4s j))
      (tabOf j sb (j + 1)) (tabOf j sU (j + 1)))).map Prod.fst)) = _
    rw [TData.eval_bsum, List.map_map, List.map_map]
    rfl
  refine ⟨?_, hflag.2, ?_⟩
  · rw [e1, e2]
    exact approx_sum P _ (termT j (tablesS j (get Wt22.psi4s j)) (tabOf j sb (j + 1))
      (tabOf j sU (j + 1))) (get Wt22.psi4s j)
      (fun t _ => ap_termT P (get Wt22.psi4s j) t) hflag.1
  · rw [e1]
    exact norm_sum_ap _ (termT j (tablesS j (get Wt22.psi4s j)) (tabOf j sb (j + 1))
      (tabOf j sU (j + 1))) (get Wt22.psi4s j)
      (fun t _ => ap_termT P (get Wt22.psi4s j) t) hflag.1

/-! ## Stage two -/

/-- **Truncated Horner.** -/
theorem ap_hornT (P : Pt j w ρ u δ ζ p) (s : QPoly) :
    ∀ gs : List QPoly, Ap w ρ (TData.hval (eval w s) (gs.map (eval w))) (hornT j s gs)
  | [] => by
    intro _
    refine ⟨?_, rfl, ?_⟩
    · show ‖TData.hval (eval w s) [] - eval w []‖ ≤ ρ
      rw [TData.hval, eval_nil, sub_zero, norm_zero]
      exact P.hρ
    · show ‖TData.hval (eval w s) []‖ ≤ 1
      rw [TData.hval, norm_zero]
      exact zero_le_one
  | g :: gs => by
    intro hf
    have hr := ap_tmulF P (ap_hornT P s gs) (ap_exact P s)
    have hf' : (tmulF j (hornT j s gs) (s, intOK s)).2 = true ∧ intOK g = true ∧
        intOK (add g (tmulF j (hornT j s gs) (s, intOK s)).1) = true := by
      simp only [hornT, Bool.and_eq_true] at hf
      exact ⟨hf.1.1, hf.1.2, hf.2⟩
    obtain ⟨e1, -, n1⟩ := hr hf'.1
    have ng := norm_eval_int P hf'.2.1
    have ht : (hornT j s (g :: gs)).1 = add g (tmulF j (hornT j s gs) (s, intOK s)).1 := rfl
    have hv : TData.hval (eval w s) ((g :: gs).map (eval w)) =
        eval w g + TData.hval (eval w s) (gs.map (eval w)) * eval w s := by
      rw [List.map_cons, TData.hval]
      ring
    refine ⟨?_, by rw [ht]; exact hf'.2.2, ?_⟩
    · rw [hv, ht, eval_add]
      have e : eval w g + TData.hval (eval w s) (gs.map (eval w)) * eval w s -
          (eval w g + eval w (tmulF j (hornT j s gs) (s, intOK s)).1) =
            TData.hval (eval w s) (gs.map (eval w)) * eval w s -
              eval w (tmulF j (hornT j s gs) (s, intOK s)).1 := by ring
      rw [e]
      exact e1
    · rw [hv]
      exact FlatExtra.nle_add ng n1

/-- **Truncated substitution.** If `wᵢ` is the value of `s`, substituting `s` for the variable `i`
keeps the approximation. -/
theorem ap_hornS (P : Pt j w ρ u δ ζ p) {x : C7} {A : QPoly × Bool} (hA : Ap w ρ x A) (i : ℕ)
    (s : QPoly) (hs : w i = eval w s) : Ap w ρ x (hornS j i s A) := by
  intro hf
  have hf' : A.2 = true ∧ (hornT j s ((List.range (maxExp i A.1 + 1)).map fun k =>
      groupAt i k A.1)).2 = true := by
    simp only [hornS, Bool.and_eq_true] at hf
    exact hf
  obtain ⟨e1, -, n1⟩ := hA hf'.1
  obtain ⟨e2, i2, -⟩ := ap_hornT P s ((List.range (maxExp i A.1 + 1)).map fun k =>
    groupAt i k A.1) hf'.2
  have hval : TData.hval (eval w s) (((List.range (maxExp i A.1 + 1)).map fun k =>
      groupAt i k A.1).map (eval w)) = eval w A.1 := by
    rw [List.map_map]
    have h := Trunc22.hval_groups w i (eval w s) A.1 (maxExp i A.1 + 1) (Nat.lt_succ_self _)
    have hu : Function.update w i (eval w s) = w := by
      rw [← hs]
      exact Function.update_eq_self i w
    rw [hu] at h
    exact h
  rw [hval] at e2
  have ht : (hornS j i s A).1 = (hornT j s ((List.range (maxExp i A.1 + 1)).map fun k =>
      groupAt i k A.1)).1 := rfl
  refine ⟨?_, by rw [ht]; exact i2, n1⟩
  rw [ht]
  have e : x - eval w (hornT j s ((List.range (maxExp i A.1 + 1)).map fun k =>
      groupAt i k A.1)).1 = (x - eval w A.1) + (eval w A.1 - eval w (hornT j s
        ((List.range (maxExp i A.1 + 1)).map fun k => groupAt i k A.1)).1) := by ring
  rw [e]
  exact FlatExtra.nle_add e1 e2

/-- **The truncated `Pⱼ` approximates `π^{j+1} b^{j+1} h^{3j} Ψⱼ` within `ρ`.** -/
theorem approx_TS (P : Pt j w ρ u δ ζ p) {a b d B C X Y : C7} (H : Chart w a b d B C X Y)
    (hD : hessDet a b d X Y ≠ 0) (hj : j ∈ [1, 2, 3, 4])
    (hchk : psiChk j (get Wt22.psi4s j) = true) (hflag : (TS j).2 = true) :
    ‖w 38 ^ (j + 1) * b ^ (j + 1) * w 33 ^ (3 * j) * Psi a b d B C X Y j -
      eval w (TS j).1‖ ≤ ρ := by
  have A1 := approx_TS1 P H hD hj hchk
  have hη : w 40 = eval w sY := by
    rw [eval_sY, H.hη, H.hY, H.hb, H.hd]
    ring
  have hξ : w 39 = eval w sX := by
    rw [eval_sX, H.hξ, H.hX, H.ha]
  have A2 := ap_hornS P A1 40 sY hη
  have A3 := ap_hornS P A2 39 sX hξ
  exact (A3 hflag).1

end NahmDR.Soft24
