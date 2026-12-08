import NahmDR.Uch24Data
import NahmDR.Con24

/-!
# The determinant-unit chart of the integral zero-cubic rows

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 17 and 20.2.
For the matrix `(a, 1 + β; 1 + β, d)` with `‖a‖, ‖β‖, ‖d‖ ≤ ε ≤ 1`, integral shifts `B, C`, a unit
`h = a + X` and an integral determinant `D = hessDet ≠ 0`:

  `‖h^{3j} Ψⱼ − ucSum j (h, 1/h, a, β, d, B, C, D)‖ ≤ ε²`   (`u_chart`, `j = 1, …, 4`).

Proof: `h^{3j} Ψⱼ = Σ_{m ≤ 3j} D^m q^{e_m} K̃ⱼₘ` (`Cusp24.eval_grp`, the parts of degree `> 3j` in
`D, U, V` are empty); `‖q‖ ≤ ε`, so the parts `m < j` (`e_m ≥ 2`) and the terms with `Q²` are
`O(ε²)`; for `m ≥ j` the truncated substitution gives the first-order part up to `ε²`
(`Con24.toKT_tr`).

At the centres (`u_rank`): if `a, β, d, B − B₀, C − C₀` are `t` times integral `ηₐ, …, η_C` with
`‖t‖ < 1`, `t ≠ 0`, and `Ψⱼ = 0` (`j = 2, 4`), then the linear literal `sGjc` at `η` is small.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.Cusp24

namespace NahmDR.Con24

namespace UC

/-! ## The accumulated sum -/

theorem ucAcc_eval {R : Type*} [Field R] [CharZero R] (v : ℕ → R) (j : ℕ) (p : QPoly) :
    ∀ M : ℕ, eval v (ucAcc j p M).1 = ∑ m ∈ Finset.range M,
      (if m < j then 0 else v 18 ^ m * eval v (toKT 1 (keepQ (preK j m p))).1)
  | 0 => by simp [ucAcc]
  | M + 1 => by
    rw [Finset.sum_range_succ, ← ucAcc_eval v j p M]
    by_cases hM : M < j
    · simp only [ucAcc, if_pos hM, add_zero]
    · simp only [ucAcc, if_neg hM, eval_add, eval_mul, eval_pow, zdel, eval_xC']

theorem ucAcc_ok (j : ℕ) (p : QPoly) : ∀ M : ℕ, (ucAcc j p M).2 = true → ∀ m < M,
    preOK j m p = true ∧ intOK (preK j m p) = true ∧
      (j ≤ m → (toKT 1 (keepQ (preK j m p))).2 = true ∧
        Norm22.varsOK varsH (toKT 1 (keepQ (preK j m p))).1 = true)
  | 0, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | M + 1, h, m, hm => by
    by_cases hMj : M < j
    · have h' : ((ucAcc j p M).2 && (preOK j M p && intOK (preK j M p))) = true := by
        simpa only [ucAcc, if_pos hMj] using h
      simp only [Bool.and_eq_true] at h'
      obtain ⟨hS, hpre, hint⟩ := h'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · exact ucAcc_ok j p M hS m hlt
      · subst heq
        exact ⟨hpre, hint, fun hjm => absurd hjm (by omega)⟩
    · have h' : (((ucAcc j p M).2 && (preOK j M p && intOK (preK j M p))) &&
          ((toKT 1 (keepQ (preK j M p))).2 &&
            Norm22.varsOK varsH (toKT 1 (keepQ (preK j M p))).1)) = true := by
        simpa only [ucAcc, if_neg hMj] using h
      simp only [Bool.and_eq_true] at h'
      obtain ⟨⟨hS, hpre, hint⟩, hfl, hvars⟩ := h'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · exact ucAcc_ok j p M hS m hlt
      · subst heq
        exact ⟨hpre, hint, fun _ => ⟨hfl, hvars⟩⟩

/-! ## The checks -/

/-- The literal of `j`. -/
def sUof : ℕ → String
  | 1 => sU1
  | 2 => sU2
  | 3 => sU3
  | _ => sU4

/-- The centres of `j`. -/
def csOf : ℕ → List (ℕ × ℕ × String)
  | 2 => [(0, 0, sG2a), (0, 1, sG2b), (1, 0, sG2c)]
  | 4 => [(0, 0, sG4a), (0, 1, sG4b), (1, 0, sG4c)]
  | _ => []

theorem ucOne_ok {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) : ucOne j (sUof j) (csOf j) = true := by
  have h := ucChk_ok
  unfold ucChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simpa using hj
  rcases hj' with rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem ucOne_facts {j : ℕ} {s : String} {cs : List (ℕ × ℕ × String)}
    (h : ucOne j s cs = true) :
    intOK (Wt22.chartN j) = true ∧ restD (3 * j + 1) (Wt22.chartN j) = [] ∧
      (ucAcc j (Wt22.chartN j) (3 * j + 1)).2 = true ∧ intOK (ucSum j) = true ∧
      smallOK (normalize (sub (padC (ucSum j)) (padC (ofNest2 (parseN2 s))))) = true ∧
      ∀ c ∈ cs, cenOK (ucSum j) c.1 c.2.1 c.2.2 = true := by
  unfold ucOne at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## Norms -/

theorem nsm {x y : C7} {ε : ℝ} (hx : ‖x‖ ≤ ε) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ ε := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ ε * 1 := mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg x).trans hx)
    _ = ε := mul_one ε

/-- The cubic `q` is small. -/
theorem norm_q_small {h a β d : C7} {ε : ℝ} (ih : ‖h‖ ≤ 1) (na : ‖a‖ ≤ ε) (nβ : ‖β‖ ≤ ε)
    (nd : ‖d‖ ≤ ε) (hε1 : ε ≤ 1) :
    ‖d * (d - 1) * h ^ 3 - (1 + β) * (1 + β) * (β + 2 * d) * h ^ 2 +
      (1 + β) ^ 3 * (2 * a + β) * h - (1 + β) ^ 3 * (a * (a - 1))‖ ≤ ε := by
  have ia : ‖a‖ ≤ 1 := na.trans hε1
  have iβ : ‖β‖ ≤ 1 := nβ.trans hε1
  have id' : ‖d‖ ≤ 1 := nd.trans hε1
  have nb : ‖1 + β‖ ≤ 1 := FlatExtra.nle_add n_one iβ
  have n2d : ‖2 * d‖ ≤ ε := by
    rw [mul_comm]
    exact nsm nd n_two
  have n2a : ‖2 * a‖ ≤ ε := by
    rw [mul_comm]
    exact nsm na n_two
  have t1 : ‖d * (d - 1) * h ^ 3‖ ≤ ε := by
    rw [mul_assoc]
    exact nsm nd (nmul (nsub id' n_one) (npow ih 3))
  have t2 : ‖(1 + β) * (1 + β) * (β + 2 * d) * h ^ 2‖ ≤ ε := by
    have e : (1 + β) * (1 + β) * (β + 2 * d) * h ^ 2 =
        (β + 2 * d) * ((1 + β) * (1 + β) * h ^ 2) := by ring
    rw [e]
    exact nsm (FlatExtra.nle_add nβ n2d) (nmul (nmul nb nb) (npow ih 2))
  have t3 : ‖(1 + β) ^ 3 * (2 * a + β) * h‖ ≤ ε := by
    have e : (1 + β) ^ 3 * (2 * a + β) * h = (2 * a + β) * ((1 + β) ^ 3 * h) := by ring
    rw [e]
    exact nsm (FlatExtra.nle_add n2a nβ) (nmul (npow nb 3) ih)
  have t4 : ‖(1 + β) ^ 3 * (a * (a - 1))‖ ≤ ε := by
    have e : (1 + β) ^ 3 * (a * (a - 1)) = a * ((1 + β) ^ 3 * (a - 1)) := by ring
    rw [e]
    exact nsm na (nmul (npow nb 3) (nsub ia n_one))
  exact nsub (FlatExtra.nle_add (nsub t1 t2) t3) t4

/-! ## The chart -/

/-- **The first-order expansion in the determinant-unit chart.** -/
theorem u_chart {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) {a β d B C X Y : C7} {ε : ℝ} (hε1 : ε ≤ 1)
    (na : ‖a‖ ≤ ε) (nβ : ‖β‖ ≤ ε) (nd : ‖d‖ ≤ ε) (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1)
    (hh : ‖a + X‖ = 1) (nD : ‖hessDet a (1 + β) d X Y‖ ≤ 1)
    (hD0 : hessDet a (1 + β) d X Y ≠ 0) :
    ‖(a + X) ^ (3 * j) * Psi a (1 + β) d B C X Y j -
      eval (ptH (a + X) (a + X)⁻¹ a β d B C (hessDet a (1 + β) d X Y)) (ucSum j)‖ ≤ ε ^ 2 := by
  have hε0 : 0 ≤ ε := (norm_nonneg a).trans na
  obtain ⟨h, hhd⟩ : ∃ h : C7, h = a + X := ⟨_, rfl⟩
  rw [← hhd] at hh ⊢
  have h0 : h ≠ 0 := by
    intro e
    rw [e, norm_zero] at hh
    exact zero_ne_one hh
  obtain ⟨hi, hhid⟩ : ∃ hi : C7, hi = h⁻¹ := ⟨_, rfl⟩
  rw [← hhid]
  have hhi : h * hi = 1 := by
    rw [hhid]
    exact mul_inv_cancel₀ h0
  have nhi : ‖hi‖ = 1 := by rw [hhid, norm_inv, hh, inv_one]
  obtain ⟨D, hDd⟩ : ∃ D : C7, D = hessDet a (1 + β) d X Y := ⟨_, rfl⟩
  rw [← hDd] at nD hD0 ⊢
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : C7, Y0 = Y - D * hi := ⟨_, rfl⟩
  obtain ⟨Qv, hQd⟩ : ∃ Qv : C7, Qv = Wt22.qW (1 + β) h X Y0 := ⟨_, rfl⟩
  have hYY : Y0 + D * hi = Y := by
    rw [hY0]
    ring
  have P : Wt22.WPt a (1 + β) d B C X Y h hi Y0 D (D * B) (D * C) Qv :=
    ⟨hhd, hhi, hDd, hD0, hYY, rfl, rfl, hQd⟩
  obtain ⟨f0, f2, f31, f32, f30, f34, f35⟩ := ptK_facts P
  have hY0b : Y0 = (1 + β) * (1 + β) * hi - d := by
    have gg := f32
    rw [pk32, eval_sY0, pk4, pk26, pk5] at gg
    rw [gg]
    ring
  have hQ : Qv = d * (d - 1) * h ^ 3 - (1 + β) * (1 + β) * (β + 2 * d) * h ^ 2 +
      (1 + β) ^ 3 * (2 * a + β) * h - (1 + β) ^ 3 * (a * (a - 1)) := by
    have gg := f2
    rw [pk2, eval_qP, pk5, pk0, pk4, pk3] at gg
    rw [gg]
    ring
  have ih : ‖h‖ ≤ 1 := hh.le
  have ia : ‖a‖ ≤ 1 := na.trans hε1
  have iβ : ‖β‖ ≤ 1 := nβ.trans hε1
  have id' : ‖d‖ ≤ 1 := nd.trans hε1
  have nb : ‖1 + β‖ ≤ 1 := FlatExtra.nle_add n_one iβ
  have nX : ‖X‖ ≤ 1 := by
    have e : X = h - a := by
      rw [hhd]
      ring
    rw [e]
    exact nsub ih ia
  have nβ' : ‖1 + β - 1‖ ≤ 1 := nsub nb n_one
  have nY0 : ‖Y0‖ ≤ 1 := by
    rw [hY0b]
    exact nsub (nmul (nmul nb nb) nhi.le) id'
  have nQ : ‖Qv‖ ≤ ε := by
    rw [hQ]
    exact norm_q_small ih na nβ nd hε1
  have nQ1 : ‖Qv‖ ≤ 1 := nQ.trans hε1
  have hwK : ∀ i, ‖ptK h hi Qv a (1 + β) d B C X Y0 D i‖ ≤ 1 :=
    ptK_le ih nQ1 ia nβ' id' iB iC nhi.le nb nX nY0 nD (nmul nD iB) (nmul nD iC)
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7, w = ptK h hi Qv a (1 + β) d B C X Y0 D := ⟨_, rfl⟩
  rw [← hw] at f0 f2 f31 f32 f30 f34 f35 hwK
  have g3 : ‖w 3‖ ≤ ε := by
    rw [hw, pk3]
    exact na
  have g4 : ‖w 4‖ ≤ ε := by
    rw [hw, pk4, add_sub_cancel_left]
    exact nβ
  have g5 : ‖w 5‖ ≤ ε := by
    rw [hw, pk5]
    exact nd
  have g2 : ‖w 2‖ ≤ ε := by
    rw [hw, pk2]
    exact nQ
  have w33 : w 33 = D := by rw [hw, pk33]
  -- the checks
  obtain ⟨hint, hrest, hacc, -, -, -⟩ := ucOne_facts (ucOne_ok hj)
  -- the point of `ucSum`
  obtain ⟨v, hv⟩ : ∃ v : ℕ → C7, v = ptH h hi a β d B C D := ⟨_, rfl⟩
  rw [← hv]
  have v18 : v 18 = D := by rw [hv, ph18]
  have hU : eval v (ucSum j) = ∑ m ∈ Finset.range (3 * j + 1),
      (if m < j then 0 else D ^ m * eval v (toKT 1 (keepQ (preK j m (Wt22.chartN j)))).1) := by
    rw [ucSum, ucAcc_eval, v18]
  -- the parts
  have hterm : ∀ m < 3 * j + 1, ‖eval w (grpD m (Wt22.chartN j)) -
      (if m < j then 0 else D ^ m * eval v (toKT 1 (keepQ (preK j m (Wt22.chartN j)))).1)‖ ≤
        ε ^ 2 := by
    intro m hm
    obtain ⟨hpre, hik, hhi'⟩ := ucAcc_ok j (Wt22.chartN j) (3 * j + 1) hacc m hm
    have g := eval_grp w f0 f2 f31 f32 f30 f34 f35 j m (Wt22.chartN j) hpre
    have ek : eval w (kTil j m (Wt22.chartN j)) = eval w (preK j m (Wt22.chartN j)) :=
      eval_toK w f0 f2 f31 f32 f30 _
    have nK : ‖eval w (preK j m (Wt22.chartN j))‖ ≤ 1 := int_le hwK hik
    have nDm : ‖D ^ m‖ ≤ 1 := npow nD m
    by_cases hmj : m < j
    · rw [if_pos hmj, sub_zero, g, ek, w33]
      have hq2 : 2 ≤ qExp j m := by
        unfold qExp
        omega
      have h2 : ‖w 2 ^ qExp j m‖ ≤ ε ^ 2 := by
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) g2 _).trans
          (pow_le_pow_of_le_one hε0 hε1 hq2)
      rw [norm_mul, norm_mul]
      calc ‖D ^ m‖ * (‖w 2 ^ qExp j m‖ * ‖eval w (preK j m (Wt22.chartN j))‖) ≤
          1 * (ε ^ 2 * 1) :=
            mul_le_mul nDm (mul_le_mul h2 nK (norm_nonneg _) (pow_nonneg hε0 2))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        _ = ε ^ 2 := by ring
    · rw [if_neg hmj]
      have hq0 : qExp j m = 0 := by
        unfold qExp
        omega
      rw [g, ek, w33, hq0, pow_zero, one_mul]
      obtain ⟨hfl, hvars⟩ := hhi' (by omega)
      have hsplit : eval w (preK j m (Wt22.chartN j)) =
          eval w (keepQ (preK j m (Wt22.chartN j))) +
            eval w ((preK j m (Wt22.chartN j)).filter fun t => !decide (t.1.getD 2 0 ≤ 1)) :=
        BP.eval_filter_add w (fun t => decide (t.1.getD 2 0 ≤ 1)) (preK j m (Wt22.chartN j))
      have hdrop : ‖eval w ((preK j m (Wt22.chartN j)).filter
          fun t => !decide (t.1.getD 2 0 ≤ 1))‖ ≤ ε ^ 2 := by
        refine BP.norm_eval_le (pow_nonneg hε0 2) _ fun t ht => ?_
        obtain ⟨ht1, ht2⟩ := List.mem_filter.mp ht
        have hti : ¬ 7 ∣ t.2.den := of_decide_eq_true (List.all_eq_true.mp hik t ht1)
        have hdeg : 2 ≤ t.1.getD 2 0 := by
          have hn : ¬ t.1.getD 2 0 ≤ 1 := by simpa using ht2
          omega
        have hL : ∀ k ∈ [2], ‖w k‖ ≤ ε := by
          intro k hk
          rw [List.mem_singleton] at hk
          rw [hk]
          exact g2
        have hm2 := Trunc22.norm_evalMon_le_sdeg hwK hε0 [2] (by decide) hL t.1
        have e2 : sdegL [2] t.1 = t.1.getD 2 0 := by simp [sdegL]
        rw [e2] at hm2
        exact ⟨hti, hm2.trans (pow_le_pow_of_le_one hε0 hε1 hdeg)⟩
      have hkt : ‖eval w (keepQ (preK j m (Wt22.chartN j))) -
          eval w (toKT 1 (keepQ (preK j m (Wt22.chartN j)))).1‖ ≤ ε ^ 2 :=
        toKT_tr hwK hε0 hε1 g3 g4 g5 f0 f2 f31 f32 f30 1 (keepQ (preK j m (Wt22.chartN j))) hfl
      have evv : eval w (toKT 1 (keepQ (preK j m (Wt22.chartN j)))).1 =
          eval v (toKT 1 (keepQ (preK j m (Wt22.chartN j)))).1 := by
        refine Norm22.eval_congr_vars varsH _ hvars fun k hk => ?_
        simp only [varsH, List.mem_cons, List.mem_nil_iff, or_false] at hk
        rw [hw, hv]
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ptH, ptK]
      have e : D ^ m * eval w (preK j m (Wt22.chartN j)) -
          D ^ m * eval v (toKT 1 (keepQ (preK j m (Wt22.chartN j)))).1 =
          D ^ m * ((eval w (keepQ (preK j m (Wt22.chartN j))) -
            eval w (toKT 1 (keepQ (preK j m (Wt22.chartN j)))).1) +
            eval w ((preK j m (Wt22.chartN j)).filter fun t => !decide (t.1.getD 2 0 ≤ 1))) := by
        rw [hsplit, ← evv]
        ring
      rw [e, norm_mul]
      calc ‖D ^ m‖ * ‖eval w (keepQ (preK j m (Wt22.chartN j))) -
            eval w (toKT 1 (keepQ (preK j m (Wt22.chartN j)))).1 +
            eval w ((preK j m (Wt22.chartN j)).filter fun t => !decide (t.1.getD 2 0 ≤ 1))‖ ≤
          1 * ε ^ 2 := mul_le_mul nDm (FlatExtra.nle_add hkt hdrop) (norm_nonneg _) zero_le_one
        _ = ε ^ 2 := one_mul _
  -- the sum
  have hN := eval_chartN P hj
  rw [← hw] at hN
  have hsp := eval_splitD w (Wt22.chartN j) (3 * j + 1)
  rw [hrest, eval_nil, add_zero] at hsp
  have e : h ^ (3 * j) * Psi a (1 + β) d B C X Y j - eval v (ucSum j) =
      ∑ m ∈ Finset.range (3 * j + 1), (eval w (grpD m (Wt22.chartN j)) -
        (if m < j then 0 else D ^ m * eval v (toKT 1 (keepQ (preK j m (Wt22.chartN j)))).1)) := by
    rw [← hN, hsp, hU, Finset.sum_sub_distrib]
  rw [e]
  exact nsum_le (pow_nonneg hε0 2) _ hterm

end UC

end NahmDR.Con24
