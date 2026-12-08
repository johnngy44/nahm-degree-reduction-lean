import NahmDR.Con24Data
import NahmDR.Int24Cusp

/-!
# The conic chart of the integral zero-cubic rows: the leading forms

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17. For the
matrix `(tα, 1 + tβ; 1 + tβ, tγ)` with `7`-integral `α, β, γ, B, C`, `‖t‖ ≤ 1`, a unit
`h = tα + X` and `D = tδ` with `δ` integral:

  `‖h^{3j} Ψⱼ − t^{2j} Hⱼ(h, α, β, γ, B, C, δ)‖ ≤ ‖t‖^{2j+1}`   (`conic_lead`, `j = 1, …, 4`),

where `Hⱼ = Con24Defs.hP j`. The proof: `h^{3j} Ψⱼ = Σ_m D^m q^{e_m} K̃ⱼₘ + (terms of degree
`≥ 2j + 1` in `D, U, V`)` (`eval_splitD`, `Cusp24.eval_grp`); `q = tS` with `S ≡ S₁`; the truncated
substitution gives `K̃ⱼₘ = t^{N_m} K̃ⱼₘ^{lo} + O(‖t‖^{N_m + 1})` (`toKT_tr`, `Cusp24.eval_sc`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.Cusp24

namespace NahmDR.Con24

/-! ## Sums -/

/-- A finite sum of small numbers is small. -/
theorem nsum_le {f : ℕ → C7} {r : ℝ} (hr : 0 ≤ r) :
    ∀ M : ℕ, (∀ m < M, ‖f m‖ ≤ r) → ‖∑ m ∈ Finset.range M, f m‖ ≤ r
  | 0, _ => by
    rw [Finset.sum_range_zero, norm_zero]
    exact hr
  | M + 1, h => by
    rw [Finset.sum_range_succ]
    exact FlatExtra.nle_add (nsum_le hr M fun m hm => h m (by omega)) (h M (by omega))

/-- The parts of degree `m < M` in `D, U, V` and the rest. -/
theorem eval_splitD {R : Type*} [Field R] [CharZero R] (w : ℕ → R) (p : QPoly) :
    ∀ M : ℕ, eval w p = ∑ m ∈ Finset.range M, eval w (grpD m p) + eval w (restD M p)
  | 0 => by
    rw [Finset.sum_range_zero, zero_add]
    rfl
  | M + 1 => by
    rw [Finset.sum_range_succ, eval_splitD w p M, eval_restD w M p]
    ring

/-- The value of `Σ_{m < M} δ^m S₁^{e_m} K̃ⱼₘ^{lo}`. -/
theorem eval_hSum {R : Type*} [Field R] [CharZero R] (v : ℕ → R) (j : ℕ) :
    ∀ M : ℕ, eval v (hSum j M) = ∑ m ∈ Finset.range M, eval v (hTerm j m)
  | 0 => by
    rw [Finset.sum_range_zero]
    rfl
  | M + 1 => by
    rw [Finset.sum_range_succ, ← eval_hSum v j M]
    exact eval_add v (hSum j M) (hTerm j M)

/-! ## The truncated substitution -/

/-- One step of the truncated substitution. -/
theorem step3_tr {w : ℕ → C7} {ε : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h3 : ‖w 3‖ ≤ ε) (h4 : ‖w 4‖ ≤ ε) (h5 : ‖w 5‖ ≤ ε) {x : C7} (N i : ℕ) (s : QPoly)
    (hs : w i = eval w s) (A : QPoly × Bool) (hfl : (step3 N i s A).2 = true)
    (hA : A.2 = true → ‖x - eval w A.1‖ ≤ ε ^ (N + 1)) :
    ‖x - eval w (step3 N i s A).1‖ ≤ ε ^ (N + 1) := by
  have hfl' : (A.2 && intOK (Wt22.substVarB i s A.1)) = true := hfl
  rw [Bool.and_eq_true] at hfl'
  have h1 := hA hfl'.1
  have e1 : eval w (Wt22.substVarB i s A.1) = eval w A.1 := eval_subst_self w i s A.1 hs
  have e2 : eval w (Wt22.substVarB i s A.1) =
      eval w ((Wt22.substVarB i s A.1).filter fun t => decide (deg3 t.1 ≤ N)) +
        eval w ((Wt22.substVarB i s A.1).filter fun t => !decide (deg3 t.1 ≤ N)) :=
    BP.eval_filter_add w (fun t => decide (deg3 t.1 ≤ N)) (Wt22.substVarB i s A.1)
  have e3 : (step3 N i s A).1 =
      (Wt22.substVarB i s A.1).filter fun t => decide (deg3 t.1 ≤ N) := rfl
  have hL : ∀ k ∈ [3, 4, 5], ‖w k‖ ≤ ε := by
    intro k hk
    have hk' : k = 3 ∨ k = 4 ∨ k = 5 := by simpa using hk
    rcases hk' with rfl | rfl | rfl
    · exact h3
    · exact h4
    · exact h5
  have hdrop : ‖eval w ((Wt22.substVarB i s A.1).filter fun t => !decide (deg3 t.1 ≤ N))‖ ≤
      ε ^ (N + 1) := by
    refine BP.norm_eval_le (pow_nonneg hε0 _) _ fun t ht => ?_
    obtain ⟨ht1, ht2⟩ := List.mem_filter.mp ht
    have hti : ¬ 7 ∣ t.2.den := of_decide_eq_true (List.all_eq_true.mp hfl'.2 t ht1)
    have hdeg : N + 1 ≤ deg3 t.1 := by
      have hlt : ¬ deg3 t.1 ≤ N := by simpa using ht2
      omega
    have hm := Trunc22.norm_evalMon_le_sdeg hw hε0 [3, 4, 5] (by decide) hL t.1
    exact ⟨hti, hm.trans (pow_le_pow_of_le_one hε0 hε1 hdeg)⟩
  have e4 : x - eval w (step3 N i s A).1 = (x - eval w A.1) +
      eval w ((Wt22.substVarB i s A.1).filter fun t => !decide (deg3 t.1 ≤ N)) := by
    rw [e3, ← e1, e2]
    ring
  rw [e4]
  exact FlatExtra.nle_add h1 hdrop

theorem step3_fl {N i : ℕ} {s : QPoly} {A : QPoly × Bool} (h : (step3 N i s A).2 = true) :
    A.2 = true := by
  have h' : (A.2 && intOK (Wt22.substVarB i s A.1)) = true := h
  rw [Bool.and_eq_true] at h'
  exact h'.1

/-- **The truncated substitution** has the same value up to `ε^{N+1}`. -/
theorem toKT_tr {w : ℕ → C7} {ε : ℝ} (hw : ∀ i, ‖w i‖ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h3 : ‖w 3‖ ≤ ε) (h4 : ‖w 4‖ ≤ ε) (h5 : ‖w 5‖ ≤ ε) (h0 : w 0 * w 26 = 1)
    (h2 : w 2 = eval w qP) (h31 : w 31 = eval w sX) (h32 : w 32 = eval w sY0)
    (h30 : w 30 = eval w zb) (N : ℕ) (p : QPoly) (hfl : (toKT N p).2 = true) :
    ‖eval w p - eval w (toKT N p).1‖ ≤ ε ^ (N + 1) := by
  have e : toKT N p = (cancelXW (step3 N 30 zb (step3 N 32 sY0 (step3 N 31 sX
      (step3 N 2 qP (p, intOK p))))).1, (step3 N 30 zb (step3 N 32 sY0 (step3 N 31 sX
      (step3 N 2 qP (p, intOK p))))).2) := rfl
  rw [e] at hfl ⊢
  have f4 : (step3 N 30 zb (step3 N 32 sY0 (step3 N 31 sX (step3 N 2 qP (p, intOK p))))).2 =
      true := hfl
  have f3 := step3_fl f4
  have f2 := step3_fl f3
  have f1 := step3_fl f2
  have b0 : (p, intOK p).2 = true → ‖eval w p - eval w (p, intOK p).1‖ ≤ ε ^ (N + 1) := by
    intro _
    rw [sub_self, norm_zero]
    exact pow_nonneg hε0 _
  have b1 := step3_tr hw hε0 hε1 h3 h4 h5 N 2 qP h2 (p, intOK p) f1 b0
  have b2 := step3_tr hw hε0 hε1 h3 h4 h5 N 31 sX h31 _ f2 fun _ => b1
  have b3 := step3_tr hw hε0 hε1 h3 h4 h5 N 32 sY0 h32 _ f3 fun _ => b2
  have b4 := step3_tr hw hε0 hε1 h3 h4 h5 N 30 zb h30 _ f4 fun _ => b3
  rw [UProd.eval_cancelXW w h0]
  exact b4

/-! ## The point of the leading form -/

/-- `0: h`, `3: α`, `4: β`, `5: γ`, `6: B`, `7: C`, `18: δ`, `26: 1/h`. -/
def ptH (h hi α β γ B C δ : C7) (i : ℕ) : C7 :=
  if i = 0 then h else if i = 3 then α else if i = 4 then β else if i = 5 then γ else
    if i = 6 then B else if i = 7 then C else if i = 18 then δ else if i = 26 then hi else 0

theorem ptH_le {h hi α β γ B C δ : C7} (nh : ‖h‖ ≤ 1) (nα : ‖α‖ ≤ 1) (nβ : ‖β‖ ≤ 1)
    (nγ : ‖γ‖ ≤ 1) (nB : ‖B‖ ≤ 1) (nC : ‖C‖ ≤ 1) (nδ : ‖δ‖ ≤ 1) (nhi : ‖hi‖ ≤ 1) (i : ℕ) :
    ‖ptH h hi α β γ B C δ i‖ ≤ 1 := by
  unfold ptH
  exact ite_le nh (ite_le nα (ite_le nβ (ite_le nγ (ite_le nB (ite_le nC (ite_le nδ
    (ite_le nhi n_zero)))))))

theorem ph0 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 0 = h := by simp [ptH]

theorem ph3 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 3 = α := by simp [ptH]

theorem ph4 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 4 = β := by simp [ptH]

theorem ph5 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 5 = γ := by simp [ptH]

theorem ph18 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 18 = δ := by simp [ptH]

theorem eval_s1P (h hi α β γ B C δ : C7) :
    eval (ptH h hi α β γ B C δ) s1P =
      -(γ * h ^ 3) - (β + 2 * γ) * h ^ 2 + (2 * α + β) * h + α := by
  simp only [s1P, zh, za, zbe, zd, eval_add, eval_mul, eval_pow, eval_smul, eval_xC',
    algebraMap_F, ph0, ph3, ph4, ph5]
  push_cast
  ring

theorem eval_zdel (h hi α β γ B C δ : C7) : eval (ptH h hi α β γ B C δ) zdel = δ := by
  rw [zdel, eval_xC', ph18]

/-- The difference of two powers. -/
theorem npow_sub {x y : C7} {r : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ ≤ r) :
    ∀ n : ℕ, ‖x ^ n - y ^ n‖ ≤ r
  | 0 => by
    rw [pow_zero, pow_zero, sub_self, norm_zero]
    exact (norm_nonneg _).trans h
  | n + 1 => by
    have e : x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y := by ring
    rw [e]
    refine FlatExtra.nle_add ?_ ?_
    · rw [norm_mul]
      calc ‖x ^ n‖ * ‖x - y‖ ≤ 1 * r := mul_le_mul (npow hx n) h (norm_nonneg _) zero_le_one
        _ = r := one_mul r
    · rw [norm_mul]
      calc ‖x ^ n - y ^ n‖ * ‖y‖ ≤ r * 1 :=
            mul_le_mul (npow_sub hx hy h n) hy (norm_nonneg _) ((norm_nonneg _).trans h)
        _ = r := mul_one r

/-! ## The leading forms -/

/-- One part. -/
theorem term_boundC {t δ S s1 lo kt : C7} {m e N j : ℕ} (hsum : m + e + N = 2 * j)
    (ht : ‖t‖ ≤ 1) (iδ : ‖δ‖ ≤ 1) (iS : ‖S‖ ≤ 1) (is1 : ‖s1‖ ≤ 1) (ilo : ‖lo‖ ≤ 1)
    (hSs : ‖S - s1‖ ≤ ‖t‖) (hk : ‖kt - t ^ N * lo‖ ≤ ‖t‖ ^ (N + 1)) :
    ‖(t * δ) ^ m * ((t * S) ^ e * kt) - t ^ (2 * j) * (δ ^ m * (s1 ^ e * lo))‖ ≤
      ‖t‖ ^ (2 * j + 1) := by
  have τ0 : 0 ≤ ‖t‖ := norm_nonneg t
  have hpow : t ^ (2 * j) = t ^ m * t ^ e * t ^ N := by
    rw [← pow_add, ← pow_add, hsum]
  have e1 : (t * δ) ^ m * ((t * S) ^ e * kt) - t ^ (2 * j) * (δ ^ m * (s1 ^ e * lo)) =
      t ^ (2 * j) * (δ ^ m * (lo * (S ^ e - s1 ^ e))) +
        t ^ m * t ^ e * (δ ^ m * (S ^ e * (kt - t ^ N * lo))) := by
    rw [hpow]
    ring
  rw [e1]
  refine FlatExtra.nle_add ?_ ?_
  · rw [norm_mul, norm_pow]
    have b : ‖δ ^ m * (lo * (S ^ e - s1 ^ e))‖ ≤ ‖t‖ := by
      rw [norm_mul, norm_mul]
      calc ‖δ ^ m‖ * (‖lo‖ * ‖S ^ e - s1 ^ e‖) ≤ 1 * (1 * ‖t‖) :=
            mul_le_mul (npow iδ m) (mul_le_mul ilo (npow_sub iS is1 hSs e) (norm_nonneg _)
              zero_le_one) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        _ = ‖t‖ := by ring
    calc ‖t‖ ^ (2 * j) * ‖δ ^ m * (lo * (S ^ e - s1 ^ e))‖ ≤ ‖t‖ ^ (2 * j) * ‖t‖ :=
          mul_le_mul_of_nonneg_left b (pow_nonneg τ0 _)
      _ = ‖t‖ ^ (2 * j + 1) := by ring
  · rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have b : ‖δ ^ m * (S ^ e * (kt - t ^ N * lo))‖ ≤ ‖t‖ ^ (N + 1) := by
      rw [norm_mul, norm_mul]
      calc ‖δ ^ m‖ * (‖S ^ e‖ * ‖kt - t ^ N * lo‖) ≤ 1 * (1 * ‖t‖ ^ (N + 1)) :=
            mul_le_mul (npow iδ m) (mul_le_mul (npow iS e) hk (norm_nonneg _) zero_le_one)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        _ = ‖t‖ ^ (N + 1) := by ring
    calc ‖t‖ ^ m * ‖t‖ ^ e * ‖δ ^ m * (S ^ e * (kt - t ^ N * lo))‖ ≤
          ‖t‖ ^ m * ‖t‖ ^ e * ‖t‖ ^ (N + 1) :=
          mul_le_mul_of_nonneg_left b (mul_nonneg (pow_nonneg τ0 _) (pow_nonneg τ0 _))
      _ = ‖t‖ ^ (2 * j + 1) := by
          rw [← pow_add, ← pow_add, show m + e + (N + 1) = 2 * j + 1 by omega]

set_option maxHeartbeats 4000000 in
/-- **The leading form in the conic chart**: `‖h^{3j} Ψⱼ − t^{2j} Hⱼ‖ ≤ ‖t‖^{2j+1}`. -/
theorem conic_lead {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) {t α β γ B C X Y δ : C7} (ht : ‖t‖ ≤ 1)
    (iα : ‖α‖ ≤ 1) (iβ : ‖β‖ ≤ 1) (iγ : ‖γ‖ ≤ 1) (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1)
    (hh : ‖t * α + X‖ = 1) (iδ : ‖δ‖ ≤ 1)
    (hD : hessDet (t * α) (1 + t * β) (t * γ) X Y = t * δ)
    (hD0 : hessDet (t * α) (1 + t * β) (t * γ) X Y ≠ 0) :
    ‖(t * α + X) ^ (3 * j) * Psi (t * α) (1 + t * β) (t * γ) B C X Y j -
      t ^ (2 * j) * eval (ptH (t * α + X) (t * α + X)⁻¹ α β γ B C δ) (hP j)‖ ≤
        ‖t‖ ^ (2 * j + 1) := by
  have τ0 : 0 ≤ ‖t‖ := norm_nonneg t
  obtain ⟨h, hhd⟩ : ∃ h : C7, h = t * α + X := ⟨_, rfl⟩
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
  obtain ⟨D, hDd⟩ : ∃ D : C7, D = hessDet (t * α) (1 + t * β) (t * γ) X Y := ⟨_, rfl⟩
  rw [← hDd] at hD hD0
  obtain ⟨Y0, hY0⟩ : ∃ Y0 : C7, Y0 = Y - D * hi := ⟨_, rfl⟩
  obtain ⟨Qv, hQd⟩ : ∃ Qv : C7, Qv = Wt22.qW (1 + t * β) h X Y0 := ⟨_, rfl⟩
  have hYY : Y0 + D * hi = Y := by
    rw [hY0]
    ring
  have hh' : h = t * α + X := hhd
  have P : Wt22.WPt (t * α) (1 + t * β) (t * γ) B C X Y h hi Y0 D (D * B) (D * C) Qv :=
    ⟨hh', hhi, hDd, hD0, hYY, rfl, rfl, hQd⟩
  obtain ⟨f0, f2, f31, f32, f30, f34, f35⟩ := ptK_facts P
  have hY0b : Y0 = (1 + t * β) * (1 + t * β) * hi - t * γ := by
    have gg := f32
    rw [pk32, eval_sY0, pk4, pk26, pk5] at gg
    rw [gg]
    ring
  -- `q = tS`, `S ≡ S₁`
  obtain ⟨S, hS⟩ : ∃ S : C7, S = γ * (t * γ - 1) * h ^ 3 -
      (1 + t * β) * (1 + t * β) * (β + 2 * γ) * h ^ 2 + (1 + t * β) ^ 3 * (2 * α + β) * h -
      (1 + t * β) ^ 3 * (α * (t * α - 1)) := ⟨_, rfl⟩
  have hQ : Qv = t * S := by
    have gg := f2
    rw [pk2, eval_qP, pk5, pk0, pk4, pk3] at gg
    rw [gg, hS]
    ring
  have ih : ‖h‖ ≤ 1 := hh.le
  have nta : ‖t * α‖ ≤ 1 := nmul ht iα
  have ntg : ‖t * γ‖ ≤ 1 := nmul ht iγ
  have nb : ‖1 + t * β‖ ≤ 1 := FlatExtra.nle_add n_one (nmul ht iβ)
  have iS : ‖S‖ ≤ 1 := by
    rw [hS]
    exact nsub (FlatExtra.nle_add (nsub (nmul (nmul iγ (nsub ntg n_one)) (npow ih 3))
      (nmul (nmul (nmul nb nb) (FlatExtra.nle_add iβ (nmul n_two iγ))) (npow ih 2)))
      (nmul (nmul (npow nb 3) (FlatExtra.nle_add (nmul n_two iα) iβ)) ih))
      (nmul (npow nb 3) (nmul iα (nsub nta n_one)))
  obtain ⟨s1, hs1⟩ : ∃ s1 : C7,
      s1 = -(γ * h ^ 3) - (β + 2 * γ) * h ^ 2 + (2 * α + β) * h + α := ⟨_, rfl⟩
  have is1 : ‖s1‖ ≤ 1 := by
    rw [hs1]
    have c1 : ‖-(γ * h ^ 3)‖ ≤ 1 := by
      rw [norm_neg]
      exact nmul iγ (npow ih 3)
    exact FlatExtra.nle_add (FlatExtra.nle_add (nsub c1
      (nmul (FlatExtra.nle_add iβ (nmul n_two iγ)) (npow ih 2)))
      (nmul (FlatExtra.nle_add (nmul n_two iα) iβ) ih)) iα
  -- `S − S₁ = t E`
  obtain ⟨vT, hvT⟩ : ∃ vT : ℕ → C7, vT = Function.update (ptH h hi α β γ B C 0) 16 t := ⟨_, rfl⟩
  have v0 : vT 0 = h := by
    rw [hvT, Function.update_of_ne (show (0 : ℕ) ≠ 16 by norm_num), ph0]
  have v3 : vT 3 = α := by
    rw [hvT, Function.update_of_ne (show (3 : ℕ) ≠ 16 by norm_num), ph3]
  have v4 : vT 4 = β := by
    rw [hvT, Function.update_of_ne (show (4 : ℕ) ≠ 16 by norm_num), ph4]
  have v5 : vT 5 = γ := by
    rw [hvT, Function.update_of_ne (show (5 : ℕ) ≠ 16 by norm_num), ph5]
  have v16 : vT 16 = t := by rw [hvT, Function.update_self]
  have hvTle : ∀ i, ‖vT i‖ ≤ 1 := by
    intro i
    rw [hvT]
    by_cases hi16 : i = 16
    · rw [hi16, Function.update_self]
      exact ht
    · rw [Function.update_of_ne hi16]
      exact ptH_le ih iα iβ iγ iB iC n_zero nhi.le i
  have eE : eval vT eP = (1 : C7) * h ^ 3 * γ ^ 2 +
      (-1 : C7) * h ^ 2 * β ^ 3 * t ^ 1 +
      (-2 : C7) * h ^ 2 * β ^ 2 * γ ^ 1 * t ^ 1 +
      (-2 : C7) * h ^ 2 * β ^ 2 +
      (-4 : C7) * h ^ 2 * β ^ 1 * γ ^ 1 +
      (2 : C7) * h ^ 1 * α ^ 1 * β ^ 3 * t ^ 2 +
      (6 : C7) * h ^ 1 * α ^ 1 * β ^ 2 * t ^ 1 +
      (6 : C7) * h ^ 1 * α ^ 1 * β ^ 1 +
      (1 : C7) * h ^ 1 * β ^ 4 * t ^ 2 +
      (3 : C7) * h ^ 1 * β ^ 3 * t ^ 1 +
      (3 : C7) * h ^ 1 * β ^ 2 +
      (-1 : C7) * α ^ 2 * β ^ 3 * t ^ 3 +
      (-3 : C7) * α ^ 2 * β ^ 2 * t ^ 2 +
      (-3 : C7) * α ^ 2 * β ^ 1 * t ^ 1 +
      (-1 : C7) * α ^ 2 +
      (1 : C7) * α ^ 1 * β ^ 3 * t ^ 2 +
      (3 : C7) * α ^ 1 * β ^ 2 * t ^ 1 +
      (3 : C7) * α ^ 1 * β ^ 1 := by
    simp only [eP, sumP, monP, List.foldr, eval_add, eval_smul, eval_mul, eval_pow, eval_xC',
      eval_cC', eval_nil, algebraMap_F, v0, v3, v4, v5, v16]
    push_cast
    ring
  have hSs : ‖S - s1‖ ≤ ‖t‖ := by
    have e : S - s1 = t * eval vT eP := by
      rw [eE, hS, hs1]
      ring
    rw [e]
    exact nmul_r (int_le hvTle eP_int)
  -- the chart point
  have nX : ‖X‖ ≤ 1 := by
    have e : X = h - t * α := by
      rw [hhd]
      ring
    rw [e]
    exact nsub ih nta
  have nβ : ‖1 + t * β - 1‖ ≤ 1 := nsub nb n_one
  have nY0 : ‖Y0‖ ≤ 1 := by
    rw [hY0b]
    exact nsub (nmul (nmul nb nb) nhi.le) ntg
  have nD : ‖D‖ ≤ 1 := by
    rw [hD]
    exact nmul ht iδ
  have nQ : ‖Qv‖ ≤ 1 := by
    rw [hQ]
    exact nmul ht iS
  have hwK : ∀ i, ‖ptK h hi Qv (t * α) (1 + t * β) (t * γ) B C X Y0 D i‖ ≤ 1 :=
    ptK_le ih nQ nta nβ ntg iB iC nhi.le nb nX nY0 nD (nmul nD iB) (nmul nD iC)
  have g3 : ‖ptK h hi Qv (t * α) (1 + t * β) (t * γ) B C X Y0 D 3‖ ≤ ‖t‖ := by
    rw [pk3]
    exact nmul_r iα
  have g4 : ‖ptK h hi Qv (t * α) (1 + t * β) (t * γ) B C X Y0 D 4‖ ≤ ‖t‖ := by
    have e : (1 + t * β - 1 : C7) = t * β := by ring
    rw [pk4, e]
    exact nmul_r iβ
  have g5 : ‖ptK h hi Qv (t * α) (1 + t * β) (t * γ) B C X Y0 D 5‖ ≤ ‖t‖ := by
    rw [pk5]
    exact nmul_r iγ
  -- the checks
  have hc : (intOK (Wt22.chartN j) && (List.range (2 * j + 1)).all fun m =>
      conPart j m (Wt22.chartN j)) = true := conOne_ok hj
  rw [Bool.and_eq_true] at hc
  obtain ⟨hint, hall⟩ := hc
  -- the point of the leading form
  obtain ⟨v, hv⟩ : ∃ v : ℕ → C7, v = ptH h hi α β γ B C δ := ⟨_, rfl⟩
  have hvle : ∀ i, ‖v i‖ ≤ 1 := by
    rw [hv]
    exact ptH_le ih iα iβ iγ iB iC iδ nhi.le
  rw [← hv]
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7, w = ptK h hi Qv (t * α) (1 + t * β) (t * γ) B C X Y0 D :=
    ⟨_, rfl⟩
  rw [← hw] at f0 f2 f31 f32 f30 f34 f35 hwK g3 g4 g5
  have w2 : w 2 = t * S := by rw [hw, pk2, hQ]
  have w33 : w 33 = t * δ := by rw [hw, pk33, hD]
  -- the parts of degree `m ≤ 2j`
  have hterm : ∀ m < 2 * j + 1, ‖eval w (grpD m (Wt22.chartN j)) -
      t ^ (2 * j) * eval v (hTerm j m)‖ ≤ ‖t‖ ^ (2 * j + 1) := by
    intro m hm
    have hm' : conPart j m (Wt22.chartN j) = true :=
      List.all_eq_true.mp hall m (List.mem_range.mpr hm)
    unfold conPart at hm'
    simp only [Bool.and_eq_true] at hm'
    obtain ⟨hpre, hfl, hli, hlo, hvars⟩ := hm'
    have g := eval_grp w f0 f2 f31 f32 f30 f34 f35 j m (Wt22.chartN j) hpre
    have ek : eval w (kTil j m (Wt22.chartN j)) = eval w (preK j m (Wt22.chartN j)) :=
      eval_toK w f0 f2 f31 f32 f30 _
    have hk := toKT_tr hwK τ0 ht g3 g4 g5 f0 f2 f31 f32 f30 (nN j m)
      (preK j m (Wt22.chartN j)) hfl
    -- scaling
    obtain ⟨w', hw'⟩ : ∃ w' : ℕ → C7,
        w' = fun k => if k = 3 then α else if k = 4 then β else if k = 5 then γ else w k :=
      ⟨_, rfl⟩
    have s3 : w 3 = t * w' 3 := by rw [hw', hw, pk3]; simp
    have s4 : w 4 = t * w' 4 := by rw [hw', hw, pk4]; simp
    have s5 : w 5 = t * w' 5 := by rw [hw', hw, pk5]; simp
    have so : ∀ k, k ≠ 3 → k ≠ 4 → k ≠ 5 → w k = w' k := by
      intro k k3 k4 k5
      rw [hw']
      simp [k3, k4, k5]
    have hN : ∀ s ∈ (kLead j m).1, deg3 s.1 = nN j m := by
      intro s hs
      have h1 := List.all_eq_true.mp hlo s hs
      simpa using h1
    have esc := eval_sc s3 s4 s5 so (nN j m) (kLead j m).1 hN
    have evv : eval w' (kLead j m).1 = eval v (kLead j m).1 := by
      refine Norm22.eval_congr_vars varsH _ hvars fun k hk => ?_
      simp only [varsH, List.mem_cons, List.mem_nil_iff, or_false] at hk
      rw [hw', hv, hw]
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ptH, ptK]
    rw [evv] at esc
    have ilo : ‖eval v (kLead j m).1‖ ≤ 1 := int_le hvle hli
    have ehT : eval v (hTerm j m) = δ ^ m * (s1 ^ qExp j m * eval v (kLead j m).1) := by
      rw [hTerm, eval_mul, eval_mul, eval_pow, eval_pow, hv, eval_zdel, eval_s1P, ← hs1]
    have hsum : m + qExp j m + nN j m = 2 * j := by
      unfold nN qExp
      omega
    have hk' : ‖eval w (kTil j m (Wt22.chartN j)) - t ^ nN j m * eval v (kLead j m).1‖ ≤
        ‖t‖ ^ (nN j m + 1) := by
      rw [ek, ← esc]
      exact hk
    rw [g, w2, w33, ehT]
    exact term_boundC hsum ht iδ iS is1 ilo hSs hk'
  -- the sum
  have hN := eval_chartN P hj
  rw [← hw] at hN
  have hsp := eval_splitD w (Wt22.chartN j) (2 * j + 1)
  have htail : ‖eval w (restD (2 * j + 1) (Wt22.chartN j))‖ ≤ ‖t‖ ^ (2 * j + 1) := by
    have h1 := norm_restD hwK f34 f35 hint (2 * j + 1)
    rw [w33] at h1
    refine h1.trans ?_
    rw [norm_mul]
    exact pow_le_pow_left₀ (mul_nonneg τ0 (norm_nonneg _)) (mul_le_of_le_one_right τ0 iδ) _
  have e : h ^ (3 * j) * Psi (t * α) (1 + t * β) (t * γ) B C X Y j - t ^ (2 * j) * eval v (hP j) =
      ∑ m ∈ Finset.range (2 * j + 1), (eval w (grpD m (Wt22.chartN j)) -
        t ^ (2 * j) * eval v (hTerm j m)) + eval w (restD (2 * j + 1) (Wt22.chartN j)) := by
    rw [← hN, hsp, hP, eval_hSum, Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  rw [e]
  exact FlatExtra.nle_add (nsum_le (pow_nonneg τ0 _) _ hterm) htail

end NahmDR.Con24
