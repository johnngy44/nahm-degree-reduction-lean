import NahmDR.Con24CBase
import NahmDR.Con24LD12
import NahmDR.Con24LD3
import NahmDR.Con24LD4

/-!
# The conic census

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17. A conic
place (`Pl`) of a datum in the chart `a = tα`, `b = 1 + tβ`, `d = tγ`, `D = tδ` is one with
`‖D‖ = ‖t‖` and `‖XY − 1‖ < ‖t‖`; then `δ ≡ L(h) = α/h − 2β + γh` and the leading forms give
`P̂ⱼ(h̄) = 0` (`j = 1, …, 4`) for the residue `h̄` of `h = tα + X`. Away from the `24` flat
residue data (`flat24`):

* `Pl.gp_root`: `h̄` is a root of the polynomial `gp` of the census (`Con24CDefs`), of degree at
  most `2` if `ρ̄ = 0` and `4` otherwise (`gp_card`);
* `Pl.unique`: two conic places of one datum with the same `h̄` coincide (`conic_unique`; the minor
  is a unit by the Bezout identity of the census).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Deriv7 NahmDR.Cen22 NahmDR.Cusp24 NahmDR.FPoly NahmDR.Res22

namespace NahmDR.Con24

/-! ## Unfolding the literals without evaluating them -/

theorem hQof_one (H : QPoly) :
    hQof 1 H = sub H (mul (xC 19) (mul (pow nvC zh 3) (pow nvC zdel 3))) := if_pos rfl

theorem jmF_four (p q u v : FP) : jmF [p, q, u, v] = fsub (fmul p v) (fmul u q) := rfl

/-! ## Conic places -/

/-- A **conic place** over the residue datum `(a, b, g; B₀, C₀; r)`: in the chart `a = tα`,
`b = 1 + tβ`, `d = tγ`, `X, 1 + X` units, `D = tδ` with `‖δ‖ = 1`, `‖XY − 1‖ < ‖t‖`,
`Ψ₁ = r̃ D³` with `t r̃ ≡ r`, and `Ψ₂ = Ψ₃ = Ψ₄ = 0`. -/
structure Pl (a b g B0 C0 r : ℕ) (t α β γ B C rr X Y δ : C7) : Prop where
  ht0 : t ≠ 0
  ht : ‖t‖ < 1
  cα : ‖α - (a : C7)‖ < 1
  cβ : ‖β - (b : C7)‖ < 1
  cγ : ‖γ - (g : C7)‖ < 1
  cB : ‖B - (B0 : C7)‖ < 1
  cC : ‖C - (C0 : C7)‖ < 1
  cρ : ‖t * rr - (r : C7)‖ < 1
  hX : ‖X‖ = 1
  hX1 : ‖1 + X‖ = 1
  hD : hessDet (t * α) (1 + t * β) (t * γ) X Y = t * δ
  hδ : ‖δ‖ = 1
  hσ : ‖X * Y - 1‖ < ‖t‖
  e1 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 1 =
    rr * hessDet (t * α) (1 + t * β) (t * γ) X Y ^ 3
  e2 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 2 = 0
  e3 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 3 = 0
  e4 : Psi (t * α) (1 + t * β) (t * γ) B C X Y 4 = 0

namespace Pl

variable {a b g B0 C0 r : ℕ} {t α β γ B C rr X Y δ : C7}

theorem iα (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) : ‖α‖ ≤ 1 := int_of_cong P.cα

theorem iβ (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) : ‖β‖ ≤ 1 := int_of_cong P.cβ

theorem iγ (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) : ‖γ‖ ≤ 1 := int_of_cong P.cγ

theorem iB (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) : ‖B‖ ≤ 1 := int_of_cong P.cB

theorem iC (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) : ‖C‖ ≤ 1 := int_of_cong P.cC

theorem iρ (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) : ‖t * rr‖ ≤ 1 := int_of_cong P.cρ

theorem tα (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) : ‖t * α‖ < 1 :=
  BP.slt_mul_right P.ht P.iα

/-- `h = tα + X` is a unit. -/
theorem hh (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) : ‖t * α + X‖ = 1 := by
  have e : t * α + X - X = t * α := by ring
  rw [← P.hX]
  exact UCensus.norm_eq_of_sub_lt (by rw [e, P.hX]; exact P.tα)

/-- `h + 1` is a unit. -/
theorem hh1 (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) : ‖t * α + X + 1‖ = 1 := by
  have e : t * α + X + 1 - (1 + X) = t * α := by ring
  rw [← P.hX1]
  exact UCensus.norm_eq_of_sub_lt (by rw [e, P.hX1]; exact P.tα)

theorem h0 (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) : t * α + X ≠ 0 := by
  intro e
  have h := P.hh
  rw [e, norm_zero] at h
  exact zero_ne_one h

theorem δ0 (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) : t * δ ≠ 0 := by
  refine mul_ne_zero P.ht0 fun e => ?_
  have h := P.hδ
  rw [e, norm_zero] at h
  exact zero_ne_one h

/-- **`δ ≡ L(h)`** at a conic place. -/
theorem cL (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) :
    ‖δ - (α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X))‖ < 1 := by
  obtain ⟨h, hhd⟩ : ∃ h : C7, h = t * α + X := ⟨_, rfl⟩
  rw [← hhd]
  have hh : ‖h‖ = 1 := by
    rw [hhd]
    exact P.hh
  have hne : h ≠ 0 := by
    rw [hhd]
    exact P.h0
  have hhi : h * h⁻¹ = 1 := mul_inv_cancel₀ hne
  have nhi : ‖h⁻¹‖ = 1 := by rw [norm_inv, hh, inv_one]
  have hD := P.hD
  unfold hessDet at hD
  have key : t * (δ - (α * h⁻¹ - 2 * β + γ * h)) =
      (X * Y - 1) + t * (α * (Y - h⁻¹) + γ * (X - h) + t * (α * γ - β ^ 2)) := by
    linear_combination (-1 : C7) * hD
  have nt : 0 < ‖t‖ := norm_pos_iff.mpr P.ht0
  have eY : Y - h⁻¹ = h⁻¹ * (t * α * Y + (X * Y - 1)) := by
    linear_combination (-Y) * hhi + h⁻¹ * Y * hhd
  have hY : ‖Y‖ ≤ 1 := by
    have h1 : ‖X * Y - 1‖ < ‖(1 : C7)‖ := by
      rw [norm_one]
      exact P.hσ.trans P.ht
    have h2 := UCensus.norm_eq_of_sub_lt h1
    rw [norm_one, norm_mul, P.hX, one_mul] at h2
    exact h2.le
  have n1 : ‖Y - h⁻¹‖ < 1 := by
    rw [eY]
    refine nlt_mul nhi.le (ultra_add_lt ?_ (P.hσ.trans P.ht))
    exact BP.slt_mul_right P.tα hY
  have n2 : ‖X - h‖ < 1 := by
    have e : X - h = -(t * α) := by rw [hhd]; ring
    rw [e, norm_neg]
    exact P.tα
  have n3 : ‖t * (α * γ - β ^ 2)‖ < 1 := by
    refine BP.slt_mul_right P.ht ?_
    have i1 : ‖α * γ‖ ≤ 1 := nle_mul P.iα P.iγ
    have i2 : ‖β ^ 2‖ ≤ 1 := by
      rw [sq]
      exact nle_mul P.iβ P.iβ
    rw [sub_eq_add_neg]
    exact Excl7.ultra_add_le i1 (by rwa [norm_neg])
  have hW : ‖α * (Y - h⁻¹) + γ * (X - h) + t * (α * γ - β ^ 2)‖ < 1 :=
    ultra_add_lt (ultra_add_lt (nlt_mul P.iα n1) (nlt_mul P.iγ n2)) n3
  have hlt : ‖t * (δ - (α * h⁻¹ - 2 * β + γ * h))‖ < ‖t‖ := by
    rw [key]
    exact ultra_add_lt P.hσ (BP.slt_mul_left nt le_rfl hW)
  rw [norm_mul] at hlt
  exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact hlt) nt.le

/-- **The residue equations.** `H₁ − ρh³δ³` and `Hⱼ` (`j ≥ 2`) are small at a conic place. -/
theorem lead (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) {j : ℕ} (hj : j ∈ [1, 2, 3, 4])
    (hv : Norm22.varsOK vP (hP j) = true) :
    ‖eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) 0 0) (hQ j)‖ < 1 := by
  have hD0 : hessDet (t * α) (1 + t * β) (t * γ) X Y ≠ 0 := by
    rw [P.hD]
    exact P.δ0
  have L := conic_lead hj P.ht.le P.iα P.iβ P.iγ P.iB P.iC P.hh P.hδ.le P.hD hD0
  have ev : eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) 0 0) (hP j) =
      eval (ptH (t * α + X) (t * α + X)⁻¹ α β γ B C δ) (hP j) := by
    refine Norm22.eval_congr_vars vP (hP j) hv fun k hk => ?_
    simp only [vP, List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ptF, ptH]
  by_cases hj1 : j = 1
  · subst hj1
    have eQ : hQ 1 = sub (hP 1) (mul (xC 19) (mul (pow nvC zh 3) (pow nvC zdel 3))) :=
      hQof_one (hP 1)
    rw [eQ, eval_sub, ev, eval_mul, eval_mul, eval_pow, eval_pow, eval_xC', zh, zdel, eval_xC',
      eval_xC', pf0, pf18, pf19]
    have L1 : ‖(t * α + X) ^ 3 * (rr * (t * δ) ^ 3) -
        t ^ 2 * eval (ptH (t * α + X) (t * α + X)⁻¹ α β γ B C δ) (hP 1)‖ ≤ ‖t‖ ^ 3 := by
      have L' := L
      rw [P.e1, P.hD] at L'
      exact L'
    have e : (t * α + X) ^ 3 * (rr * (t * δ) ^ 3) -
        t ^ 2 * eval (ptH (t * α + X) (t * α + X)⁻¹ α β γ B C δ) (hP 1) =
        t ^ 2 * (t * rr * ((t * α + X) ^ 3 * δ ^ 3) -
          eval (ptH (t * α + X) (t * α + X)⁻¹ α β γ B C δ) (hP 1)) := by ring
    rw [e] at L1
    rw [norm_sub_rev]
    exact lt_of_le_of_lt (div_pow_le P.ht0 L1) P.ht
  · have hPsi : Psi (t * α) (1 + t * β) (t * γ) B C X Y j = 0 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with e | e | e | e
      · exact absurd e hj1
      · rw [e]
        exact P.e2
      · rw [e]
        exact P.e3
      · rw [e]
        exact P.e4
    have eQ : hQ j = hP j := if_neg hj1
    rw [eQ, ev]
    rw [hPsi, mul_zero, zero_sub, norm_neg] at L
    exact lt_of_le_of_lt (div_pow_le P.ht0 L) P.ht

/-- **`P̂ⱼ(h̄) = 0`** for each residue polynomial `Pⱼ` of the census. -/
theorem root (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) {j : ℕ} (hj : j ∈ [1, 2, 3, 4])
    {s : String} (hc : chkP j s = true) :
    (toPoly (fpC (B0 : ZMod 7) (C0 : ZMod 7) (r : ZMod 7)
      (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7) (parseN s)))).eval₂ φ7
        (res (oc (t * α + X) P.hh.le)) = 0 := by
  obtain ⟨hv, hint, hsm⟩ := chkP_facts hc
  have s1 := P.lead hj hv
  have nhi : ‖(t * α + X)⁻¹‖ = 1 := by rw [norm_inv, P.hh, inv_one]
  have hL := P.cL
  have iL : ‖α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X)‖ ≤ 1 := by
    have e : α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X) =
        δ - (δ - (α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X))) := by ring
    rw [e, sub_eq_add_neg]
    exact Excl7.ultra_add_le P.hδ.le (by rw [norm_neg]; exact hL.le)
  have iv := ptF_le P.hh.le nhi.le P.iα P.iβ P.iγ P.iB P.iC P.ht.le P.hδ.le P.iρ n_zero n_zero
  have iv' := ptF_le P.hh.le nhi.le P.iα P.iβ P.iγ P.iB P.iC P.ht.le iL P.iρ n_zero n_zero
  have s2 := UCensus.norm_eval_sub_lt iv iv' (ptF_cong (nself _) (nself _) (nself _) (nself _)
    (nself _) (nself _) (nself _) (nself _) hL (nself _) (nself _) (nself _)) (hQ j) hint
  have hv0 : ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) 0 0 0 *
      ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) 0 0 26 = 1 := by
    rw [pf0, pf26]
    exact mul_inv_cancel₀ P.h0
  have s3 : eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) 0 0) (mP j) =
      eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t
        (α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X)) (t * rr) 0 0) (hQ j) := by
    rw [mP, UProd.eval_cancelXW _ hv0, Wt22.eval_substVarB, eval_zLp, pf3, pf26, pf4, pf5, pf0,
      upd18]
  have s4 : ‖eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) 0 0) (mP j) -
      eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) 0 0) (ofNest (parseN s))‖
        < 1 := by
    have h4 := Deriv7.norm_eval_small iv _ hsm
    rwa [eval_normalize, eval_sub, eval_padC, eval_padC] at h4
  have s5 : eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) 0 0)
      (ofNest (parseN s)) = evN (t * α + X) α β γ B C (t * rr) (parseN s) := by
    rw [eval_ofNest, pf0, pf3, pf4, pf5, pf6, pf7, pf19]
  have hs : ‖evN (t * α + X) α β γ B C (t * rr) (parseN s)‖ < 1 := by
    rw [← s5]
    have e : eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) 0 0)
        (ofNest (parseN s)) =
        eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) 0 0) (hQ j) -
          (eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) 0 0) (hQ j) -
            eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t
              (α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X)) (t * rr) 0 0) (hQ j)) -
          (eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) 0 0) (mP j) -
            eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) 0 0)
              (ofNest (parseN s))) := by
      rw [s3]
      ring
    rw [e]
    exact nlt_sub (nlt_sub s1 s2) s4
  obtain ⟨z, hz, rz⟩ := res_nest P.hh.le P.cα P.cβ P.cγ P.cB P.cC P.cρ (parseN s)
  rw [← rz]
  exact res_eq_zero.mpr (by rw [hz]; exact hs)

/-- The value of `hL = a − 2bh + gh²`. -/
theorem ev_hLF (ξ : k7) (a b g : ZMod 7) :
    (toPoly (hLF a b g)).eval₂ φ7 ξ = φ7 a - (φ7 b + φ7 b) * ξ + φ7 g * (ξ * ξ) := by
  have e : hLF a b g = [a, -(b + b), g] := rfl
  rw [e]
  simp only [toPoly_cons, toPoly_nil, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X, mul_zero, add_zero]
  rw [map_neg, map_add]
  ring

/-- **The residue of `h` is a root of `gp`.** -/
theorem gp_root (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) (hd : (a, b, g) ∈ Ent24.dirs57)
    (hB : B0 < 7) (hC : C0 < 7) (hr : r < 7) (hf : (a, b, g, B0, C0, r) ∉ flat24) :
    (toPoly (gpOf a b g B0 C0 r)).eval₂ φ7 (res (oc (t * α + X) P.hh.le)) = 0 := by
  obtain ⟨hc, -⟩ := entry_facts hd hB hC hr hf
  refine cert_root (ξ := res (oc (t * α + X) P.hh.le)) hc ?_ (res_ne_zero.mpr P.hh) ?_ ?_
  · intro Q hQ
    simp only [psOf, litP, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff,
      or_false] at hQ
    rcases hQ with hQ | hQ | hQ | hQ
    · rw [hQ]
      exact P.root (j := 1) (by simp) chkP1_ok
    · rw [hQ]
      exact P.root (j := 2) (by simp) chkP2_ok
    · rw [hQ]
      exact P.root (j := 3) (by simp) chkP3_ok
    · rw [hQ]
      exact P.root (j := 4) (by simp) chkP4_ok
  · have e : res (oc (t * α + X + 1) P.hh1.le) = res (oc (t * α + X) P.hh.le) + 1 := by
      rw [← map_one res, ← map_add res]
      congr 1
    rw [← e]
    exact res_ne_zero.mpr P.hh1
  · have hL1 : ‖α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X)‖ = 1 := by
      rw [← P.hδ]
      exact UCensus.norm_eq_of_sub_lt (by rw [norm_sub_rev, P.hδ]; exact P.cL)
    have hhi : (t * α + X) * (t * α + X)⁻¹ = 1 := mul_inv_cancel₀ P.h0
    have eq : α - (β + β) * (t * α + X) + γ * ((t * α + X) * (t * α + X)) =
        (t * α + X) * (α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X)) := by
      linear_combination (-α) * hhi
    have hq : ‖α - (β + β) * (t * α + X) + γ * ((t * α + X) * (t * α + X))‖ = 1 := by
      rw [eq, norm_mul, P.hh, hL1, one_mul]
    have eo : oc (α - (β + β) * (t * α + X) + γ * ((t * α + X) * (t * α + X))) hq.le =
        oc α P.iα - (oc β P.iβ + oc β P.iβ) * oc (t * α + X) P.hh.le +
          oc γ P.iγ * (oc (t * α + X) P.hh.le * oc (t * α + X) P.hh.le) :=
      oc_ext rfl
    have r1 := (res_ne_zero (x := oc (α - (β + β) * (t * α + X) +
      γ * ((t * α + X) * (t * α + X))) hq.le)).mpr hq
    rw [eo] at r1
    simp only [map_add, map_sub, map_mul] at r1
    rw [res_of_cong (z := oc α P.iα) P.cα, res_of_cong (z := oc β P.iβ) P.cβ,
      res_of_cong (z := oc γ P.iγ) P.cγ] at r1
    intro h0
    apply r1
    rw [ev_hLF] at h0
    linear_combination h0

/-- One factor of the minor on the diagonal. -/
theorem fac {M : ℕ} {F : QPoly} {s : String} (hf : fChkL M F s = true)
    (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) {h' δ' : C7} (ih' : ‖h'‖ ≤ 1)
    (iδ' : ‖δ'‖ ≤ 1) (c20 : ‖h' - (t * α + X)‖ < 1)
    (c21 : ‖δ' - (α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X))‖ < 1) :
    ∃ z : O7, ‖(t * α + X) ^ M * eval (ptF (t * α + X) 0 α β γ B C t δ (t * rr) h' δ') F -
      (z : C7)‖ < 1 ∧ res z = (toPoly (fpC (B0 : ZMod 7) (C0 : ZMod 7) (r : ZMod 7)
        (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7) (parseN s)))).eval₂ φ7
          (res (oc (t * α + X) P.hh.le)) := by
  unfold fChkL at hf
  simp only [Bool.and_eq_true] at hf
  obtain ⟨hfree, hint, hsm⟩ := hf
  have nhi : ‖(t * α + X)⁻¹‖ = 1 := by rw [norm_inv, P.hh, inv_one]
  have hL := P.cL
  have iL : ‖α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X)‖ ≤ 1 := by
    have e : α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X) =
        δ - (δ - (α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X))) := by ring
    rw [e, sub_eq_add_neg]
    exact Excl7.ultra_add_le P.hδ.le (by rw [norm_neg]; exact hL.le)
  have ea : eval (ptF (t * α + X) 0 α β γ B C t δ (t * rr) h' δ') F =
      eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) h' δ') F := by
    refine Ent24.eval_free hfree fun k hk => ?_
    have hk' : k ≠ 26 := by simpa using hk
    simp [ptF, hk']
  have iW1 := ptF_le P.hh.le nhi.le P.iα P.iβ P.iγ P.iB P.iC P.ht.le P.hδ.le P.iρ ih' iδ'
  have iW2 := ptF_le P.hh.le nhi.le P.iα P.iβ P.iγ P.iB P.iC n_zero iL P.iρ P.hh.le iL
  have ht0 : ‖t - 0‖ < 1 := by
    rw [sub_zero]
    exact P.ht
  have eb := UCensus.norm_eval_sub_lt iW1 iW2 (ptF_cong (nself _) (nself _) (nself _) (nself _)
    (nself _) (nself _) (nself _) ht0 hL (nself _) c20 c21) F hint
  have ec := eval_subD F (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) h' δ'
  have hv0 : ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) h' δ' 0 *
      ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) h' δ' 26 = 1 := by
    rw [pf0, pf26]
    exact mul_inv_cancel₀ P.h0
  have ed : eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) h' δ') (mF M F) =
      (t * α + X) ^ M *
        eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) h' δ') (subD F) := by
    rw [mF, UProd.eval_cancelXW _ hv0, eval_mul, eval_pow, zh, eval_xC', pf0]
  have s4 : ‖eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) h' δ') (mF M F) -
      eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) h' δ') (ofNest (parseN s))‖
        < 1 := by
    have h4 := Deriv7.norm_eval_small iW1 _ hsm
    rwa [eval_normalize, eval_sub, eval_padC, eval_padC] at h4
  have s5 : eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) h' δ')
      (ofNest (parseN s)) = evN (t * α + X) α β γ B C (t * rr) (parseN s) := by
    rw [eval_ofNest, pf0, pf3, pf4, pf5, pf6, pf7, pf19]
  obtain ⟨z, hz, rz⟩ := res_nest P.hh.le P.cα P.cβ P.cγ P.cB P.cC P.cρ (parseN s)
  refine ⟨z, ?_, rz⟩
  rw [hz, ← s5, ea]
  have e : (t * α + X) ^ M *
        eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) h' δ') F -
      eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) h' δ') (ofNest (parseN s)) =
      (t * α + X) ^ M *
        (eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) h' δ') F -
          eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C 0
            (α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X)) (t * rr) (t * α + X)
            (α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X))) F) +
        (eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) h' δ') (mF M F) -
          eval (ptF (t * α + X) (t * α + X)⁻¹ α β γ B C t δ (t * rr) h' δ')
            (ofNest (parseN s))) := by
    rw [ed, ec]
    ring
  rw [e]
  exact ultra_add_lt (nlt_mul (le_of_eq (by rw [norm_pow, P.hh, one_pow])) eb) s4

/-- **The minor is a unit** at two conic places over the same residue of `h`, when `Ĵ(h̄) ≠ 0`. -/
theorem jm_ne {X' Y' δ' : C7} (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ)
    (P' : Pl a b g B0 C0 r t α β γ B C rr X' Y' δ') (hres : ‖(t * α + X') - (t * α + X)‖ < 1)
    (hJ : (toPoly (jOf a b g B0 C0 r)).eval₂ φ7 (res (oc (t * α + X) P.hh.le)) ≠ 0) :
    eval (ptW (t * α + X) (t * α + X') δ δ' α β γ B C t (t * rr)) jmP ≠ 0 := by
  have hq := chkQ_ok
  unfold chkQ chkQWith at hq
  simp only [Bool.and_eq_true] at hq
  obtain ⟨q0, q1, q2, q3⟩ := hq
  -- `δ′ ≡ L(h)`
  have nhi : ‖(t * α + X)⁻¹‖ = 1 := by rw [norm_inv, P.hh, inv_one]
  have nhi' : ‖(t * α + X')⁻¹‖ = 1 := by rw [norm_inv, P'.hh, inv_one]
  have einv : (t * α + X')⁻¹ - (t * α + X)⁻¹ =
      (t * α + X')⁻¹ * (t * α + X)⁻¹ * ((t * α + X) - (t * α + X')) := by
    field_simp [P.h0, P'.h0]
  have ninv : ‖(t * α + X')⁻¹ - (t * α + X)⁻¹‖ < 1 := by
    rw [einv]
    refine nlt_mul (nle_mul nhi'.le nhi.le) ?_
    rw [norm_sub_rev]
    exact hres
  have cL' : ‖δ' - (α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X))‖ < 1 := by
    have e : δ' - (α * (t * α + X)⁻¹ - 2 * β + γ * (t * α + X)) =
        (δ' - (α * (t * α + X')⁻¹ - 2 * β + γ * (t * α + X'))) +
          (α * ((t * α + X')⁻¹ - (t * α + X)⁻¹) + γ * ((t * α + X') - (t * α + X))) := by ring
    rw [e]
    exact ultra_add_lt P'.cL (ultra_add_lt (nlt_mul P.iα ninv) (nlt_mul P.iγ hres))
  obtain ⟨z0, d0, r0⟩ := P.fac q0 P'.hh.le P'.hδ.le hres cL'
  obtain ⟨z1, d1, r1⟩ := P.fac q1 P'.hh.le P'.hδ.le hres cL'
  obtain ⟨z2, d2, r2⟩ := P.fac q2 P'.hh.le P'.hδ.le hres cL'
  obtain ⟨z3, d3, r3⟩ := P.fac q3 P'.hh.le P'.hδ.le hres cL'
  rw [pow_one] at d0 d2
  rw [pow_zero, one_mul] at d1 d3
  -- the value of the minor
  have ej : eval (ptW (t * α + X) (t * α + X') δ δ' α β γ B C t (t * rr)) jmP =
      eval (ptF (t * α + X) 0 α β γ B C t δ (t * rr) (t * α + X') δ') (qH gOne) *
          eval (ptF (t * α + X) 0 α β γ B C t δ (t * rr) (t * α + X') δ') (qD gTwo) -
        eval (ptF (t * α + X) 0 α β γ B C t δ (t * rr) (t * α + X') δ') (qH gTwo) *
          eval (ptF (t * α + X) 0 α β γ B C t δ (t * rr) (t * α + X') δ') (qD gOne) := by
    simp only [jmP, eval_sub, eval_mul]
    rfl
  -- its residue
  have hJ' : res (z0 * z3 - z2 * z1) ≠ 0 := by
    have e : jOf a b g B0 C0 r = fsub
        (fmul (fpC (B0 : ZMod 7) (C0 : ZMod 7) (r : ZMod 7)
          (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7) (parseN sQh1)))
          (fpC (B0 : ZMod 7) (C0 : ZMod 7) (r : ZMod 7)
            (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7) (parseN sQd2))))
        (fmul (fpC (B0 : ZMod 7) (C0 : ZMod 7) (r : ZMod 7)
          (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7) (parseN sQh2)))
          (fpC (B0 : ZMod 7) (C0 : ZMod 7) (r : ZMod 7)
            (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7) (parseN sQd1)))) := by
      have e1 : psOf (litQ.map (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7))) (B0 : ZMod 7)
          (C0 : ZMod 7) (r : ZMod 7) =
          [fpC (B0 : ZMod 7) (C0 : ZMod 7) (r : ZMod 7)
              (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7) (parseN sQh1)),
            fpC (B0 : ZMod 7) (C0 : ZMod 7) (r : ZMod 7)
              (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7) (parseN sQd1)),
            fpC (B0 : ZMod 7) (C0 : ZMod 7) (r : ZMod 7)
              (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7) (parseN sQh2)),
            fpC (B0 : ZMod 7) (C0 : ZMod 7) (r : ZMod 7)
              (dirC (a : ZMod 7) (b : ZMod 7) (g : ZMod 7) (parseN sQd2))] := by
        simp only [psOf, litQ, List.map_cons, List.map_nil]
      rw [jOf, e1, jmF_four]
    rw [e, ev_fsub, ev_fmul, ev_fmul, ← r0, ← r1, ← r2, ← r3] at hJ
    rw [map_sub, map_mul, map_mul]
    exact hJ
  have nz : ‖((z0 * z3 - z2 * z1 : O7) : C7)‖ = 1 := res_ne_zero.mp hJ'
  have ez : ((z0 * z3 - z2 * z1 : O7) : C7) =
      (z0 : C7) * (z3 : C7) - (z2 : C7) * (z1 : C7) := rfl
  rw [ez] at nz
  -- `h · (minor)` is congruent to `z₀z₃ − z₂z₁`
  have i3 := int_of_near d3
  have i1 := int_of_near d1
  have hcl : ‖(t * α + X) *
      eval (ptW (t * α + X) (t * α + X') δ δ' α β γ B C t (t * rr)) jmP -
        ((z0 : C7) * (z3 : C7) - (z2 : C7) * (z1 : C7))‖ < 1 := by
    rw [ej]
    have e : (t * α + X) *
        (eval (ptF (t * α + X) 0 α β γ B C t δ (t * rr) (t * α + X') δ') (qH gOne) *
            eval (ptF (t * α + X) 0 α β γ B C t δ (t * rr) (t * α + X') δ') (qD gTwo) -
          eval (ptF (t * α + X) 0 α β γ B C t δ (t * rr) (t * α + X') δ') (qH gTwo) *
            eval (ptF (t * α + X) 0 α β γ B C t δ (t * rr) (t * α + X') δ') (qD gOne)) -
        ((z0 : C7) * (z3 : C7) - (z2 : C7) * (z1 : C7)) =
        ((t * α + X) *
            eval (ptF (t * α + X) 0 α β γ B C t δ (t * rr) (t * α + X') δ') (qH gOne) *
            eval (ptF (t * α + X) 0 α β γ B C t δ (t * rr) (t * α + X') δ') (qD gTwo) -
          (z0 : C7) * (z3 : C7)) -
        ((t * α + X) *
            eval (ptF (t * α + X) 0 α β γ B C t δ (t * rr) (t * α + X') δ') (qH gTwo) *
            eval (ptF (t * α + X) 0 α β γ B C t δ (t * rr) (t * α + X') δ') (qD gOne) -
          (z2 : C7) * (z1 : C7)) := by ring
    rw [e]
    exact nlt_sub (nlt_mul_sub i3 z0.2 d0 d3) (nlt_mul_sub i1 z2.2 d2 d1)
  have hn : ‖(t * α + X) *
      eval (ptW (t * α + X) (t * α + X') δ δ' α β γ B C t (t * rr)) jmP‖ = 1 := by
    rw [← nz]
    exact UCensus.norm_eq_of_sub_lt (by rw [nz]; exact hcl)
  intro h0
  rw [h0, mul_zero, norm_zero] at hn
  exact zero_ne_one hn

/-- **Uniqueness of conic places over a residue.** Two conic places of one datum outside
`flat24` with the same residue of `h` coincide. -/
theorem unique {X' Y' δ' : C7} (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ)
    (P' : Pl a b g B0 C0 r t α β γ B C rr X' Y' δ') (hd : (a, b, g) ∈ Ent24.dirs57)
    (hB : B0 < 7) (hC : C0 < 7) (hr : r < 7) (hf : (a, b, g, B0, C0, r) ∉ flat24)
    (hres : res (oc (t * α + X) P.hh.le) = res (oc (t * α + X') P'.hh.le)) :
    X = X' ∧ Y = Y' := by
  obtain ⟨hc, hb⟩ := entry_facts hd hB hC hr hf
  have h0 := P.gp_root hd hB hC hr hf
  have hJ : (toPoly (jOf a b g B0 C0 r)).eval₂ φ7 (res (oc (t * α + X) P.hh.le)) ≠ 0 := by
    rcases hb with hl | hb
    · exact absurd h0 (const_ne (cert_ne hc).1 hl _)
    · exact bez_ne hb h0
  have hres' : ‖(t * α + X') - (t * α + X)‖ < 1 := by
    have h1 := res_eq.mp hres.symm
    simpa only [coe_oc] using h1
  exact conic_unique P.ht0 P.h0 P'.h0 P.hD P'.hD P.δ0 P'.δ0 P.e1 P'.e1 P.e2 P'.e2
    (P.jm_ne P' hres' hJ)

end Pl

end NahmDR.Con24
