import NahmDR.Uch24
import NahmDR.UCen24

/-!
# Determinant-unit places of the integral zero-cubic rows

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 17 and 20.2.
A determinant-unit place (`PlU`): `a, β = b − 1, d` small, shifts and `r` congruent to integers
`B₀, C₀, r₀`, the four letters `X, 1 + X, Y, 1 + Y` units, `D = hessDet` a unit and `λ₁ = r`,
`λ₂ = λ₃ = λ₄ = 0`.

* `PlU.ueq`: the residues `ξ = h̄`, `η = D̄` (`h = a + X`) satisfy the residue equations of the
  census (`UCen24.UEq`): `u_chart` gives `h^{3j}Ψⱼ` up to `ε² < 1`, the literal `sUj` agrees with
  `ucSum j` modulo `7`, and the residues of `a, β, d` vanish.
* `u_rank` (Section 20.2): at a centre `(B₀, C₀) ∈ {(0,0), (0,1), (1,0)}`, if
  `(a, β, d, B − B₀, C − C₀) = t (ηₐ, η_β, η_d, η_B, η_C)` with `0 < ‖t‖ < 1` and integral `η`, then
  `Ψ₂ = 0` (resp. `Ψ₄ = 0`) makes the linear literal `sG2c` (resp. `sG4c`) small at
  `(h, D; η)`: the constant part of `ucSum j (B₀ + B, C₀ + C)` vanishes exactly, its part of degree
  at least two is `O(‖t‖²)` and its linear part is `t` times its value at `η`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.Cusp24 NahmDR.FPoly NahmDR.Res22

namespace NahmDR.Con24.UC

/-! ## Generic lemmas -/

theorem small7_le {w : ℕ → C7} (hw : ∀ i, ‖w i‖ ≤ 1) (p : QPoly)
    (hp : smallOK p = true) : ‖eval w p‖ ≤ 7⁻¹ := by
  have h70 : (0 : ℝ) ≤ 7⁻¹ := by norm_num
  refine Top5.norm_eval_le_of_terms (M := 7⁻¹) h70 p fun t ht => ?_
  have h1 : (decide (¬ 7 ∣ t.2.den) && decide ((7 : ℤ) ∣ t.2.num)) = true :=
    List.all_eq_true.mp hp t ht
  rw [Bool.and_eq_true] at h1
  have hc := norm_coeff_le_seventh (of_decide_eq_true h1.1) (of_decide_eq_true h1.2)
  have hm : ‖evalMon w t.1‖ ≤ 1 := norm_evalMonAux_le_one hw t.1 0
  calc ‖algebraMap ℚ C7 t.2‖ * ‖evalMon w t.1‖ ≤ 7⁻¹ * 1 :=
        mul_le_mul hc hm (norm_nonneg _) h70
    _ = 7⁻¹ := mul_one _

theorem eval_ofNest2' (v : ℕ → C7) : ∀ M : Nest2,
    eval v (ofNest2 M) = evN2 (v 0) (v 18) (v 3) (v 4) (v 5) (v 6) (v 7) (v 19) M
  | [] => by simp [ofNest2, evN2]
  | N :: M => by
    simp only [ofNest2, evN2, eval_add, eval_mul, eval_ofNest, zdel, eval_xC', eval_ofNest2' v M]

theorem mapN2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (h d a b g B C r : R) :
    ∀ M : Nest2,
      f (evN2 h d a b g B C r M) = evN2 (f h) (f d) (f a) (f b) (f g) (f B) (f C) (f r) M
  | [] => by simp [evN2]
  | N :: M => by
    simp only [evN2, map_add, map_mul, map_evN f h a b g B C r, mapN2 f h d a b g B C r M]

theorem norm_eq_of_close {a b : C7} (hb : ‖b‖ = 1) (h : ‖a - b‖ < 1) : ‖a‖ = 1 := by
  have e : a = b + (a - b) := by ring
  have hne : ‖b‖ ≠ ‖a - b‖ := by
    rw [hb]
    exact h.ne'
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, hb]
  exact max_eq_left h.le

theorem nlt_mul' {x y : C7} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ = ‖x‖ := mul_one _
    _ < 1 := hx

theorem ph19 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 19 = 0 := by simp [ptH]

theorem ph6 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 6 = B := by simp [ptH]

theorem ph7 (h hi α β γ B C δ : C7) : ptH h hi α β γ B C δ 7 = C := by simp [ptH]

/-- **The literal of `j`** is `h^{3j} Ψⱼ` up to `ε² ≤ 1/7`-small terms. -/
theorem u_lit {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) {a β d B C X Y : C7} {ε : ℝ} (hε1 : ε < 1)
    (na : ‖a‖ ≤ ε) (nβ : ‖β‖ ≤ ε) (nd : ‖d‖ ≤ ε) (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1)
    (hh : ‖a + X‖ = 1) (nD : ‖hessDet a (1 + β) d X Y‖ ≤ 1)
    (hD0 : hessDet a (1 + β) d X Y ≠ 0) :
    ‖(a + X) ^ (3 * j) * Psi a (1 + β) d B C X Y j -
      evN2 (a + X) (hessDet a (1 + β) d X Y) a β d B C 0 (parseN2 (sUof j))‖ < 1 := by
  have hε0 : 0 ≤ ε := (norm_nonneg a).trans na
  have L := u_chart hj hε1.le na nβ nd iB iC hh nD hD0
  obtain ⟨-, -, -, -, hsm, -⟩ := ucOne_facts (ucOne_ok hj)
  have nhi : ‖(a + X)⁻¹‖ ≤ 1 := by rw [norm_inv, hh, inv_one]
  have hv : ∀ i, ‖ptH (a + X) (a + X)⁻¹ a β d B C (hessDet a (1 + β) d X Y) i‖ ≤ 1 :=
    ptH_le hh.le (na.trans hε1.le) (nβ.trans hε1.le) (nd.trans hε1.le) iB iC nD nhi
  have h7 := small7_le hv _ hsm
  rw [eval_normalize, eval_sub, eval_padC, eval_padC, eval_ofNest2', ph0, ph18, ph3, ph4, ph5,
    ph6, ph7, ph19] at h7
  have e : (a + X) ^ (3 * j) * Psi a (1 + β) d B C X Y j -
      evN2 (a + X) (hessDet a (1 + β) d X Y) a β d B C 0 (parseN2 (sUof j)) =
      ((a + X) ^ (3 * j) * Psi a (1 + β) d B C X Y j -
        eval (ptH (a + X) (a + X)⁻¹ a β d B C (hessDet a (1 + β) d X Y)) (ucSum j)) +
      (eval (ptH (a + X) (a + X)⁻¹ a β d B C (hessDet a (1 + β) d X Y)) (ucSum j) -
        evN2 (a + X) (hessDet a (1 + β) d X Y) a β d B C 0 (parseN2 (sUof j))) := by ring
  rw [e]
  have hε2 : ε ^ 2 < 1 := pow_lt_one₀ hε0 hε1 (by norm_num)
  have h71 : (7⁻¹ : ℝ) < 1 := by norm_num
  calc _ ≤ max (ε ^ 2) 7⁻¹ := FlatExtra.nle_add (L.trans (le_max_left _ _))
        (h7.trans (le_max_right _ _))
    _ < 1 := max_lt hε2 h71

/-! ## Determinant-unit places -/

/-- **A determinant-unit place** of the integral zero-cubic rows. -/
structure PlU (B0 C0 r0 : ℕ) (a β d B C rr X Y : C7) : Prop where
  na : ‖a‖ < 1
  nβ : ‖β‖ < 1
  nd : ‖d‖ < 1
  cB : ‖B - (B0 : C7)‖ < 1
  cC : ‖C - (C0 : C7)‖ < 1
  cr : ‖rr - (r0 : C7)‖ < 1
  hX : ‖X‖ = 1
  hX1 : ‖1 + X‖ = 1
  hY : ‖Y‖ = 1
  hY1 : ‖1 + Y‖ = 1
  hD : ‖hessDet a (1 + β) d X Y‖ = 1
  e1 : Psi a (1 + β) d B C X Y 1 = rr * hessDet a (1 + β) d X Y ^ 3
  e2 : Psi a (1 + β) d B C X Y 2 = 0
  e3 : Psi a (1 + β) d B C X Y 3 = 0
  e4 : Psi a (1 + β) d B C X Y 4 = 0

namespace PlU

variable {B0 C0 r0 : ℕ} {a β d B C rr X Y : C7}

theorem iB (P : PlU B0 C0 r0 a β d B C rr X Y) : ‖B‖ ≤ 1 := int_of_cong P.cB

theorem iC (P : PlU B0 C0 r0 a β d B C rr X Y) : ‖C‖ ≤ 1 := int_of_cong P.cC

theorem ir (P : PlU B0 C0 r0 a β d B C rr X Y) : ‖rr‖ ≤ 1 := int_of_cong P.cr

/-- `h = a + X` is a unit. -/
theorem hh (P : PlU B0 C0 r0 a β d B C rr X Y) : ‖a + X‖ = 1 := by
  refine norm_eq_of_close P.hX ?_
  rw [add_sub_cancel_right]
  exact P.na

theorem hh1 (P : PlU B0 C0 r0 a β d B C rr X Y) : ‖a + X + 1‖ = 1 := by
  refine norm_eq_of_close P.hX1 ?_
  have e : a + X + 1 - (1 + X) = a := by ring
  rw [e]
  exact P.na

/-- `D + 1 ≡ XY` is a unit. -/
theorem hD1 (P : PlU B0 C0 r0 a β d B C rr X Y) : ‖hessDet a (1 + β) d X Y + 1‖ = 1 := by
  have hXY : ‖X * Y‖ = 1 := by rw [norm_mul, P.hX, P.hY, one_mul]
  refine norm_eq_of_close hXY ?_
  have e : hessDet a (1 + β) d X Y + 1 - X * Y = a * Y + d * (a + X) - β * (2 + β) := by
    unfold hessDet
    ring
  rw [e]
  exact nlt_sub (FlatExtra.nlt_add (nlt_mul' P.na P.hY.le) (nlt_mul' P.nd P.hh.le))
    (nlt_mul' P.nβ (FlatExtra.nle_add n_two P.nβ.le))

/-- `h + D + 1 ≡ X (1 + Y)` is a unit. -/
theorem hhD1 (P : PlU B0 C0 r0 a β d B C rr X Y) :
    ‖a + X + hessDet a (1 + β) d X Y + 1‖ = 1 := by
  have hXY : ‖X * (1 + Y)‖ = 1 := by rw [norm_mul, P.hX, P.hY1, one_mul]
  refine norm_eq_of_close hXY ?_
  have e : a + X + hessDet a (1 + β) d X Y + 1 - X * (1 + Y) =
      a + (a * Y + d * (a + X) - β * (2 + β)) := by
    unfold hessDet
    ring
  rw [e]
  exact FlatExtra.nlt_add P.na (nlt_sub (FlatExtra.nlt_add (nlt_mul' P.na P.hY.le)
    (nlt_mul' P.nd P.hh.le)) (nlt_mul' P.nβ (FlatExtra.nle_add n_two P.nβ.le)))

set_option maxHeartbeats 1000000 in
/-- **The residue point of a determinant-unit place** satisfies the census equations. -/
theorem ueq (P : PlU B0 C0 r0 a β d B C rr X Y) :
    UEq (B0 : ZMod 7) (C0 : ZMod 7) (r0 : ZMod 7) (res (oc (a + X) P.hh.le))
      (res (oc (hessDet a (1 + β) d X Y) P.hD.le)) := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = max ‖a‖ (max ‖β‖ ‖d‖) := ⟨_, rfl⟩
  have hε1 : ε < 1 := by
    rw [hε]
    exact max_lt P.na (max_lt P.nβ P.nd)
  have na : ‖a‖ ≤ ε := by
    rw [hε]
    exact le_max_left _ _
  have nβ : ‖β‖ ≤ ε := by
    rw [hε]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have nd : ‖d‖ ≤ ε := by
    rw [hε]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hD0 : hessDet a (1 + β) d X Y ≠ 0 := by
    intro h0
    have h1 := P.hD
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have lit : ∀ j ∈ [1, 2, 3, 4], ‖(a + X) ^ (3 * j) * Psi a (1 + β) d B C X Y j -
      evN2 (a + X) (hessDet a (1 + β) d X Y) a β d B C 0 (parseN2 (sUof j))‖ < 1 :=
    fun j hj => u_lit hj hε1 na nβ nd P.iB P.iC P.hh P.hD.le hD0
  -- the residues of the literals
  have resN : ∀ M : Nest2, ∃ z : O7,
      (z : C7) = evN2 (a + X) (hessDet a (1 + β) d X Y) a β d B C 0 M ∧
        res z = evN2 (res (oc (a + X) P.hh.le)) (res (oc (hessDet a (1 + β) d X Y) P.hD.le))
          0 0 0 (φ7 (B0 : ZMod 7)) (φ7 (C0 : ZMod 7)) 0 M := by
    intro M
    refine ⟨evN2 (oc (a + X) P.hh.le) (oc (hessDet a (1 + β) d X Y) P.hD.le) (oc a P.na.le)
      (oc β P.nβ.le) (oc d P.nd.le) (oc B P.iB) (oc C P.iC) 0 M, ?_, ?_⟩
    · have e := mapN2 O7.subtype (oc (a + X) P.hh.le) (oc (hessDet a (1 + β) d X Y) P.hD.le)
        (oc a P.na.le) (oc β P.nβ.le) (oc d P.nd.le) (oc B P.iB) (oc C P.iC) 0 M
      simpa only [sub_apply, coe_oc, map_zero, ZeroMemClass.coe_zero] using e
    · rw [mapN2 res, map_zero,
        res_small (z := oc a P.na.le) (by rw [coe_oc]; exact P.na),
        res_small (z := oc β P.nβ.le) (by rw [coe_oc]; exact P.nβ),
        res_small (z := oc d P.nd.le) (by rw [coe_oc]; exact P.nd),
        res_of_cong (z := oc B P.iB) (by rw [coe_oc]; exact P.cB),
        res_of_cong (z := oc C P.iC) (by rw [coe_oc]; exact P.cC)]
  have zj : ∀ j ∈ [2, 3, 4], evN2 (res (oc (a + X) P.hh.le))
      (res (oc (hessDet a (1 + β) d X Y) P.hD.le)) 0 0 0 (φ7 (B0 : ZMod 7)) (φ7 (C0 : ZMod 7)) 0
        (parseN2 (sUof j)) = 0 := by
    intro j hj
    have hj' : j ∈ [1, 2, 3, 4] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj ⊢
      omega
    have L := lit j hj'
    have hPsi : Psi a (1 + β) d B C X Y j = 0 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact P.e2
      · exact P.e3
      · exact P.e4
    rw [hPsi, mul_zero, zero_sub, norm_neg] at L
    obtain ⟨z, hz, hrz⟩ := resN (parseN2 (sUof j))
    rw [← hrz]
    exact res_small (by rw [hz]; exact L)
  have ir := P.ir
  refine ⟨res_unit (by rw [coe_oc]; exact P.hh), ?_, res_unit (by rw [coe_oc]; exact P.hD), ?_,
    ?_, ?_, zj 2 (by simp), zj 3 (by simp), zj 4 (by simp)⟩
  · have hu := res_unit (z := oc (a + X + 1) P.hh1.le) (by rw [coe_oc]; exact P.hh1)
    have e' : oc (a + X + 1) P.hh1.le = oc (a + X) P.hh.le + 1 := oc_ext rfl
    rw [e', map_add, map_one] at hu
    exact hu
  · have hu := res_unit (z := oc (hessDet a (1 + β) d X Y + 1) P.hD1.le)
      (by rw [coe_oc]; exact P.hD1)
    have e' : oc (hessDet a (1 + β) d X Y + 1) P.hD1.le =
        oc (hessDet a (1 + β) d X Y) P.hD.le + 1 := oc_ext rfl
    rw [e', map_add, map_one] at hu
    exact hu
  · have hu := res_unit (z := oc (a + X + hessDet a (1 + β) d X Y + 1) P.hhD1.le)
      (by rw [coe_oc]; exact P.hhD1)
    have e' : oc (a + X + hessDet a (1 + β) d X Y + 1) P.hhD1.le =
        oc (a + X) P.hh.le + oc (hessDet a (1 + β) d X Y) P.hD.le + 1 := oc_ext rfl
    rw [e', map_add, map_add, map_one] at hu
    exact hu
  · -- `h³Ψ₁ = h³ r D³`
    have L := lit 1 (by simp)
    obtain ⟨z, hz, hrz⟩ := resN (parseN2 (sUof 1))
    have hw : ‖(a + X) ^ 3 * rr * hessDet a (1 + β) d X Y ^ 3‖ ≤ 1 :=
      nmul (nmul (npow P.hh.le 3) ir) (npow P.hD.le 3)
    have hzw : res z = res (oc ((a + X) ^ 3 * rr * hessDet a (1 + β) d X Y ^ 3) hw) := by
      rw [res_eq, coe_oc, hz]
      have e : evN2 (a + X) (hessDet a (1 + β) d X Y) a β d B C 0 (parseN2 (sUof 1)) -
          (a + X) ^ 3 * rr * hessDet a (1 + β) d X Y ^ 3 =
          -((a + X) ^ (3 * 1) * Psi a (1 + β) d B C X Y 1 -
            evN2 (a + X) (hessDet a (1 + β) d X Y) a β d B C 0 (parseN2 (sUof 1))) := by
        rw [P.e1]
        ring
      rw [e, norm_neg]
      exact L
    have e1 : oc ((a + X) ^ 3 * rr * hessDet a (1 + β) d X Y ^ 3) hw =
        oc (a + X) P.hh.le ^ 3 * oc rr ir * oc (hessDet a (1 + β) d X Y) P.hD.le ^ 3 :=
      oc_ext (by simp only [coe_oc, SubmonoidClass.coe_pow, Subring.coe_mul])
    have hsU1 : sUof 1 = sU1 := rfl
    rw [← hsU1, ← hrz, hzw, e1, map_mul res, map_mul res, map_pow res, map_pow res,
      res_of_cong (z := oc rr ir) (by rw [coe_oc]; exact P.cr)]
    ring

end PlU

/-! ## Scaling -/

theorem evalMon_scL {t : C7} :
    ∀ (L : List ℕ), L.Nodup → ∀ (w w' : ℕ → C7), (∀ k ∈ L, w k = t * w' k) →
      (∀ k, k ∉ L → w k = w' k) → ∀ m : Mon, evalMon w m = t ^ sdegL L m * evalMon w' m
  | [], _, w, w', _, ho, m => by
    have e : sdegL [] m = 0 := rfl
    rw [e, pow_zero, one_mul]
    exact Univ.evalMon_congr m fun k _ => ho k (List.not_mem_nil)
  | i :: L, hnd, w, w', hs, ho, m => by
    have hiL : i ∉ L := (List.nodup_cons.mp hnd).1
    have hnd' : L.Nodup := (List.nodup_cons.mp hnd).2
    have k1 := Univ.evalMon_extract w m i
    have k2 := Univ.evalMon_extract w' m i
    have hw1 : evalMon w (m.set i 0) = evalMon (Function.update w i (w' i)) (m.set i 0) := by
      refine Univ.evalMon_congr _ fun k hk => ?_
      obtain ⟨hki, -⟩ := Wt22.getD_set_ne_zero hk
      rw [Function.update_of_ne hki]
    have ih := evalMon_scL L hnd' (Function.update w i (w' i)) w' (fun k hk => by
        have hki : k ≠ i := fun e => hiL (e ▸ hk)
        rw [Function.update_of_ne hki]
        exact hs k (List.mem_cons_of_mem _ hk))
      (fun k hk => by
        by_cases hki : k = i
        · rw [hki, Function.update_self]
        · rw [Function.update_of_ne hki]
          refine ho k fun hk' => ?_
          rcases List.mem_cons.mp hk' with h' | h'
          · exact hki h'
          · exact hk h') (m.set i 0)
    rw [k1, k2, hw1, ih, Trunc22.sdegL_cons, Trunc22.sdegL_set hiL,
      hs i (List.mem_cons_self)]
    ring

theorem eval_scL {t : C7} {L : List ℕ} (hnd : L.Nodup) {w w' : ℕ → C7}
    (hs : ∀ k ∈ L, w k = t * w' k) (ho : ∀ k, k ∉ L → w k = w' k) (n : ℕ) :
    ∀ P : QPoly, (∀ s ∈ P, sdegL L s.1 = n) → eval w P = t ^ n * eval w' P
  | [], _ => by rw [eval_nil, eval_nil, mul_zero]
  | (μ, c) :: P, h => by
    have ih := eval_scL hnd hs ho n P fun s hs' => h s (List.mem_cons_of_mem _ hs')
    have hm : sdegL L μ = n := h (μ, c) List.mem_cons_self
    rw [eval_cons, eval_cons, ih, evalMon_scL L hnd w w' hs ho μ, hm]
    ring

/-! ## The rank test at a centre -/

theorem eval_shiftBC (B0 C0 : ℕ) (h hi a β d B C D : C7) (p : QPoly) :
    eval (ptH h hi a β d B C D) (shiftBC B0 C0 p) =
      eval (ptH h hi a β d ((B0 : C7) + B) ((C0 : C7) + C) D) p := by
  unfold shiftBC
  rw [eval_normalize, Wt22.eval_substVarB, Wt22.eval_substVarB]
  have e7 : eval (ptH h hi a β d B C D) (add (cC C0) zC) = (C0 : C7) + C := by
    rw [eval_add, eval_cC', zC, eval_xC', ph7]
  have e6 : eval (Function.update (ptH h hi a β d B C D) 7 ((C0 : C7) + C)) (add (cC B0) zB) =
      (B0 : C7) + B := by
    rw [eval_add, eval_cC', zB, eval_xC', Function.update_of_ne (by norm_num : (6 : ℕ) ≠ 7), ph6]
  rw [e7, e6]
  congr 1
  funext i
  by_cases h6 : i = 6
  · rw [h6, Function.update_self]
    simp [ptH]
  · rw [Function.update_of_ne h6]
    by_cases h7 : i = 7
    · rw [h7, Function.update_self]
      simp [ptH]
    · rw [Function.update_of_ne h7]
      simp [ptH, h6, h7]

/-- **The rank conditions at a centre** (Section 20.2). -/
theorem u_rank {j : ℕ} (hj : j = 2 ∨ j = 4) {B0 C0 : ℕ} {s : String} (hc : (B0, C0, s) ∈ csOf j)
    {t ηa ηb ηd ηB ηC X Y : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    (ia : ‖ηa‖ ≤ 1) (ib : ‖ηb‖ ≤ 1) (id : ‖ηd‖ ≤ 1) (iB : ‖ηB‖ ≤ 1) (iC : ‖ηC‖ ≤ 1)
    (hh : ‖t * ηa + X‖ = 1) (hD : ‖hessDet (t * ηa) (1 + t * ηb) (t * ηd) X Y‖ = 1)
    (hPsi : Psi (t * ηa) (1 + t * ηb) (t * ηd) ((B0 : C7) + t * ηB) ((C0 : C7) + t * ηC) X Y j =
      0) :
    ‖evN2 (t * ηa + X) (hessDet (t * ηa) (1 + t * ηb) (t * ηd) X Y) ηa ηb ηd ηB ηC 0
      (parseN2 s)‖ < 1 := by
  have hj' : j ∈ [1, 2, 3, 4] := by
    rcases hj with rfl | rfl <;> simp
  have τ0 : 0 ≤ ‖t‖ := norm_nonneg t
  have hD0 : hessDet (t * ηa) (1 + t * ηb) (t * ηd) X Y ≠ 0 := by
    intro h0
    have h1 := hD
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have nB0 : ‖(B0 : C7)‖ ≤ 1 := TPoint.norm_nat_le_one B0
  have nC0 : ‖(C0 : C7)‖ ≤ 1 := TPoint.norm_nat_le_one C0
  have nta : ‖t * ηa‖ ≤ ‖t‖ := nmul_r ia
  have ntb : ‖t * ηb‖ ≤ ‖t‖ := nmul_r ib
  have ntd : ‖t * ηd‖ ≤ ‖t‖ := nmul_r id
  have ntB : ‖t * ηB‖ ≤ ‖t‖ := nmul_r iB
  have ntC : ‖t * ηC‖ ≤ ‖t‖ := nmul_r iC
  have iBB : ‖(B0 : C7) + t * ηB‖ ≤ 1 := FlatExtra.nle_add nB0 (ntB.trans ht.le)
  have iCC : ‖(C0 : C7) + t * ηC‖ ≤ 1 := FlatExtra.nle_add nC0 (ntC.trans ht.le)
  have L := u_chart hj' ht.le nta ntb ntd iBB iCC hh hD.le hD0
  rw [hPsi, mul_zero, zero_sub, norm_neg, ← eval_shiftBC] at L
  -- the checks at the centre
  obtain ⟨-, -, -, -, -, hcs⟩ := ucOne_facts (ucOne_ok hj')
  have hcen := hcs (B0, C0, s) hc
  unfold cenOK at hcen
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hcen
  obtain ⟨hint, h0, hsm⟩ := hcen
  -- the points
  obtain ⟨T, hT⟩ : ∃ T : QPoly, T = shiftBC B0 C0 (ucSum j) := ⟨_, rfl⟩
  rw [← hT] at L hint h0 hsm
  have nhi : ‖(t * ηa + X)⁻¹‖ ≤ 1 := by rw [norm_inv, hh, inv_one]
  obtain ⟨w, hw⟩ : ∃ w : ℕ → C7, w = ptH (t * ηa + X) (t * ηa + X)⁻¹ (t * ηa) (t * ηb) (t * ηd)
      (t * ηB) (t * ηC) (hessDet (t * ηa) (1 + t * ηb) (t * ηd) X Y) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → C7, w' = ptH (t * ηa + X) (t * ηa + X)⁻¹ ηa ηb ηd ηB ηC
      (hessDet (t * ηa) (1 + t * ηb) (t * ηd) X Y) := ⟨_, rfl⟩
  rw [← hw] at L
  have hwle : ∀ i, ‖w i‖ ≤ 1 := by
    rw [hw]
    exact ptH_le hh.le (nta.trans ht.le) (ntb.trans ht.le) (ntd.trans ht.le) (ntB.trans ht.le)
      (ntC.trans ht.le) hD.le nhi
  have hw'le : ∀ i, ‖w' i‖ ≤ 1 := by
    rw [hw']
    exact ptH_le hh.le ia ib id iB iC hD.le nhi
  have hsmall : ∀ k ∈ [3, 4, 5, 6, 7], ‖w k‖ ≤ ‖t‖ := by
    intro k hk
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rw [hw]
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · rw [ph3]; exact nta
    · rw [ph4]; exact ntb
    · rw [ph5]; exact ntd
    · rw [ph6]; exact ntB
    · rw [ph7]; exact ntC
  -- the part of degree at least two
  have hsplit := BP.eval_filter_add w (fun t => deg5 t.1 == 1) T
  have hrest : ‖eval w (T.filter fun t => !(deg5 t.1 == 1))‖ ≤ ‖t‖ ^ 2 := by
    refine BP.norm_eval_le (pow_nonneg τ0 2) _ fun u hu => ?_
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    have hui : ¬ 7 ∣ u.2.den := of_decide_eq_true (List.all_eq_true.mp hint u hu1)
    have hne1 : deg5 u.1 ≠ 1 := by simpa using hu2
    have hne0 : deg5 u.1 ≠ 0 := by
      intro e
      have hmem : u ∈ T.filter fun t => deg5 t.1 == 0 :=
        List.mem_filter.mpr ⟨hu1, by simp [e]⟩
      rw [h0] at hmem
      exact List.not_mem_nil hmem
    have hm := Trunc22.norm_evalMon_le_sdeg hwle τ0 [3, 4, 5, 6, 7] (by decide) hsmall u.1
    exact ⟨hui, hm.trans (pow_le_pow_of_le_one τ0 ht.le (by unfold deg5 at hne1 hne0; omega))⟩
  -- the linear part
  have hsc : eval w (T.filter fun t => deg5 t.1 == 1) =
      t ^ 1 * eval w' (T.filter fun t => deg5 t.1 == 1) := by
    refine eval_scL (L := [3, 4, 5, 6, 7]) (by decide) ?_ ?_ 1 _ fun u hu => ?_
    · intro k hk
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      rw [hw, hw']
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [ptH]
    · intro k hk
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hk
      rw [hw, hw']
      simp [ptH, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2]
    · have h1 := (List.mem_filter.mp hu).2
      simpa [deg5] using h1
  have hlin : ‖eval w' (T.filter fun t => deg5 t.1 == 1)‖ ≤ ‖t‖ := by
    have e : eval w (T.filter fun t => deg5 t.1 == 1) =
        eval w T - eval w (T.filter fun t => !(deg5 t.1 == 1)) := by
      rw [hsplit]
      ring
    have h2 : ‖eval w (T.filter fun t => deg5 t.1 == 1)‖ ≤ ‖t‖ ^ 2 := by
      rw [e]
      exact nsub L hrest
    rw [hsc, pow_one, norm_mul, pow_two] at h2
    exact le_of_mul_le_mul_left h2 (norm_pos_iff.mpr ht0)
  -- the literal
  have h7 := small7_le hw'le _ hsm
  rw [eval_normalize, eval_sub, eval_padC, eval_padC, eval_ofNest2'] at h7
  have e : evN2 (w' 0) (w' 18) (w' 3) (w' 4) (w' 5) (w' 6) (w' 7) (w' 19) (parseN2 s) =
      evN2 (t * ηa + X) (hessDet (t * ηa) (1 + t * ηb) (t * ηd) X Y) ηa ηb ηd ηB ηC 0
        (parseN2 s) := by
    rw [hw', ph0, ph18, ph3, ph4, ph5, ph6, ph7, ph19]
  rw [e] at h7
  have e2 : evN2 (t * ηa + X) (hessDet (t * ηa) (1 + t * ηb) (t * ηd) X Y) ηa ηb ηd ηB ηC 0
      (parseN2 s) = eval w' (T.filter fun t => deg5 t.1 == 1) -
        (eval w' (T.filter fun t => deg5 t.1 == 1) -
          evN2 (t * ηa + X) (hessDet (t * ηa) (1 + t * ηb) (t * ηd) X Y) ηa ηb ηd ηB ηC 0
            (parseN2 s)) := by ring
  rw [e2]
  calc _ ≤ max ‖t‖ 7⁻¹ := nsub (hlin.trans (le_max_left _ _)) (h7.trans (le_max_right _ _))
    _ < 1 := max_lt ht (by norm_num)

end NahmDR.Con24.UC
