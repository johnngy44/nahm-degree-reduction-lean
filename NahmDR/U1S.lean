import NahmDR.DU14
import NahmDR.Int14S
import NahmDR.Thm163
import NahmDR.DU76Chk
import NahmDR.DU76R1
import NahmDR.DU76R2
import NahmDR.DU76R3
import NahmDR.DU76R4
import NahmDR.DU76R5

/-!
# Row U1.simple.int: the 76 uncovered simple residues with an integral scalar (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14,
Propositions 14.7 and 14.13, at the 76 uncovered residues of the simple-root stratum, with
integral shifts `B, C`, an integral scalar `r` and four global units.

* Proposition 14.7 (`Int14.no_small_int'` with the census `mats76`): every place has a unit
  determinant.
* The 368 curve fibres among the `76 · 343` fibres are fibres of Theorem 16.3 (`T163.thm163`).
* The 32 five-point fibres: at least five places would carry all five determinant-unit points,
  and the norms of `X` and `1 + X` exclude this (`five_card`, `Five76.five_norm`).
* Every other fibre is taken by a word of moves `S, J, T₁` to a fibre of one of five
  representatives (`transOK`, `T163.kf_word`), where the census `DU14.fibOK` gives at most four
  points (`kf_census`).

`finrank_le_four_int76`: `[K : ℚ] ≤ 4`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace NahmDR.U1S

open FPoly BPoly Elim14 Kap14 NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Asm22
  NahmDR.DU14

/-! ## The census at the representatives -/

theorem reps5_ok : reps5.all (fun r => matOKx r.1 r.2.1 r.2.2) = true := by
  first
    | (simp only [reps5, List.all_cons, List.all_nil, cen76_1, cen76_2, cen76_3, cen76_4, cen76_5,
        Bool.and_true, Bool.true_and, Bool.and_self]; done)
    | (show (matOKx 0 1 1 && (matOKx 0 1 2 && (matOKx 0 1 3 && (matOKx 0 2 1 &&
          (matOKx 0 6 0 && true))))) = true
       rw [cen76_1, cen76_2, cen76_3, cen76_4, cen76_5]
       try rfl)

/-- A census fibre of `matOKx`. -/
theorem fib_of_matx {a0 b0 d0 : ZMod 7} (h : matOKx a0 b0 d0 = true) {B0 C0 r0 : ℕ}
    (hB : B0 < 7) (hC : C0 < 7) (hr : r0 < 7)
    (hex : exFib (a0, b0, d0, (B0 : ZMod 7), (C0 : ZMod 7), (r0 : ZMod 7)) = false) :
    fibOK (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cR))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cAG))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cJ2))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cVG))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cJ3)) (Dbp a0 b0 d0)
      (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7)) (r0 : ZMod 7) = true := by
  simp only [matOKx, List.all_eq_true, List.mem_range] at h
  have h' := h B0 hB C0 hC r0 hr
  rw [hex, Bool.false_or] at h'
  exact h'

/-- The transport of a fibre which is not excluded. -/
theorem trans_of {M : Cen14J.CMat} (hM : M ∈ mats76) {B0 C0 r0 : ℕ} (hB : B0 < 7)
    (hC : C0 < 7) (hr : r0 < 7)
    (hex : exFib ((M.a : ZMod 7), (M.b : ZMod 7), (M.d : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7),
      (r0 : ZMod 7)) = false) :
    ∃ v' : Sec16.R6, Sec16.applyWordL (wordOf M.a M.b M.d).toList ((M.a : ZMod 7), (M.b : ZMod 7),
        (M.d : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7), (r0 : ZMod 7)) = some v' ∧
      (v'.1, v'.2.1, v'.2.2.1) ∈ reps5 ∧ exFib v' = false := by
  have h0 : transOK = true := transOK_ok
  simp only [transOK, List.all_eq_true, List.mem_range] at h0
  have h := h0 M hM B0 hB C0 hC r0 hr
  rw [hex, Bool.false_or] at h
  split at h
  · rename_i v' hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    exact ⟨v', hw, h.1, h.2⟩
  · exact absurd h Bool.false_ne_true

/-! ## Determinant-unit points -/

/-- **At most four determinant-unit points** at a census fibre of `matOKx` (as `DU14.du_card`). -/
theorem du_cardx {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {a0 b0 d0 B0 C0 r0 : ℕ} (hB0 : B0 < 7) (hC0 : C0 < 7) (hr0 : r0 < 7)
    (ca : ‖a - a0‖ < 1) (cb : ‖b - b0‖ < 1) (cd : ‖d - d0‖ < 1) (cB : ‖B - B0‖ < 1)
    (cC : ‖C - C0‖ < 1) (cr : ‖r - r0‖ < 1)
    (hmat : matOKx (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hex : exFib ((a0 : ZMod 7), (b0 : ZMod 7), (d0 : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7),
      (r0 : ZMod 7)) = false)
    (x y X Y : ι → C7) (hpt : ∀ i, PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) :
    Fintype.card ι ≤ 4 := by
  classical
  have hf : Function.Injective fun i => (res (X i), res (Y i)) := by
    intro i j hij
    have e1 : res (X i) = res (X j) := congrArg Prod.fst hij
    have e2 : res (Y i) = res (Y j) := congrArg Prod.snd hij
    have P := hpt i
    have Q := hpt j
    have nXX : ‖X j - X i‖ < 1 := by
      rw [norm_sub_rev]
      exact close_of_res P.uX.le Q.uX.le e1
    have nYY : ‖Y j - Y i‖ < 1 := by
      rw [norm_sub_rev]
      exact close_of_res P.uY.le Q.uY.le e2
    have dx : x j - x i = (X j - X i) * (1 - x i) * (1 - x j) := by
      linear_combination (-(1 - x i)) * Q.hXx + (1 - x j) * P.hXx
    have dy : y j - y i = (Y j - Y i) * (1 - y i) * (1 - y j) := by
      linear_combination (-(1 - y i)) * Q.hYy + (1 - y j) * P.hYy
    have ndx : ‖x j - x i‖ < 1 := by
      rw [dx, norm_mul, norm_mul, P.u1x, Q.u1x, mul_one, mul_one]
      exact nXX
    have ndy : ‖y j - y i‖ < 1 := by
      rw [dy, norm_mul, norm_mul, P.u1y, Q.u1y, mul_one, mul_one]
      exact nYY
    obtain ⟨ex, ey⟩ := Unit22.unit_unique hm ha hb hd P.ux P.u1x P.uy P.u1y P.hXx P.hYy P.E1
      P.E2 Q.E1 Q.E2 (hDu i) ndx ndy
    exact (hinj j i ex ey).symm
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hf]
  refine fib_card φκ (fib_of_matx hmat hB0 hC0 hr0 hex) _ fun z hz => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
  have P := hpt i
  exact point_facts ca cb cd cB cC cr P.uX P.uX1 P.uY P.uY1 (hDu i) (Psi_one P.h1)
    (Psi_zero (P.hl 2 (by decide))) (Psi_zero (P.hl 3 (by decide)))
    (Psi_zero (P.hl 4 (by decide))) (RK_res P.uX.le) (RK_res P.uY.le)

/-- **The five-point fibres.** At a fibre passing the five-point check, if the products of `X`
and of `1 + X` over the points are `±1` (the norms of global units), there are at most four
points. -/
theorem five_card {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {a0 b0 d0 B0 C0 r0 : ℕ} (ca : ‖a - a0‖ < 1) (cb : ‖b - b0‖ < 1) (cd : ‖d - d0‖ < 1)
    (cB : ‖B - B0‖ < 1) (cC : ‖C - C0‖ < 1) (cr : ‖r - r0‖ < 1)
    (hfive : fiveOK (fibL (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7) (C0 : ZMod 7)
      (r0 : ZMod 7)) = true)
    (x y X Y : ι → C7) (hpt : ∀ i, PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1)
    (nX : ∏ i, X i = 1 ∨ ∏ i, X i = -1) (nX1 : ∏ i, (1 + X i) = 1 ∨ ∏ i, (1 + X i) = -1) :
    Fintype.card ι ≤ 4 := by
  classical
  have hf : Function.Injective fun i => (res (X i), res (Y i)) := by
    intro i j hij
    have e1 : res (X i) = res (X j) := congrArg Prod.fst hij
    have e2 : res (Y i) = res (Y j) := congrArg Prod.snd hij
    have P := hpt i
    have Q := hpt j
    have nXX : ‖X j - X i‖ < 1 := by
      rw [norm_sub_rev]
      exact close_of_res P.uX.le Q.uX.le e1
    have nYY : ‖Y j - Y i‖ < 1 := by
      rw [norm_sub_rev]
      exact close_of_res P.uY.le Q.uY.le e2
    have dx : x j - x i = (X j - X i) * (1 - x i) * (1 - x j) := by
      linear_combination (-(1 - x i)) * Q.hXx + (1 - x j) * P.hXx
    have dy : y j - y i = (Y j - Y i) * (1 - y i) * (1 - y j) := by
      linear_combination (-(1 - y i)) * Q.hYy + (1 - y j) * P.hYy
    have ndx : ‖x j - x i‖ < 1 := by
      rw [dx, norm_mul, norm_mul, P.u1x, Q.u1x, mul_one, mul_one]
      exact nXX
    have ndy : ‖y j - y i‖ < 1 := by
      rw [dy, norm_mul, norm_mul, P.u1y, Q.u1y, mul_one, mul_one]
      exact nYY
    obtain ⟨ex, ey⟩ := Unit22.unit_unique hm ha hb hd P.ux P.u1x P.uy P.u1y P.hXx P.hYy P.E1
      P.E2 Q.E1 Q.E2 (hDu i) ndx ndy
    exact (hinj j i ex ey).symm
  by_contra hcon
  have h5 : 5 ≤ Fintype.card ι := by omega
  obtain ⟨T, hT⟩ : ∃ T : Finset (κ7 × κ7),
      T = Finset.univ.image fun i => (res (X i), res (Y i)) := ⟨_, rfl⟩
  have hTc : T.card = Fintype.card ι := by
    rw [hT, Finset.card_image_of_injective _ hf, Finset.card_univ]
  have hon : ∀ z ∈ T, ∃ p ∈ fibL (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7)
      (C0 : ZMod 7) (r0 : ZMod 7), OnLeaf φκ z.1 z.2 p := by
    intro z hz
    rw [hT] at hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    have P := hpt i
    have hpf := point_facts ca cb cd cB cC cr P.uX P.uX1 P.uY P.uY1 (hDu i) (Psi_one P.h1)
      (Psi_zero (P.hl 2 (by decide))) (Psi_zero (P.hl 3 (by decide)))
      (Psi_zero (P.hl 4 (by decide))) (RK_res P.uX.le) (RK_res P.uY.le)
    try dsimp only at hpf
    obtain ⟨h1, h2, h3, hx, hx1, hy, hy1, hD, -⟩ := hpf
    exact solve_sound φκ h1 h2 h3 hx hx1 hy hy1 hD
  -- the residues of the products
  have rX : RK (∏ i, res (X i)) (∏ i, X i) := by
    have h := Finset.prod_induction (s := (Finset.univ : Finset ι)) (fun i => (res (X i), X i))
      (fun p : κ7 × C7 => RK p.1 p.2) (fun p q hp hq => RK.mul hp hq) RK.one
      (fun i _ => RK_res (hpt i).uX.le)
    simpa only [Prod.fst_prod, Prod.snd_prod] using h
  have rX1 : RK (∏ i, (1 + res (X i))) (∏ i, (1 + X i)) := by
    have h := Finset.prod_induction (s := (Finset.univ : Finset ι))
      (fun i => (1 + res (X i), 1 + X i)) (fun p : κ7 × C7 => RK p.1 p.2)
      (fun p q hp hq => RK.mul hp hq) RK.one (fun i _ => RK.one.add (RK_res (hpt i).uX.le))
    simpa only [Prod.fst_prod, Prod.snd_prod] using h
  have sgn : ∀ {z : κ7} {c : C7}, RK z c → (c = 1 ∨ c = -1) → (z = 1 ∨ z = -1) := by
    intro z c h hc
    rcases hc with rfl | rfl
    · exact Or.inl (Sec16.T163.rk_unique h RK.one)
    · exact Or.inr (Sec16.T163.rk_unique h RK.one.neg)
  -- the products over the points
  have hinjOn : Set.InjOn (fun i => (res (X i), res (Y i))) (Finset.univ : Finset ι) := by
    intro i _ j _ e
    exact hf e
  have pX : ∏ z ∈ T, z.1 = ∏ i, res (X i) := by
    rw [hT]
    exact Finset.prod_image (f := fun z : κ7 × κ7 => z.1) hinjOn
  have pX1 : ∏ z ∈ T, (1 + z.1) = ∏ i, (1 + res (X i)) := by
    rw [hT]
    exact Finset.prod_image (f := fun z : κ7 × κ7 => 1 + z.1) hinjOn
  have hφ : Function.Injective φκ := φκ.injective
  exact five_norm φκ hφ hfive T hon (by omega) (by rw [pX]; exact sgn rX nX)
    (by rw [pX1]; exact sgn rX1 nX1)

/-! ## The bound at a census fibre of a representative -/

variable {K : Type*} [Field K] [CharZero K]

/-- **The census bound under the facts `KFacts`.** -/
theorem kf_census [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K} {v : Sec16.R6}
    (F : Sec16.T163.KF a b d B C r x y v) (hmat : matOKx v.1 v.2.1 v.2.2.1 = true)
    (hex : exFib v = false) : Module.finrank ℚ K ≤ 4 := by
  obtain ⟨va, vb, vd, vB, vC, vr⟩ := v
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt, hDu⟩ := Sec16.T163.kfacts_places F
  have e1 := ZMod.natCast_zmod_val va
  have e2 := ZMod.natCast_zmod_val vb
  have e3 := ZMod.natCast_zmod_val vd
  have e4 := ZMod.natCast_zmod_val vB
  have e5 := ZMod.natCast_zmod_val vC
  have e6 := ZMod.natCast_zmod_val vr
  have hmat' : matOKx ((va.val : ℕ) : ZMod 7) ((vb.val : ℕ) : ZMod 7)
      ((vd.val : ℕ) : ZMod 7) = true := by
    rw [e1, e2, e3]
    exact hmat
  have hex' : exFib (((va.val : ℕ) : ZMod 7), ((vb.val : ℕ) : ZMod 7), ((vd.val : ℕ) : ZMod 7),
      ((vB.val : ℕ) : ZMod 7), ((vC.val : ℕ) : ZMod 7), ((vr.val : ℕ) : ZMod 7)) = false := by
    rw [e1, e2, e3, e4, e5, e6]
    exact hex
  have hcard := du_cardx (ι := K →ₐ[ℚ] PadicAlgCl 7) hm haC hbC hdC (ZMod.val_lt vB)
    (ZMod.val_lt vC) (ZMod.val_lt vr)
    (Sec16.T163.rk_close F.ra _ e1.symm) (Sec16.T163.rk_close F.rb _ e2.symm) (Sec16.T163.rk_close F.rd _ e3.symm)
    (Sec16.T163.rk_close F.rB _ e4.symm) (Sec16.T163.rk_close F.rC _ e5.symm) (Sec16.T163.rk_close F.rr _ e6.symm)
    hmat' hex' (fun σ => Ncap.emb σ x) (fun σ => Ncap.emb σ y)
    (fun σ => Ncap.emb σ (x / (1 - x))) (fun σ => Ncap.emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => Branch7.embedding_ext F.hgen hx hy) hDu
  rwa [Branch7.card_embeddings] at hcard

/-! ## Row U1.simple.int -/

set_option maxHeartbeats 2000000 in
/-- **Row U1.simple.int.** Let `K = ℚ(x, y)`, where `(x, y)` satisfies the Nahm equations
`(1 - x)^m = x^α y^β`, `(1 - y)^m = x^β y^δ` of the matrix `(a b; b d) = (α/m, β/m; β/m, δ/m)`,
with `m` prime to `7`, whose residue `(a₀, b₀, d₀)` modulo `7` is one of the 76 uncovered
residues of the simple-root stratum. Assume that the shifts `B, C` and the scalar `r = λ₁` are
`7`-integral, that `X = x/(1 - x)`, `1 + X`, `Y = y/(1 - y)`, `1 + Y` are global units, that
`D ≠ 0` and that `λ₂ = λ₃ = λ₄ = λ₅ = 0`. Then `[K : ℚ] ≤ 4`. -/
theorem finrank_le_four_int76 [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {m : ℕ} {α β δ : ℤ}
    (hm : Nat.Coprime 7 m) (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β)
    (hdq : dq * m = δ) {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hv : (a0, b0, d0) ∉ Graph7.coveredList ∧ Graph7.simpleStratum (a0, b0, d0))
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) (hr : ‖(rq : C7)‖ ≤ 1) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y))) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖Ncap.emb σ x‖ = 1 ∧ ‖Ncap.emb σ (1 - x)‖ = 1 ∧
      ‖Ncap.emb σ y‖ = 1 ∧ ‖Ncap.emb σ (1 - y)‖ = 1 := by
    intro σ
    have aX : ‖Ncap.emb σ (x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX σ
    have aX1 : ‖Ncap.emb σ (1 + x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX1 σ
    have aY : ‖Ncap.emb σ (y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY σ
    have aY1 : ‖Ncap.emb σ (1 + y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY1 σ
    have n1x : ‖Ncap.emb σ (1 - x)‖ = 1 := by
      have e : Ncap.emb σ (1 + x / (1 - x)) * Ncap.emb σ (1 - x) = 1 := by
        rw [← RingHom.map_mul (Ncap.emb σ), h1X1, RingHom.map_one (Ncap.emb σ)]
      have e2 := congrArg norm e
      rw [norm_mul, aX1, one_mul, norm_one] at e2
      exact e2
    have nx : ‖Ncap.emb σ x‖ = 1 := by
      have e : Ncap.emb σ (x / (1 - x)) * Ncap.emb σ (1 - x) = Ncap.emb σ x := by
        rw [← RingHom.map_mul (Ncap.emb σ), hXx]
      have e2 := congrArg norm e
      rw [norm_mul, aX, n1x, mul_one] at e2
      exact e2.symm
    have n1y : ‖Ncap.emb σ (1 - y)‖ = 1 := by
      have e : Ncap.emb σ (1 + y / (1 - y)) * Ncap.emb σ (1 - y) = 1 := by
        rw [← RingHom.map_mul (Ncap.emb σ), h1Y1, RingHom.map_one (Ncap.emb σ)]
      have e2 := congrArg norm e
      rw [norm_mul, aY1, one_mul, norm_one] at e2
      exact e2
    have ny : ‖Ncap.emb σ y‖ = 1 := by
      have e : Ncap.emb σ (y / (1 - y)) * Ncap.emb σ (1 - y) = Ncap.emb σ y := by
        rw [← RingHom.map_mul (Ncap.emb σ), hYy]
      have e2 := congrArg norm e
      rw [norm_mul, aY, n1y, mul_one] at e2
      exact e2.symm
    exact ⟨nx, n1x, ny, n1y⟩
  have hpt : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ
        (Ncap.emb σ x) (Ncap.emb σ y) (Ncap.emb σ (x / (1 - x))) (Ncap.emb σ (y / (1 - y))) :=
    fun σ => Thm221.pt_of aq bq dq Bq Cq rq hx1 hy1 E1 E2 hDK hl1 hl σ (hU σ)
  -- the parameters in `ℂ₇`
  have haC : (aq : C7) * m = α := by
    have h := congrArg (fun q : ℚ => (q : C7)) haq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbC : (bq : C7) * m = β := by
    have h := congrArg (fun q : ℚ => (q : C7)) hbq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdC : (dq : C7) * m = δ := by
    have h := congrArg (fun q : ℚ => (q : C7)) hdq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  -- the residues of the shifts and of the scalar
  obtain ⟨B0, hB0, cB⟩ := UCap.exists_res hB
  obtain ⟨C0, hC0, cC⟩ := UCap.exists_res hC
  obtain ⟨r0, hr0, cr⟩ := UCap.exists_res hr
  -- Proposition 14.7: every place has a unit determinant
  obtain ⟨M, hM, hMa, hMb, hMd⟩ := mat76_of ha0 hb0 hd0 hv
  have hb0z : (b0 : ZMod 7) ≠ 0 := by
    intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hb0] at h1
    exact hv.2.1 h1
  have hDu : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖hessDet (aq : C7) (bq : C7) (dq : C7)
      (Ncap.emb σ (x / (1 - x))) (Ncap.emb σ (y / (1 - y)))‖ = 1 :=
    fun σ => Int14.no_small_int' hm haC hbC hdC ha0 hb0 hd0 ca cb cd hb0z hMa hMb hMd
      (fun E hE => mats76_ent hM hE) (mats76_locOK hM) hB0 hC0 cB cC hr (hpt σ)
  -- the facts at the fibre
  have F : Sec16.T163.KFacts aq bq dq Bq Cq rq x y (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)
      (B0 : ZMod 7) (C0 : ZMod 7) (r0 : ZMod 7) :=
    { nahm := ⟨m, α, β, δ, hm, haq, hbq, hdq, E1, E2⟩
      hgen := hgen
      hx0 := fun h => gX.1 (by rw [h, zero_div])
      hy0 := fun h => gY.1 (by rw [h, zero_div])
      hx1 := hx1
      hy1 := hy1
      hD0 := hDK
      hl1 := hl1
      hl := hl
      hU := hU
      hDu := fun σ => by
        rw [Ncap.map_hessDet (Ncap.emb σ), map_ratCast (Ncap.emb σ), map_ratCast (Ncap.emb σ),
          map_ratCast (Ncap.emb σ)]
        exact hDu σ
      ra := RK.digit ca
      rb := RK.digit cb
      rd := RK.digit cd
      rB := RK.digit cB
      rC := RK.digit cC
      rr := RK.digit cr }
  -- the curve fibres: Theorem 16.3
  by_cases hc : ((a0 : ZMod 7), (b0 : ZMod 7), (d0 : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7),
      (r0 : ZMod 7)) ∈ Sec16.fibs428
  · exact Sec16.T163.thm163 ρ hc F
  -- the five-point fibres: the norms of `X` and `1 + X`
  by_cases h5 : ((a0 : ZMod 7), (b0 : ZMod 7), (d0 : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7),
      (r0 : ZMod 7)) ∈ five32
  · have h52 : five32.all (fun v => fiveOK (fibL v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1
        v.2.2.2.2.2)) = true := five32_ok
    have hfive' := List.all_eq_true.mp h52 _ h5
    have hfive : fiveOK (fibL (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7)
        (C0 : ZMod 7) (r0 : ZMod 7)) = true := hfive'
    have nX := Thm221.unit_prod_emb gX
    have nX1' := Thm221.unit_prod_emb gX1
    have nX1 : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + Ncap.emb σ (x / (1 - x))) = 1 ∨
        ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + Ncap.emb σ (x / (1 - x))) = -1 := by
      have ec : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, Ncap.emb σ (1 + x / (1 - x)) =
          ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + Ncap.emb σ (x / (1 - x))) :=
        Finset.prod_congr rfl fun σ _ => by rw [map_add (Ncap.emb σ), map_one (Ncap.emb σ)]
      rw [ec] at nX1'
      exact nX1'
    have hcard := five_card (ι := K →ₐ[ℚ] PadicAlgCl 7) hm haC hbC hdC ca cb cd cB cC cr hfive
      (fun σ => Ncap.emb σ x) (fun σ => Ncap.emb σ y) (fun σ => Ncap.emb σ (x / (1 - x)))
      (fun σ => Ncap.emb σ (y / (1 - y))) hpt
      (fun σ τ hx hy => Branch7.embedding_ext hgen hx hy) hDu nX nX1
    rwa [Branch7.card_embeddings] at hcard
  -- every other fibre: transport to a representative and the census there
  have hex : exFib ((a0 : ZMod 7), (b0 : ZMod 7), (d0 : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7),
      (r0 : ZMod 7)) = false := by
    simp only [exFib, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨hc, h5⟩
  have hexM : exFib ((M.a : ZMod 7), (M.b : ZMod 7), (M.d : ZMod 7), (B0 : ZMod 7),
      (C0 : ZMod 7), (r0 : ZMod 7)) = false := by
    rw [hMa, hMb, hMd]
    exact hex
  obtain ⟨v', hw, hrep, hex'⟩ := trans_of hM hB0 hC0 hr0 hexM
  have FM : Sec16.T163.KF aq bq dq Bq Cq rq x y ((M.a : ZMod 7), (M.b : ZMod 7), (M.d : ZMod 7),
      (B0 : ZMod 7), (C0 : ZMod 7), (r0 : ZMod 7)) := by
    rw [hMa, hMb, hMd]
    exact F
  obtain ⟨a', b', d', B', C', r', x', y', F'⟩ :=
    Sec16.T163.kf_word _ _ _ hw aq bq dq Bq Cq rq x y FM
  have hmat := List.all_eq_true.mp reps5_ok _ hrep
  exact kf_census F' hmat hex'

end NahmDR.U1S
