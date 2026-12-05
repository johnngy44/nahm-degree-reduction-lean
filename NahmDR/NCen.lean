import NahmDR.NC
import NahmDR.DUZ

/-!
# The census of row `E1b.n.int`: semantics

`fib_of_matn`, `du_cardn`, `kf_censusN` are `DUZ.fib_of_matz`, `DUZ.du_cardz`,
`DUZ.kf_censusz` with `matOKn` and the exclusions `exFibN`. For the cubic fibres:
`res_injective` (different places have different residue points, as in `DUZ.du_cardz`) and
`leaf_of_pt` (the residue point of a place lies on a leaf of the stripped elimination).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace NahmDR.NInt

open FPoly BPoly Elim14 Kap14 NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Asm22
  NahmDR.DU14 NahmDR.DUZ

/-! ## Residue points -/

/-- **Different places have different residue points** (Hensel uniqueness at a unit
determinant, `Unit22.unit_unique`). -/
theorem res_injective {ι : Type*} {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (x y X Y : ι → C7) (hpt : ∀ i, PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) :
    Function.Injective fun i => (res (X i), res (Y i)) := by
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

/-- **The residue point of a place lies on a leaf** of the stripped elimination. -/
theorem leaf_of_pt {m : ℕ} {α β δ : ℤ} {a b d B C r : C7} {a0 b0 d0 B0 C0 r0 : ℕ}
    (ca : ‖a - a0‖ < 1) (cb : ‖b - b0‖ < 1) (cd : ‖d - d0‖ < 1) (cB : ‖B - B0‖ < 1)
    (cC : ‖C - C0‖ < 1) (cr : ‖r - r0‖ < 1) {x y X Y : C7}
    (P : PtFacts a b d B C r m α β δ x y X Y) (hDu : ‖hessDet a b d X Y‖ = 1) :
    ∃ p ∈ leavesZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7) (C0 : ZMod 7)
      (r0 : ZMod 7), OnLeaf φκ (res X) (res Y) p := by
  obtain ⟨h1, h2, h3, hx, hx1, hy, hy1, hD, -⟩ := point_facts ca cb cd cB cC cr P.uX P.uX1
    P.uY P.uY1 hDu (Psi_one P.h1) (Psi_zero (P.hl 2 (by decide)))
    (Psi_zero (P.hl 3 (by decide))) (Psi_zero (P.hl 4 (by decide))) (RK_res P.uX.le)
    (RK_res P.uY.le)
  exact solve_sound φκ (ev2_stripD φκ hD 6 _ h1) (ev2_stripD φκ hD 6 _ h2)
    (ev2_stripD φκ hD 6 _ h3) hx hx1 hy hy1 hD

/-! ## The census -/

/-- A census fibre of `matOKn`. -/
theorem fib_of_matn {a0 b0 d0 : ZMod 7} (h : matOKn a0 b0 d0 = true) {B0 C0 r0 : ℕ}
    (hB : B0 < 7) (hC : C0 < 7) (hr : r0 < 7)
    (hex : exFibN (a0, b0, d0, (B0 : ZMod 7), (C0 : ZMod 7), (r0 : ZMod 7)) = false) :
    fibOKz a0 d0 (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cR))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cAG))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cJ2))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cVG))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cJ3)) (Dbp a0 b0 d0)
      (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7)) (r0 : ZMod 7) = true := by
  simp only [matOKn, List.all_eq_true, List.mem_range] at h
  have h' := h B0 hB C0 hC r0 hr
  rw [hex, Bool.false_or] at h'
  exact h'

/-- **At most four determinant-unit points** at a census fibre of `matOKn` (`DUZ.du_cardz`). -/
theorem du_cardn {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {a0 b0 d0 B0 C0 r0 : ℕ} (hB0 : B0 < 7) (hC0 : C0 < 7) (hr0 : r0 < 7)
    (ca : ‖a - a0‖ < 1) (cb : ‖b - b0‖ < 1) (cd : ‖d - d0‖ < 1) (cB : ‖B - B0‖ < 1)
    (cC : ‖C - C0‖ < 1) (cr : ‖r - r0‖ < 1)
    (hmat : matOKn (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hex : exFibN ((a0 : ZMod 7), (b0 : ZMod 7), (d0 : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7),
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
  refine fib_cardz φκ (fib_of_matn hmat hB0 hC0 hr0 hex) _ fun z hz => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
  have P := hpt i
  exact point_facts ca cb cd cB cC cr P.uX P.uX1 P.uY P.uY1 (hDu i) (Psi_one P.h1)
    (Psi_zero (P.hl 2 (by decide))) (Psi_zero (P.hl 3 (by decide)))
    (Psi_zero (P.hl 4 (by decide))) (RK_res P.uX.le) (RK_res P.uY.le)

variable {K : Type*} [Field K] [CharZero K]

/-- **The census bound under the facts `KFacts`** (stripped equations, `exFibN` excluded). -/
theorem kf_censusN [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K} {v : Sec16.R6}
    (F : Sec16.T163.KF a b d B C r x y v) (hmat : matOKn v.1 v.2.1 v.2.2.1 = true)
    (hex : exFibN v = false) : Module.finrank ℚ K ≤ 4 := by
  obtain ⟨va, vb, vd, vB, vC, vr⟩ := v
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt, hDu⟩ := Sec16.T163.kfacts_places F
  have e1 := ZMod.natCast_zmod_val va
  have e2 := ZMod.natCast_zmod_val vb
  have e3 := ZMod.natCast_zmod_val vd
  have e4 := ZMod.natCast_zmod_val vB
  have e5 := ZMod.natCast_zmod_val vC
  have e6 := ZMod.natCast_zmod_val vr
  have hmat' : matOKn ((va.val : ℕ) : ZMod 7) ((vb.val : ℕ) : ZMod 7)
      ((vd.val : ℕ) : ZMod 7) = true := by
    rw [e1, e2, e3]
    exact hmat
  have hex' : exFibN (((va.val : ℕ) : ZMod 7), ((vb.val : ℕ) : ZMod 7), ((vd.val : ℕ) : ZMod 7),
      ((vB.val : ℕ) : ZMod 7), ((vC.val : ℕ) : ZMod 7), ((vr.val : ℕ) : ZMod 7)) = false := by
    rw [e1, e2, e3, e4, e5, e6]
    exact hex
  have hcard := du_cardn (ι := K →ₐ[ℚ] PadicAlgCl 7) hm haC hbC hdC (ZMod.val_lt vB)
    (ZMod.val_lt vC) (ZMod.val_lt vr)
    (Sec16.T163.rk_close F.ra _ e1.symm) (Sec16.T163.rk_close F.rb _ e2.symm) (Sec16.T163.rk_close F.rd _ e3.symm)
    (Sec16.T163.rk_close F.rB _ e4.symm) (Sec16.T163.rk_close F.rC _ e5.symm) (Sec16.T163.rk_close F.rr _ e6.symm)
    hmat' hex' (fun σ => Ncap.emb σ x) (fun σ => Ncap.emb σ y)
    (fun σ => Ncap.emb σ (x / (1 - x))) (fun σ => Ncap.emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => Branch7.embedding_ext F.hgen hx hy) hDu
  rwa [Branch7.card_embeddings] at hcard

end NahmDR.NInt
