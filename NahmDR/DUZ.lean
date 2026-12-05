import NahmDR.DUZDefs
import NahmDR.U1S

/-!
# The stripped census: semantics (zero coupling)

`DUZDefs`: at a determinant-unit point `D ≠ 0`, so a factorization `A = D · Q` (checked by
`stepOK`) gives `Q = 0` from `A = 0` (`ev2_stripD`); the census `fibOKz` on the stripped equations
bounds the points as `DU14.fib_card` (`fib_cardz`). `du_cardz`, `kf_censusz` are `U1S.du_cardx`,
`U1S.kf_census` with `matOKz`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace NahmDR.DUZ

open FPoly BPoly Elim14 Kap14 NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Asm22
  NahmDR.DU14

section Fib

variable {K : Type*} [Field K] (φ : ZMod 7 →+* K)

/-- **Stripping keeps the zeros** at a point with `D ≠ 0`. -/
theorem ev2_stripD {a0 d0 : ZMod 7} {D : BP} {x y : K} (hD : ev2 φ x y D ≠ 0) :
    ∀ (n : ℕ) (A : BP), ev2 φ x y A = 0 → ev2 φ x y (stripD a0 d0 D n A) = 0
  | 0, A, h => h
  | n + 1, A, h => by
    unfold stripD
    split_ifs with hc
    · apply ev2_stripD hD n
      unfold stepOK at hc
      have e := ev2_of_bzero φ x y hc
      rw [ev2_bsub, ev2_bmul, h, zero_sub, neg_eq_zero] at e
      exact (mul_eq_zero.mp e).resolve_left hD
    · exact h

/-- **The stripped fibre check bounds the points.** -/
theorem fib_cardz {a0 d0 : ZMod 7} {R AG J2 VG J3 D : BP} {v : ℕ → BP} {r0 : ZMod 7}
    (hchk : fibOKz a0 d0 R AG J2 VG J3 D v r0 = true) (T : Finset (K × K))
    (hT : ∀ z ∈ T, ev2 φ z.1 z.2 (F1 R D r0) = 0 ∧ ev2 φ z.1 z.2 (F2 J2 AG D r0) = 0 ∧
      ev2 φ z.1 z.2 (F3 J3 VG AG D r0) = 0 ∧ z.1 ≠ 0 ∧ 1 + z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ 1 + z.2 ≠ 0 ∧
      ev2 φ z.1 z.2 D ≠ 0 ∧
      ∀ (m s : FP) (G : BP), ev1 φ z.1 m = 0 → ev2 φ z.1 z.2 G = 0 →
        ev2 φ z.1 z.2 (evL m s G v c4) = 0) :
    T.card ≤ 4 := by
  have hsol : ∀ z ∈ T, ∃ p ∈ solve (stripD a0 d0 D 6 (F1 R D r0))
      (stripD a0 d0 D 6 (F2 J2 AG D r0)) (stripD a0 d0 D 6 (F3 J3 VG AG D r0)) D,
      OnLeaf φ z.1 z.2 p := by
    intro z hz
    obtain ⟨h1, h2, h3, hx, hx1, hy, hy1, hD, -⟩ := hT z hz
    exact solve_sound φ (ev2_stripD φ hD 6 _ h1) (ev2_stripD φ hD 6 _ h2)
      (ev2_stripD φ hD 6 _ h3) hx hx1 hy hy1 hD
  rw [fibOKz, Bool.or_eq_true] at hchk
  rcases hchk with h | h
  · exact card_le_of_boundOK φ h T hsol
  · refine card_le_of_boundOK φ h T fun z hz => ?_
    exact refine4_sound φ (hT z hz).2.2.2.2.2.2.2.2 (hsol z hz)

end Fib

/-! ## The census -/

/-- A census fibre of `matOKz`. -/
theorem fib_of_matz {a0 b0 d0 : ZMod 7} (h : matOKz a0 b0 d0 = true) {B0 C0 r0 : ℕ}
    (hB : B0 < 7) (hC : C0 < 7) (hr : r0 < 7)
    (hex : U1S.exFib (a0, b0, d0, (B0 : ZMod 7), (C0 : ZMod 7), (r0 : ZMod 7)) = false) :
    fibOKz a0 d0 (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cR))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cAG))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cJ2))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cVG))
      (stage2 (B0 : ZMod 7) (C0 : ZMod 7) (stage1 a0 b0 d0 cJ3)) (Dbp a0 b0 d0)
      (vals4 a0 b0 d0 (B0 : ZMod 7) (C0 : ZMod 7)) (r0 : ZMod 7) = true := by
  simp only [matOKz, List.all_eq_true, List.mem_range] at h
  have h' := h B0 hB C0 hC r0 hr
  rw [hex, Bool.false_or] at h'
  exact h'

/-- **At most four determinant-unit points** at a census fibre of `matOKz` (as `DU14.du_card`). -/
theorem du_cardz {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {a0 b0 d0 B0 C0 r0 : ℕ} (hB0 : B0 < 7) (hC0 : C0 < 7) (hr0 : r0 < 7)
    (ca : ‖a - a0‖ < 1) (cb : ‖b - b0‖ < 1) (cd : ‖d - d0‖ < 1) (cB : ‖B - B0‖ < 1)
    (cC : ‖C - C0‖ < 1) (cr : ‖r - r0‖ < 1)
    (hmat : matOKz (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hex : U1S.exFib ((a0 : ZMod 7), (b0 : ZMod 7), (d0 : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7),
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
  refine fib_cardz φκ (fib_of_matz hmat hB0 hC0 hr0 hex) _ fun z hz => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
  have P := hpt i
  exact point_facts ca cb cd cB cC cr P.uX P.uX1 P.uY P.uY1 (hDu i) (Psi_one P.h1)
    (Psi_zero (P.hl 2 (by decide))) (Psi_zero (P.hl 3 (by decide)))
    (Psi_zero (P.hl 4 (by decide))) (RK_res P.uX.le) (RK_res P.uY.le)

variable {K : Type*} [Field K] [CharZero K]

/-- **The census bound under the facts `KFacts`** (stripped equations). -/
theorem kf_censusz [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K} {v : Sec16.R6}
    (F : Sec16.T163.KF a b d B C r x y v) (hmat : matOKz v.1 v.2.1 v.2.2.1 = true)
    (hex : U1S.exFib v = false) : Module.finrank ℚ K ≤ 4 := by
  obtain ⟨va, vb, vd, vB, vC, vr⟩ := v
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt, hDu⟩ := Sec16.T163.kfacts_places F
  have e1 := ZMod.natCast_zmod_val va
  have e2 := ZMod.natCast_zmod_val vb
  have e3 := ZMod.natCast_zmod_val vd
  have e4 := ZMod.natCast_zmod_val vB
  have e5 := ZMod.natCast_zmod_val vC
  have e6 := ZMod.natCast_zmod_val vr
  have hmat' : matOKz ((va.val : ℕ) : ZMod 7) ((vb.val : ℕ) : ZMod 7)
      ((vd.val : ℕ) : ZMod 7) = true := by
    rw [e1, e2, e3]
    exact hmat
  have hex' : U1S.exFib (((va.val : ℕ) : ZMod 7), ((vb.val : ℕ) : ZMod 7), ((vd.val : ℕ) : ZMod 7),
      ((vB.val : ℕ) : ZMod 7), ((vC.val : ℕ) : ZMod 7), ((vr.val : ℕ) : ZMod 7)) = false := by
    rw [e1, e2, e3, e4, e5, e6]
    exact hex
  have hcard := du_cardz (ι := K →ₐ[ℚ] PadicAlgCl 7) hm haC hbC hdC (ZMod.val_lt vB)
    (ZMod.val_lt vC) (ZMod.val_lt vr)
    (Sec16.T163.rk_close F.ra _ e1.symm) (Sec16.T163.rk_close F.rb _ e2.symm) (Sec16.T163.rk_close F.rd _ e3.symm)
    (Sec16.T163.rk_close F.rB _ e4.symm) (Sec16.T163.rk_close F.rC _ e5.symm) (Sec16.T163.rk_close F.rr _ e6.symm)
    hmat' hex' (fun σ => Ncap.emb σ x) (fun σ => Ncap.emb σ y)
    (fun σ => Ncap.emb σ (x / (1 - x))) (fun σ => Ncap.emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => Branch7.embedding_ext F.hgen hx hy) hDu
  rwa [Branch7.card_embeddings] at hcard

end NahmDR.DUZ
