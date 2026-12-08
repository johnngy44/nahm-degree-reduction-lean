import NahmDR.Sec165
import NahmDR.TPoleCurL
import NahmDR.TPoleCurOn

/-!
# Theorem 11.16: the curve fibres `X + Y + 1 = 0` at every depth

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.26. At
the inverse residue `(1, 0, 0)` and the nine fibres `(J̄, K̄, 3)` of `TPoleCurOn.fibs9` the residue
point of a determinant-unit place lies on `X + Y + 1 = 0` (`on_curveT`). Retract the parameters
onto the exact locus (`TPoleCurDefs.lean`); the normal coordinates are

* line family: `n₁ = d`, `n₂ = C - B - 1/2`, `n₃ = b`, `n₄ = 12 r - 1`;
* isolated points: `n₁ = d`, `n₂ = B - bq`, `n₃ = C - cq`, `n₄ = 12 r - 1`.

Here `d ≠ 0`; let `s` be the first normal coordinate of the largest norm. If
`‖X + Y + 1‖ < ‖d‖` at every place (Lemma 11.15 (b): `‖X + Y + 1‖ ≤ 7^{-(T+1)}` and
`‖d‖ = 7^{-T}`), the transverse coordinate `ω = (X + Y + 1)/s` is small, and the census with
`ω = 0` (`Sec16.normal_dirZ`) says that `T = X + 1` is congruent to a number `t₀` that depends
only on the direction `(nᵢ/s)` modulo `7`. The direction is the same at all places, so any two
places have the same residues of `X` and `Y`, and the determinant is a unit: there is at most
one place (`z_card`, as `Sec16.card_p0`).

* `on_curveT`: the residue point lies on `X + Y + 1 = 0`.
* `z_point`, `z_card`: the census at a place and the count, for a family in the chart
  `X = T - 1`, `Ω = X + Y + 1`.
* `rep_TL`, `card_TL`: the line family; `rep_TI`, `card_TI`: an isolated point.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Sec16

namespace NahmDR.TPoleCur

/-! ## The residue point lies on the curve -/

theorem ev2_gT (x y : Kap14.κ7) : BPoly.ev2 Kap14.φκ x y gT = x + y + 1 := by
  rw [gT, BPoly.ev2_badd, BPoly.ev2_badd, DU14.ev2_monXY, DU14.ev2_monXY, DU14.ev2_monXY,
    map_one]
  ring

theorem ev2_uT (c : ZMod 7) (x y : Kap14.κ7) :
    BPoly.ev2 Kap14.φκ x y (uT c) = Kap14.φκ c * y ^ 2 * ((1 + x) * (1 + x)) := by
  rw [uT, oneX, BPoly.ev2_bmul, BPoly.ev2_bmul, BPoly.ev2_badd, DU14.ev2_monXY, DU14.ev2_monXY,
    DU14.ev2_monXY, map_one]
  ring

/-- **The residue point of a determinant-unit place lies on `X + Y + 1 = 0`** when
`F₀ ≡ c Y² (1 + X)² (X + Y + 1)` at the fibre `(1, 0, 0, B₀, C₀, 3)`. -/
theorem on_curveT {B0 C0 : ℕ} {c : ZMod 7} (hc : c ≠ 0) (hchk : onCurveT B0 C0 c = true)
    {a b d B C r X Y : C7} (ca : ‖a - 1‖ < 1) (cb : ‖b‖ < 1) (cd : ‖d‖ < 1)
    (cB : ‖B - (B0 : C7)‖ < 1) (cC : ‖C - (C0 : C7)‖ < 1) (cr : ‖r - 3‖ < 1) (nX : ‖X‖ = 1)
    (n1X : ‖1 + X‖ = 1) (nY : ‖Y‖ = 1) (n1Y : ‖1 + Y‖ = 1) (nD : ‖hessDet a b d X Y‖ = 1)
    (h1 : lam a b d B C X Y 1 = r) (hl : ∀ j ∈ [2, 3, 4, 5], lam a b d B C X Y j = 0) :
    ‖X + Y + 1‖ < 1 := by
  have z0 : ∀ z : C7, ‖z‖ < 1 → ‖z - ((0 : ℕ) : C7)‖ < 1 := by
    intro z hz
    rw [Nat.cast_zero, sub_zero]
    exact hz
  have ca' : ‖a - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_one]
    exact ca
  have cr' : ‖r - ((3 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_ofNat]
    exact cr
  have rX := Kap14.RK_res nX.le
  have rY := Kap14.RK_res nY.le
  have pf := DU14.point_facts ca' (z0 b cb) (z0 d cd) cB cC cr' nX n1X nY
    n1Y nD (Asm22.Psi_one h1) (Asm22.Psi_zero (hl 2 (by decide)))
    (Asm22.Psi_zero (hl 3 (by decide))) (Asm22.Psi_zero (hl 4 (by decide))) rX rY
  have hF : BPoly.ev2 Kap14.φκ (Kap14.res X) (Kap14.res Y) (DU14.F1 (DU14.stage2 (B0 : ZMod 7)
      (C0 : ZMod 7) (DU14.stage1 ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)
        DU14.cR)) (DU14.Dbp ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7))
      ((3 : ℕ) : ZMod 7)) = 0 := pf.1
  have hz := BPoly.ev2_of_bzero Kap14.φκ (Kap14.res X) (Kap14.res Y) hchk
  rw [BPoly.ev2_bsub, hF, zero_sub, neg_eq_zero, BPoly.ev2_bmul, ev2_uT, ev2_gT] at hz
  have hy0 : Kap14.res Y ≠ 0 := rY.ne_zero nY
  have h1x : (1 : Kap14.κ7) + Kap14.res X ≠ 0 := (Kap14.RK.one.add rX).ne_zero n1X
  have hc0 : Kap14.φκ c ≠ 0 := by
    intro h
    exact hc ((ZMod.castHom_injective Kap14.κ7) (h.trans (map_zero Kap14.φκ).symm))
  have hG0 : Kap14.res X + Kap14.res Y + 1 = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · exfalso
      exact mul_ne_zero (mul_ne_zero hc0 (pow_ne_zero 2 hy0)) (mul_ne_zero h1x h1x) h
    · exact h
  have hR := (rX.add rY).add Kap14.RK.one
  exact hR.eq_zero_iff.mp hG0

/-- The constants of `fibs9` are not `0`, and the fibres are checked. -/
theorem fibs9_spec {B0 C0 cn : ℕ} (h : (B0, C0, cn) ∈ fibs9) :
    ((cn : ℕ) : ZMod 7) ≠ 0 ∧ onCurveT B0 C0 ((cn : ℕ) : ZMod 7) = true := by
  have h2 : onCurveT B0 C0 ((cn : ℕ) : ZMod 7) = true :=
    List.all_eq_true.mp onT_all (B0, C0, cn) h
  refine ⟨?_, h2⟩
  have hcn : cn = 2 ∨ cn = 6 ∨ cn = 4 ∨ cn = 3 := by
    unfold fibs9 at h
    simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil,
      or_false] at h
    omega
  rcases hcn with rfl | rfl | rfl | rfl <;> decide

/-! ## The census at a place, and the count -/

/-- **The census with `ω = 0` at a place**, for a family in the chart `X = T - 1`,
`Ω = X + Y + 1`: with a scale `s` such that `‖X + Y + 1‖ < ‖s‖`, the derivation of the direction
`(nᵢ/s)` announces a residue `t₀`, and `X + 1 ≡ t₀`. -/
theorem z_point {F : Fam16} (hchk : famChk F = true) {a0 f0 : ℕ}
    (hfib : fibChkZ true (famG F) (famDc F) a0 f0 = true) {m : ℕ} {α β δ : ℤ}
    {a b d B C r x y X Y : C7} (P : Asm22.PtFacts a b d B C r m α β δ x y X Y)
    (hD : ‖hessDet a b d X Y‖ = 1) {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1)
    (hZ : ‖X + Y + 1‖ < ‖s‖) {a' f' th n1 n2 n3 : C7}
    (hrep : ∀ W z1 z2 z3 z4 : C7, ChartRep16 F (Norm22.wN (X + 1) W s z1 z2 z3 z4 th a' f'
      (Y + (X + 1)) n1 n2 n3) a b d B C r X Y)
    (ha' : ‖a'‖ ≤ 1) (hf' : ‖f'‖ ≤ 1) (ca : ‖a' - (a0 : C7)‖ < 1) (cf : ‖f' - (f0 : C7)‖ < 1)
    {c1 c2 c3 c4 : ℕ} (k1 : ‖n1 / s - (c1 : C7)‖ < 1) (k2 : ‖n2 / s - (c2 : C7)‖ < 1)
    (k3 : ‖n3 / s - (c3 : C7)‖ < 1) (k4 : ‖th / s - (c4 : C7)‖ < 1)
    (hdir : Norm22.IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, ptZ true F a0 f0 c1 c2 c3 c4 = some t0 ∧ ‖X + 1 - (t0 : C7)‖ < 1 := by
  have hT : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact P.uX1
  have hT0 : X + 1 ≠ 0 := by
    intro e
    rw [e, norm_zero] at hT
    exact absurd hT zero_ne_one
  obtain ⟨W, hWd⟩ : ∃ W : C7, W = (X + 1)⁻¹ := ⟨_, rfl⟩
  have hTW : (X + 1) * W = 1 := by
    rw [hWd]
    exact mul_inv_cancel₀ hT0
  have hom : ‖(Y + (X + 1)) / s‖ < 1 := by
    have e : Y + (X + 1) = X + Y + 1 := by ring
    rw [norm_div, e, div_lt_one (norm_pos_iff.mpr hs0)]
    exact hZ
  have hU : ∀ w : ℕ → C7, w 0 = X + 1 → ‖eval w (Norm22.unit1 true)‖ = 1 := by
    intro w hw0
    rw [Norm22.eval_unit1_true, hw0, add_sub_cancel_right]
    exact P.uX
  have hD0 : hessDet a b d X Y ≠ 0 := P.hD0
  have hP1 : eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3 := by
    rw [psiLit_val hD0 (by simp), Asm22.Psi_one P.h1, mul_comm]
  have hPj : ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0 := by
    intro j hj
    have hj4 : j ∈ [1, 2, 3, 4] := List.mem_cons_of_mem _ hj
    have hj5 : j ∈ [2, 3, 4, 5] := by
      rcases List.mem_cons.mp hj with h | h
      · rw [h]
        decide
      rcases List.mem_cons.mp h with h | h
      · rw [h]
        decide
      rw [List.mem_singleton.mp h]
      decide
    rw [psiLit_val hD0 hj4]
    exact Asm22.Psi_zero (P.hl j hj5)
  exact normal_dirZ hchk hfib (hrep W (n1 / s) (n2 / s) (n3 / s) (th / s)) hTW hT hU ha' hf'
    hs0 hs hom (Norm22.sc_div hs0) (Norm22.sc_div hs0) (Norm22.sc_div hs0) (Norm22.sc_div hs0)
    (Norm22.sc_div hs0) ca cf k1 k2 k3 k4 hD hP1 hPj hdir

/-- **At most one determinant-unit place**, for a family in the chart `X = T - 1`,
`Ω = X + Y + 1` with rational normal coordinates `n₁ ≠ 0, n₂, n₃, n₄`, when
`‖X + Y + 1‖ < ‖n₁‖` at every place. -/
theorem z_card {F : Fam16} (hchk : famChk F = true) {a0 f0 : ℕ}
    (hfib : fibChkZ true (famG F) (famDc F) a0 f0 = true) {ι : Type*} [Fintype ι] {m : ℕ}
    {α β δ : ℤ} (hm : Nat.Coprime 7 m) {a b d B C r : C7} (ha : a * m = α) (hb : b * m = β)
    (hd : d * m = δ) (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) {a' f' th n1 n2 n3 : C7}
    (q1 : Lemma223.IsRat n1) (q2 : Lemma223.IsRat n2) (q3 : Lemma223.IsRat n3)
    (q4 : Lemma223.IsRat th) (h10 : n1 ≠ 0) (s1 : ‖n1‖ < 1) (s2 : ‖n2‖ < 1) (s3 : ‖n3‖ < 1)
    (s4 : ‖th‖ < 1)
    (hrep : ∀ (i : ι) (W s z1 z2 z3 z4 : C7), ChartRep16 F (Norm22.wN (X i + 1) W s z1 z2 z3 z4
      th a' f' (Y i + (X i + 1)) n1 n2 n3) a b d B C r (X i) (Y i))
    (ha' : ‖a'‖ ≤ 1) (hf' : ‖f'‖ ≤ 1) (ca : ‖a' - (a0 : C7)‖ < 1) (cf : ‖f' - (f0 : C7)‖ < 1)
    (hZ : ∀ i, ‖X i + Y i + 1‖ < ‖n1‖) : Fintype.card ι ≤ 1 := by
  obtain ⟨s, c1, c2, c3, c4, qs, hs0, hs, b1, b2, b3, b4, k1, k2, k3, k4, hdir⟩ :=
    select_dir' q1 q2 q3 q4 (Or.inl h10) s1 s2 s3 s4
  refine Fintype.card_le_one_iff.mpr fun i j => ?_
  have P := hpt i
  have Q := hpt j
  obtain ⟨t0, e0, hT⟩ := z_point hchk hfib Q (hDu j) hs0 hs (lt_of_lt_of_le (hZ j) b1)
    (fun W z1 z2 z3 z4 => hrep j W s z1 z2 z3 z4) ha' hf' ca cf k1 k2 k3 k4 hdir
  obtain ⟨t0', e0', hT'⟩ := z_point hchk hfib P (hDu i) hs0 hs (lt_of_lt_of_le (hZ i) b1)
    (fun W z1 z2 z3 z4 => hrep i W s z1 z2 z3 z4) ha' hf' ca cf k1 k2 k3 k4 hdir
  have et : t0 = t0' := Lemma223.same_pt e0 e0'
  rw [← et] at hT'
  have hTT : ‖(X j + 1) - (X i + 1)‖ < 1 := Lemma223.cg_trans hT (Lemma223.cg_symm hT')
  have nXX : ‖X j - X i‖ < 1 := by
    have e : X j - X i = (X j + 1) - (X i + 1) := by ring
    rw [e]
    exact hTT
  have hsZ : ∀ k, ‖X k + Y k + 1‖ < 1 := fun k => lt_trans (hZ k) s1
  have nYY : ‖Y j - Y i‖ < 1 := by
    have e : Y j - Y i = (X j + Y j + 1) + -(X i + Y i + 1) + -(X j - X i) := by ring
    rw [e]
    exact nlt_add (nlt_add (hsZ j) (by rw [norm_neg]; exact hsZ i))
      (by rw [norm_neg]; exact nXX)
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

/-! ## The line family -/

theorem famTL_X : famTL.X = sub Norm22.yT (cC 1) := by
  unfold famTL
  with_reducible rfl

theorem famTL_Yc : famTL.Yc = neg Norm22.yT := by
  unfold famTL
  with_reducible rfl

theorem famTL_a : famTL.a = add (cC 1) (mul Norm22.yF Norm22.y3) := by
  unfold famTL
  with_reducible rfl

theorem famTL_b : famTL.b = Norm22.y3 := by
  unfold famTL
  with_reducible rfl

theorem famTL_d : famTL.d = Norm22.y1 := by
  unfold famTL
  with_reducible rfl

theorem famTL_B : famTL.B = Norm22.yA := by
  unfold famTL
  with_reducible rfl

theorem famTL_C : famTL.C = add (add Norm22.yA (const nvC (1 / 2))) Norm22.y2 := by
  unfold famTL
  with_reducible rfl

theorem famTL_c1 : famTL.c1 = cC 12 := by
  unfold famTL
  with_reducible rfl

theorem famTL_c1r : famTL.c1r = add (cC 1) Norm22.y4 := by
  unfold famTL
  with_reducible rfl

theorem amHalf : algebraMap ℚ C7 (1 / 2) = 1 / 2 := by
  rw [map_div₀, map_one, Norm22.am2]

/-- **The line family at a place**: `T = X + 1`, the kept parameters `B, h`,
`Ω = Y + (X + 1)`, `n₁ = d`, `n₂ = C - B - 1/2`, `n₃ = b`, `n₄ = 12 r - 1`, and
`a = 1 + h b`. -/
theorem rep_TL (X Y W sc z1 z2 z3 z4 b d B C r h : C7) :
    ChartRep16 famTL (Norm22.wN (X + 1) W sc z1 z2 z3 z4 (12 * r - 1) B h (Y + (X + 1)) d
      (C - B - 1 / 2) b) (1 + h * b) b d B C r X Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [famTL_X, eval_sub, Norm22.ev_yT, Norm22.eval_cC, Nat.cast_one]
    ring
  · rw [famY, famTL_Yc, eval_add, eval_neg, Norm22.ev_yT, Norm22.ev_yO]
    ring
  · rw [famTL_a, eval_add, eval_mul, Norm22.eval_cC, Norm22.ev_yF, Norm22.ev_y3, Nat.cast_one]
  · rw [famTL_b, Norm22.ev_y3]
  · rw [famTL_d, Norm22.ev_y1]
  · rw [famTL_B, Norm22.ev_yA]
  · rw [famTL_C, eval_add, eval_add, Norm22.ev_yA, eval_const, Norm22.ev_y2, amHalf]
    ring
  · rw [famTL_c1r, famTL_c1, eval_add, Norm22.eval_cC, Norm22.eval_cC, ev_y4, Nat.cast_one,
      Nat.cast_ofNat]
    ring

/-- **At most one determinant-unit place on a fibre of the line family** (Theorem 11.16):
`a = 1 + h b` with `‖h‖ < 1`, `d ≠ 0`, `B ≡ B₀`, `C ≡ B + 1/2`, `r ≡ 1/12`, and
`‖X + Y + 1‖ < ‖d‖` at every place. -/
theorem card_TL {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r h : C7} (qb : Lemma223.IsRat b) (qd : Lemma223.IsRat d)
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ) (hab : a = 1 + h * b) (hh : ‖h‖ < 1)
    (cb : ‖b‖ < 1) (cd : ‖d‖ < 1) (hd0 : d ≠ 0) {B0 : ℕ} (hB0 : B0 < 7)
    (cB : ‖B - (B0 : C7)‖ < 1) (cC : ‖C - B - 1 / 2‖ < 1) (cr : ‖12 * r - 1‖ < 1)
    (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1)
    (hZ : ∀ i, ‖X i + Y i + 1‖ < ‖d‖) : Fintype.card ι ≤ 1 := by
  subst hab
  have hchk : famChk famTL = true := famChk_of_allZ famAllZ_TL
  have hmem : (B0, 0) ∈ fibsTL := by
    unfold fibsTL
    exact List.mem_map.mpr ⟨B0, List.mem_range.mpr hB0, rfl⟩
  have hfib : fibChkZ true (famG famTL) (famDc famTL) B0 0 = true :=
    fibChkZ_of_allZ famAllZ_TL hmem
  have qh : Lemma223.IsRat (1 / 2 : C7) := ⟨1 / 2, by norm_num⟩
  have q12 : Lemma223.IsRat (12 : C7) := ⟨12, by norm_num⟩
  have cf : ‖h - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact hh
  exact z_card hchk hfib hm ha hb hd x y X Y hpt hinj hDu qd ((qC.sub qB).sub qh) qb
    ((q12.mul qr).sub Lemma223.isRat_one) hd0 cd cC cb cr
    (fun i W s z1 z2 z3 z4 => rep_TL (X i) (Y i) W s z1 z2 z3 z4 b d B C r h)
    (int_of_cong cB) hh.le cB cf hZ

/-! ## The isolated points -/

theorem famTI_X (bq cq : ℚ) : (famTI bq cq).X = sub Norm22.yT (cC 1) := by
  unfold famTI
  with_reducible rfl

theorem famTI_Yc (bq cq : ℚ) : (famTI bq cq).Yc = neg Norm22.yT := by
  unfold famTI
  with_reducible rfl

theorem famTI_a (bq cq : ℚ) :
    (famTI bq cq).a = add (cC 1) (mul (mul Norm22.yF Norm22.yF) Norm22.y1) := by
  unfold famTI
  with_reducible rfl

theorem famTI_b (bq cq : ℚ) : (famTI bq cq).b = mul Norm22.yF Norm22.y1 := by
  unfold famTI
  with_reducible rfl

theorem famTI_d (bq cq : ℚ) : (famTI bq cq).d = Norm22.y1 := by
  unfold famTI
  with_reducible rfl

theorem famTI_B (bq cq : ℚ) : (famTI bq cq).B = add (const nvC bq) Norm22.y2 := by
  unfold famTI
  with_reducible rfl

theorem famTI_C (bq cq : ℚ) : (famTI bq cq).C = add (const nvC cq) Norm22.y3 := by
  unfold famTI
  with_reducible rfl

theorem famTI_c1 (bq cq : ℚ) : (famTI bq cq).c1 = cC 12 := by
  unfold famTI
  with_reducible rfl

theorem famTI_c1r (bq cq : ℚ) : (famTI bq cq).c1r = add (cC 1) Norm22.y4 := by
  unfold famTI
  with_reducible rfl

/-- **An isolated point at a place**: `T = X + 1`, the kept parameter `h`,
`Ω = Y + (X + 1)`, `n₁ = d`, `n₂ = B - bq`, `n₃ = C - cq`, `n₄ = 12 r - 1`, and
`a = 1 + h² d`, `b = h d`. -/
theorem rep_TI (bq cq : ℚ) (X Y W sc z1 z2 z3 z4 d B C r h : C7) :
    ChartRep16 (famTI bq cq) (Norm22.wN (X + 1) W sc z1 z2 z3 z4 (12 * r - 1) 0 h
      (Y + (X + 1)) d (B - algebraMap ℚ C7 bq) (C - algebraMap ℚ C7 cq))
      (1 + h * h * d) (h * d) d B C r X Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [famTI_X, eval_sub, Norm22.ev_yT, Norm22.eval_cC, Nat.cast_one]
    ring
  · rw [famY, famTI_Yc, eval_add, eval_neg, Norm22.ev_yT, Norm22.ev_yO]
    ring
  · rw [famTI_a, eval_add, eval_mul, eval_mul, Norm22.eval_cC, Norm22.ev_yF, Norm22.ev_y1,
      Nat.cast_one]
  · rw [famTI_b, eval_mul, Norm22.ev_yF, Norm22.ev_y1]
  · rw [famTI_d, Norm22.ev_y1]
  · rw [famTI_B, eval_add, eval_const, Norm22.ev_y2]
    ring
  · rw [famTI_C, eval_add, eval_const, Norm22.ev_y3]
    ring
  · rw [famTI_c1r, famTI_c1, eval_add, Norm22.eval_cC, Norm22.eval_cC, ev_y4, Nat.cast_one,
      Nat.cast_ofNat]
    ring

/-- **At most one determinant-unit place at an isolated exact point** (Theorem 11.16):
`a = 1 + h² d`, `b = h d` with `‖h‖ < 1`, `d ≠ 0`, `B ≡ bq`, `C ≡ cq`, `r ≡ 1/12`, and
`‖X + Y + 1‖ < ‖d‖` at every place. -/
theorem card_TI {bq cq : ℚ} (hall : famAllZ true (famTI bq cq) fibsTI = true) {ι : Type*}
    [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {a b d B C r h : C7}
    (qd : Lemma223.IsRat d) (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C)
    (qr : Lemma223.IsRat r) (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (hab : a = 1 + h * h * d) (hbd : b = h * d) (hh : ‖h‖ < 1) (cd : ‖d‖ < 1) (hd0 : d ≠ 0)
    (cB : ‖B - algebraMap ℚ C7 bq‖ < 1) (cC : ‖C - algebraMap ℚ C7 cq‖ < 1)
    (cr : ‖12 * r - 1‖ < 1) (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1)
    (hZ : ∀ i, ‖X i + Y i + 1‖ < ‖d‖) : Fintype.card ι ≤ 1 := by
  subst hab
  subst hbd
  have hchk : famChk (famTI bq cq) = true := famChk_of_allZ hall
  have hmem : ((0 : ℕ), (0 : ℕ)) ∈ fibsTI := by
    unfold fibsTI
    exact List.mem_singleton.mpr rfl
  have hfib : fibChkZ true (famG (famTI bq cq)) (famDc (famTI bq cq)) 0 0 = true :=
    fibChkZ_of_allZ hall hmem
  have qbq : Lemma223.IsRat (algebraMap ℚ C7 bq) :=
    ⟨bq, (eq_ratCast (algebraMap ℚ C7) bq).symm⟩
  have qcq : Lemma223.IsRat (algebraMap ℚ C7 cq) :=
    ⟨cq, (eq_ratCast (algebraMap ℚ C7) cq).symm⟩
  have q12 : Lemma223.IsRat (12 : C7) := ⟨12, by norm_num⟩
  have cf : ‖h - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact hh
  have z0 : ‖(0 : C7) - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero, norm_zero]
    exact zero_lt_one
  have i0 : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  exact z_card hchk hfib hm ha hb hd x y X Y hpt hinj hDu qd (qB.sub qbq) (qC.sub qcq)
    ((q12.mul qr).sub Lemma223.isRat_one) hd0 cd cB cC cr
    (fun i W s z1 z2 z3 z4 => rep_TI bq cq (X i) (Y i) W s z1 z2 z3 z4 d B C r h)
    i0 hh.le z0 cf hZ

end NahmDR.TPoleCur
