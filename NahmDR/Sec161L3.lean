import NahmDR.Sec16WSem
import NahmDR.Sec16WL3
import NahmDR.Sec165

/-!
# Lemma 16.1 on the third exact locus

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.1 and
16.2. The representatives `(0, 0, 0, 1 - s₀, s₀, r₀)` of the third locus with `s₀ = 1, 6, 5`
(`(0, 0, 0, 0, 1, 0)`, `(0, 0, 0, 2, 6, 6)`, `(0, 0, 0, 3, 5, 4)`).

* `on_curve0`: if `F₀ ≡ c X² Y² G` modulo `7` at the residues (`onCurveChk`, checked by
  `native_decide`), the residue point of every determinant-unit place lies on `G = 0`.
* `L3_point`: at a place, with a rational scale and a normalized direction of the four normal
  coordinates, the census of `Sec16WL3.lean` gives the radical `rad` and `rad(X + 1)` is small.
* `card_L3`: at most four determinant-unit places, or the parameters lie on the locus (`b = -a`,
  `d = a`) and `G = 0` at every place (phase A with the scale `Ω`; then the real signed Nahm
  equations force `x = y = 2`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.FPoly

namespace NahmDR.Sec16

/-! ## The residue point lies on the curve -/

/-- The curve `XY + X + Y` over `𝔽₇`. -/
def gXYXY : BPoly.BP :=
  BPoly.badd (DU14.monXY 1 1 1) (BPoly.badd (DU14.monXY 1 1 0) (DU14.monXY 1 0 1))

/-- `F₀ = c X² Y² G` modulo `7` at `(0, 0, 0, B₀, C₀, r₀)`. -/
def onCurveChk (B0 C0 r0 : ℕ) (c : ZMod 7) (G : BPoly.BP) : Bool :=
  BPoly.bzero (BPoly.bsub (DU14.F1 (DU14.stage2 (B0 : ZMod 7) (C0 : ZMod 7)
    (DU14.stage1 ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) DU14.cR))
    (DU14.Dbp ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)) (r0 : ZMod 7))
    (BPoly.bmul (DU14.monXY c 2 2) G))

theorem ev2_gXYXY (x y : Kap14.κ7) : BPoly.ev2 Kap14.φκ x y gXYXY = x * y + x + y := by
  rw [gXYXY, BPoly.ev2_badd, BPoly.ev2_badd, DU14.ev2_monXY, DU14.ev2_monXY, DU14.ev2_monXY,
    map_one]
  ring

/-- **The residue point of a determinant-unit place lies on `G = 0`** when `F₀ ≡ c X² Y² G`. -/
theorem on_curve0 {B0 C0 r0 : ℕ} {c : ZMod 7} (hc : c ≠ 0)
    (hchk : onCurveChk B0 C0 r0 c gXYXY = true) {a b d B C r X Y : C7} (ca : ‖a‖ < 1)
    (cb : ‖b‖ < 1) (cd : ‖d‖ < 1) (cB : ‖B - B0‖ < 1) (cC : ‖C - C0‖ < 1)
    (cr : ‖r - r0‖ < 1) (nX : ‖X‖ = 1) (n1X : ‖1 + X‖ = 1) (nY : ‖Y‖ = 1) (n1Y : ‖1 + Y‖ = 1)
    (nD : ‖hessDet a b d X Y‖ = 1) (h1 : lam a b d B C X Y 1 = r)
    (hl : ∀ j ∈ [2, 3, 4, 5], lam a b d B C X Y j = 0) :
    ‖X * Y + X + Y‖ < 1 := by
  have z0 : ∀ z : C7, ‖z‖ < 1 → ‖z - ((0 : ℕ) : C7)‖ < 1 := by
    intro z hz
    rw [Nat.cast_zero, sub_zero]
    exact hz
  have rX := Kap14.RK_res nX.le
  have rY := Kap14.RK_res nY.le
  have pf := DU14.point_facts (z0 a ca) (z0 b cb) (z0 d cd) cB cC cr nX n1X nY
    n1Y nD (Asm22.Psi_one h1) (Asm22.Psi_zero (hl 2 (by decide)))
    (Asm22.Psi_zero (hl 3 (by decide))) (Asm22.Psi_zero (hl 4 (by decide))) rX rY
  have hF : BPoly.ev2 Kap14.φκ (Kap14.res X) (Kap14.res Y) (DU14.F1 (DU14.stage2 (B0 : ZMod 7)
      (C0 : ZMod 7) (DU14.stage1 ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)
        DU14.cR)) (DU14.Dbp ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7))
      (r0 : ZMod 7)) = 0 := pf.1
  have hz := BPoly.ev2_of_bzero Kap14.φκ (Kap14.res X) (Kap14.res Y) hchk
  rw [BPoly.ev2_bsub, hF, zero_sub, neg_eq_zero, BPoly.ev2_bmul, DU14.ev2_monXY,
    ev2_gXYXY] at hz
  have hx0 : Kap14.res X ≠ 0 := rX.ne_zero nX
  have hy0 : Kap14.res Y ≠ 0 := rY.ne_zero nY
  have hc0 : Kap14.φκ c ≠ 0 := by
    intro h
    exact hc ((ZMod.castHom_injective Kap14.κ7) (h.trans (map_zero Kap14.φκ).symm))
  have hG0 : Kap14.res X * Kap14.res Y + Kap14.res X + Kap14.res Y = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · exfalso
      exact mul_ne_zero (mul_ne_zero hc0 (pow_ne_zero 2 hx0)) (pow_ne_zero 2 hy0) h
    · exact h
  have hR := ((rX.mul rY).add rX).add rY
  exact hR.eq_zero_iff.mp hG0

/-! ## A place of a fibre of the third locus -/

/-- **Lemma 16.1 at a place of the third locus.** The residue point lies on `G = 0`; with a
rational scale `s` and a normalized direction of the normal coordinates divided by `s`, the census
gives the radical `rad` of the direction, and `rad(X + 1)` is small. -/
theorem L3_point {m : ℕ} {α β δ : ℤ} {a b d B C r x y X Y : C7} {s0 k : ℕ}
    (hchk : famChk famL3 = true)
    (hfib : fibChkW true (famG famL3) (famDc famL3) 0 s0 k = true)
    (ca : ‖a‖ < 1) (cC : ‖C - s0‖ < 1)
    (P : Asm22.PtFacts a b d B C r m α β δ x y X Y) (hD : ‖hessDet a b d X Y‖ = 1)
    (hG : ‖X * Y + X + Y‖ < 1) {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {c1 c2 c3 c4 : ℕ}
    (k1 : ‖(b + a) / s - (c1 : C7)‖ < 1) (k2 : ‖(d - a) / s - (c2 : C7)‖ < 1)
    (k3 : ‖(B + C - 1) / s - (c3 : C7)‖ < 1)
    (k4 : ‖(8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2) / s - (c4 : C7)‖ < 1)
    (hdir : Norm22.IsDir c1 c2 c3 c4) :
    ∃ rad : FPoly.FP, finW true famL3 0 s0 c1 c2 c3 c4 = some rad ∧ rad.length ≤ k + 1 ∧
      fzero rad = false ∧ ‖hornerC (X + 1) rad‖ < 1 := by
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
  have hOm : ‖Y - (W - 1)‖ < 1 := by
    have e : W * (X * Y + X + Y) = Y - (W - 1) := by
      have e1 : X * Y + X + Y = (X + 1) * (Y + 1) - 1 := by ring
      rw [e1, mul_sub, ← mul_assoc, mul_comm W (X + 1), hTW, one_mul, mul_one]
      ring
    have nW : ‖W‖ = 1 := by
      rw [hWd, norm_inv, hT, inv_one]
    rw [← e, norm_mul, nW, one_mul]
    exact hG
  have hU : ∀ w : ℕ → C7, w 0 = X + 1 → ‖eval w (Norm22.unit1 true)‖ = 1 := by
    intro w hw0
    rw [Norm22.eval_unit1_true, hw0, add_sub_cancel_right]
    exact P.uX
  have hC1 : ‖C‖ ≤ 1 := int_of_cong cC
  have ca' : ‖a - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact ca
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
  exact place_rootW hchk hfib (fun s' v1 v2 v3 v4 => rep_L3 X Y W s' v1 v2 v3 v4 a b d B C r)
    hTW hT hU ca.le hC1 hs0 hs hOm (Norm22.sc_div hs0) (Norm22.sc_div hs0) (Norm22.sc_div hs0)
    (Norm22.sc_div hs0) ca' cC k1 k2 k3 k4 hD hP1 hPj hdir

/-- **On the locus itself** (all four normal coordinates `0`) a place on the curve has
`G = 0`: phase A with the scale `Ω`. -/
theorem L3_exact {m : ℕ} {α β δ : ℤ} {a b d B C r x y X Y : C7} {s0 k : ℕ}
    (hchk : famChk famL3 = true)
    (hfib : fibChkW true (famG famL3) (famDc famL3) 0 s0 k = true)
    (ca : ‖a‖ < 1) (cC : ‖C - s0‖ < 1)
    (P : Asm22.PtFacts a b d B C r m α β δ x y X Y) (hD : ‖hessDet a b d X Y‖ = 1)
    (hG : ‖X * Y + X + Y‖ < 1) (h1 : b + a = 0) (h2 : d - a = 0) (h3 : B + C - 1 = 0)
    (h4 : 8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2 = 0) :
    X * Y + X + Y = 0 := by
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
  have e : W * (X * Y + X + Y) = Y - (W - 1) := by
    have e1 : X * Y + X + Y = (X + 1) * (Y + 1) - 1 := by ring
    rw [e1, mul_sub, ← mul_assoc, mul_comm W (X + 1), hTW, one_mul, mul_one]
    ring
  have nW : ‖W‖ = 1 := by
    rw [hWd, norm_inv, hT, inv_one]
  have hOm : ‖Y - (W - 1)‖ < 1 := by
    rw [← e, norm_mul, nW, one_mul]
    exact hG
  have hU : ∀ w : ℕ → C7, w 0 = X + 1 → ‖eval w (Norm22.unit1 true)‖ = 1 := by
    intro w hw0
    rw [Norm22.eval_unit1_true, hw0, add_sub_cancel_right]
    exact P.uX
  have hC1 : ‖C‖ ≤ 1 := int_of_cong cC
  have ca' : ‖a - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact ca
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
  by_contra hne
  have hW0 : W ≠ 0 := by
    intro hw
    rw [hw, norm_zero] at nW
    exact zero_ne_one nW
  have hO0 : Y - (W - 1) ≠ 0 := by
    intro h0
    exact hne ((mul_eq_zero.mp (e.trans h0)).resolve_left hW0)
  have z : ∀ n : C7, n = 0 → ‖n / (Y - (W - 1))‖ < 1 := by
    intro n hn
    rw [hn, zero_div, norm_zero]
    exact zero_lt_one
  exact phaseW hchk hfib (rep_L3 X Y W (Y - (W - 1)) ((b + a) / (Y - (W - 1)))
      ((d - a) / (Y - (W - 1))) ((B + C - 1) / (Y - (W - 1)))
      ((8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2) / (Y - (W - 1))) a b d B C r)
    hTW hT hU ca.le hC1 hO0 hOm rfl (Norm22.sc_div hO0) (Norm22.sc_div hO0)
    (Norm22.sc_div hO0) (Norm22.sc_div hO0) ca' cC (z _ h1) (z _ h2) (z _ h3) (z _ h4) hD hP1
    hPj

/-! ## The count -/

/-- Two places with the same residue of `X + 1` on the curve have the same residues of `X` and
`Y`. -/
theorem pair_L3 {X Y X' Y' : C7} (hX1 : ‖1 + X‖ = 1) (hX1' : ‖1 + X'‖ = 1)
    (hG : ‖X * Y + X + Y‖ < 1) (hG' : ‖X' * Y' + X' + Y'‖ < 1)
    (e : Kap14.res (X + 1) = Kap14.res (X' + 1)) : ‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1 := by
  have n1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact hX1
  have n1' : ‖X' + 1‖ = 1 := by
    rw [add_comm]
    exact hX1'
  have hTT : ‖(X + 1) - (X' + 1)‖ < 1 := Kap14.close_of_res n1.le n1'.le e
  have hXX : ‖X - X'‖ < 1 := by
    have e' : X - X' = (X + 1) - (X' + 1) := by ring
    rw [e']
    exact hTT
  refine ⟨hXX, ?_⟩
  have hinv : ‖(X + 1)⁻¹ - (X' + 1)⁻¹‖ < 1 := Lemma223.inv_cg n1 n1' hTT
  have hO : ‖Y - ((X + 1)⁻¹ - 1)‖ < 1 := Norm22.Om_dual hX1 (by rw [← add_assoc]; exact hG)
  have hO' : ‖Y' - ((X' + 1)⁻¹ - 1)‖ < 1 := Norm22.Om_dual hX1' (by rw [← add_assoc]; exact hG')
  have e2 : Y - Y' = (Y - ((X + 1)⁻¹ - 1)) + -(Y' - ((X' + 1)⁻¹ - 1)) +
      ((X + 1)⁻¹ - (X' + 1)⁻¹) := by ring
  rw [e2]
  exact nlt_add (nlt_add hO (by rw [norm_neg]; exact hO')) hinv

/-- The residue `0` of a small number. -/
theorem RK_zero_of_small {c : C7} (h : ‖c‖ < 1) : Kap14.RK 0 c := by
  have h' := Kap14.RK_res h.le
  rwa [h'.eq_zero_iff.mpr h] at h'

/-- **At most four places on a fibre `(0, s₀)` of the third locus** (Lemma 16.1), or the parameters
lie on the locus (`b = -a`, `d = a`) and `G = 0` at every place. The residues are `(0, 0, 0, B₀, s₀, r₀)` with
`B₀ + s₀ ≡ 1` and `r₀` on the locus; `F₀ ≡ c X² Y² G` there. -/
theorem card_L3 {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (qa : Lemma223.IsRat a) (qb : Lemma223.IsRat b) (qd : Lemma223.IsRat d)
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ) {s0 B0 r0 : ℕ}
    (hfib : fibChkW true (famG famL3) (famDc famL3) 0 s0 4 = true)
    (hB0 : (B0 : ZMod 7) + (s0 : ZMod 7) - 1 = 0)
    (hr0 : 8 * (0 - 1) * (r0 : ZMod 7) - (0 - 1) - (2 * (s0 : ZMod 7) - 1) ^ 2 = 0)
    {c : ZMod 7} (hc : c ≠ 0) (hon : onCurveChk B0 s0 r0 c gXYXY = true)
    (ca : ‖a‖ < 1) (cb : ‖b‖ < 1) (cd : ‖d‖ < 1) (cB : ‖B - B0‖ < 1) (cC : ‖C - s0‖ < 1)
    (cr : ‖r - r0‖ < 1) (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) :
    Fintype.card ι ≤ 4 ∨ (b + a = 0 ∧ d - a = 0 ∧ ∀ i, X i * Y i + X i + Y i = 0) := by
  classical
  have hchk : famChk famL3 = true := famChk_of_allW famAllW_L3
  have hG : ∀ i, ‖X i * Y i + X i + Y i‖ < 1 := fun i =>
    on_curve0 hc hon ca cb cd cB cC cr (hpt i).uX (hpt i).uX1 (hpt i).uY (hpt i).uY1 (hDu i)
      (hpt i).h1 (hpt i).hl
  -- the normal coordinates are small
  have rA := RK_zero_of_small ca
  have rb := RK_zero_of_small cb
  have rd := RK_zero_of_small cd
  have rB : Kap14.RK (Kap14.φκ (B0 : ZMod 7)) B := Kap14.RK.digit cB
  have rC : Kap14.RK (Kap14.φκ (s0 : ZMod 7)) C := Kap14.RK.digit cC
  have rR : Kap14.RK (Kap14.φκ (r0 : ZMod 7)) r := Kap14.RK.digit cr
  have s1 : ‖b + a‖ < 1 := (rb.add rA).eq_zero_iff.mp (by rw [add_zero])
  have s2 : ‖d - a‖ < 1 := (rd.sub rA).eq_zero_iff.mp (by rw [sub_zero])
  have s3 : ‖B + C - 1‖ < 1 := by
    refine ((rB.add rC).sub Kap14.RK.one).eq_zero_iff.mp ?_
    have h := congrArg Kap14.φκ hB0
    rw [map_sub, map_add, map_one, map_zero] at h
    linear_combination h
  have r8 : Kap14.RK (8 : Kap14.κ7) (8 : C7) := by
    have h := Kap14.RK.nat 8
    simpa using h
  have r2 : Kap14.RK (2 : Kap14.κ7) (2 : C7) := by
    have h := Kap14.RK.nat 2
    simpa using h
  have s4 : ‖8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2‖ < 1 := by
    refine ((((r8.mul (rA.sub Kap14.RK.one)).mul rR).sub (rA.sub Kap14.RK.one)).sub
      (((r2.mul rC).sub Kap14.RK.one).pow 2)).eq_zero_iff.mp ?_
    have h := congrArg Kap14.φκ hr0
    simp only [map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat] at h
    linear_combination h
  by_cases hne : b + a ≠ 0 ∨ d - a ≠ 0 ∨ B + C - 1 ≠ 0 ∨
      8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2 ≠ 0
  · left
    have q8 : Lemma223.IsRat (8 : C7) := ⟨8, by norm_num⟩
    have q4' : Lemma223.IsRat (8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2) :=
      (((q8.mul (qa.sub Lemma223.isRat_one)).mul qr).sub (qa.sub Lemma223.isRat_one)).sub
        (((Lemma223.isRat_two.mul qC).sub Lemma223.isRat_one).pow 2)
    obtain ⟨s, c1, c2, c3, c4, -, hs0, hs, -, -, -, -, k1, k2, k3, k4, hdir⟩ :=
      select_dir' (qb.add qa) (qd.sub qa) ((qB.add qC).sub Lemma223.isRat_one) q4' hne s1 s2 s3
        s4
    have hpl : ∀ i, ∃ rad : FPoly.FP, finW true famL3 0 s0 c1 c2 c3 c4 = some rad ∧
        rad.length ≤ 4 + 1 ∧ fzero rad = false ∧ ‖hornerC (X i + 1) rad‖ < 1 := fun i =>
      L3_point hchk hfib ca cC (hpt i) (hDu i) (hG i) hs0 hs k1 k2 k3 k4 hdir
    by_cases hι : Nonempty ι
    · obtain ⟨i0⟩ := hι
      obtain ⟨rad, hrad, hlen, hz, -⟩ := hpl i0
      have hroot : ∀ i, BPoly.ev1 Kap14.φκ (Kap14.res (X i + 1)) rad = 0 := by
        intro i
        obtain ⟨rad', hrad', -, -, hsm⟩ := hpl i
        have e : rad' = rad := Option.some.inj (hrad'.symm.trans hrad)
        rw [e] at hsm
        have hT : ‖X i + 1‖ ≤ 1 := by
          rw [add_comm]
          exact (hpt i).uX1.le
        exact root_of_small hT hsm
      have hf : Function.Injective fun i => Kap14.res (X i + 1) := by
        intro i j hij
        have P := hpt i
        have Q := hpt j
        obtain ⟨nXX, nYY⟩ := pair_L3 Q.uX1 P.uX1 (hG j) (hG i) hij.symm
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
        obtain ⟨ex, ey⟩ := Unit22.unit_unique hm ha hb hd P.ux P.u1x P.uy P.u1y P.hXx P.hYy
          P.E1 P.E2 Q.E1 Q.E2 (hDu i) ndx ndy
        exact (hinj j i ex ey).symm
      rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hf]
      calc (Finset.univ.image fun i => Kap14.res (X i + 1)).card ≤ rad.length - 1 :=
            card_le_roots hz _ fun t ht => by
              obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
              exact hroot i
        _ ≤ 4 := by omega
    · rw [not_nonempty_iff] at hι
      have h0 : Fintype.card ι = 0 := Fintype.card_eq_zero
      omega
  · right
    push_neg at hne
    obtain ⟨h1, h2, h3, h4⟩ := hne
    exact ⟨h1, h2, fun i => L3_exact hchk hfib ca cC (hpt i) (hDu i) (hG i) h1 h2 h3 h4⟩

end NahmDR.Sec16
