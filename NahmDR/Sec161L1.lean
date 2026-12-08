import NahmDR.Sec161L3
import NahmDR.Sec16WL1
import NahmDR.Sec16Iso

/-!
# Lemma 16.1 on the first exact locus

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.1 and
16.2. The twelve representatives `(0, 1, t₀, 1, s₀, r₀)` of the first locus (`a = 0`, `b = 1`,
`d = t`, `B = 1`, `C = s`, `24 t r = t + 12 s²`, curve `XY = 1`).

* `rep_L1`: the chart of `famL1` at a place (`T = X`, `W = 1/X`, `Ω = Y - W`).
* `L1_point`, `L1_exact`: Lemma 16.1 at a place on the curve, and phase A on the locus itself.
* `card_L1`: the places on the curve are at most `k` (the census), those off the curve at most
  `n` (`Sec16Iso.lean`); so at most `k + n ≤ 4` places, or the parameters lie on the locus
  (`a = 0`, `b = 1`) and `XY = 1` at some place.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.FPoly

namespace NahmDR.Sec16

/-! ## The chart of the first locus -/

theorem famL1_X : famL1.X = Norm22.yT := by
  unfold famL1
  with_reducible rfl

theorem famL1_Yc : famL1.Yc = Norm22.yW := by
  unfold famL1
  with_reducible rfl

theorem famL1_a : famL1.a = Norm22.y1 := by
  unfold famL1
  with_reducible rfl

theorem famL1_b : famL1.b = add (cC 1) Norm22.y2 := by
  unfold famL1
  with_reducible rfl

theorem famL1_d : famL1.d = Norm22.yA := by
  unfold famL1
  with_reducible rfl

theorem famL1_B : famL1.B = add (cC 1) Norm22.y3 := by
  unfold famL1
  with_reducible rfl

theorem famL1_C : famL1.C = Norm22.yF := by
  unfold famL1
  with_reducible rfl

theorem famL1_c1 : famL1.c1 = smul 24 Norm22.yA := by
  unfold famL1
  with_reducible rfl

theorem famL1_c1r :
    famL1.c1r = add (add Norm22.yA (smul 12 (pow nvC Norm22.yF 2))) Norm22.y4 := by
  unfold famL1
  with_reducible rfl

theorem am12 : algebraMap ℚ C7 12 = 12 := map_ofNat (algebraMap ℚ C7) 12

theorem am24 : algebraMap ℚ C7 24 = 24 := map_ofNat (algebraMap ℚ C7) 24

/-- **The first locus at a place**: `T = X`, the kept parameters `d, C`, `Ω = Y - W`,
`n₁ = a`, `n₂ = b - 1`, `n₃ = B - 1`, `n₄ = 24 d r - d - 12 C²`. -/
theorem rep_L1 (X Y W sc z1 z2 z3 z4 a b d B C r : C7) :
    ChartRep16 famL1 (Norm22.wN X W sc z1 z2 z3 z4 (24 * d * r - d - 12 * C ^ 2) d C (Y - W) a
      (b - 1) (B - 1)) a b d B C r X Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [famL1_X, Norm22.ev_yT]
  · rw [famY, famL1_Yc, eval_add, Norm22.ev_yW, Norm22.ev_yO]
    ring
  · rw [famL1_a, Norm22.ev_y1]
  · rw [famL1_b, eval_add, Norm22.eval_cC, Norm22.ev_y2, Nat.cast_one]
    ring
  · rw [famL1_d, Norm22.ev_yA]
  · rw [famL1_B, eval_add, Norm22.eval_cC, Norm22.ev_y3, Nat.cast_one]
    ring
  · rw [famL1_C, Norm22.ev_yF]
  · rw [famL1_c1r, famL1_c1, eval_add, eval_add, eval_smul, eval_pow, eval_smul, Norm22.ev_yA,
      Norm22.ev_yF, ev_y4, am12, am24]
    ring

/-! ## A place of a fibre of the first locus -/

/-- The equations at a place, for the universal polynomials. -/
theorem psi_eqs {m : ℕ} {α β δ : ℤ} {a b d B C r x y X Y : C7}
    (P : Asm22.PtFacts a b d B C r m α β δ x y X Y) :
    eval (uval5 a b d B C X Y) (BP.psiLit 1) = r * hessDet a b d X Y ^ 3 ∧
      ∀ j ∈ [2, 3, 4], eval (uval5 a b d B C X Y) (BP.psiLit j) = 0 := by
  have hD0 : hessDet a b d X Y ≠ 0 := P.hD0
  refine ⟨?_, ?_⟩
  · rw [psiLit_val hD0 (by simp), Asm22.Psi_one P.h1, mul_comm]
  · intro j hj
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

/-- The transverse coordinate `Y - 1/X` is `(XY - 1)/X`. -/
theorem om_L1 {X Y : C7} (hX : ‖X‖ = 1) : ‖Y - X⁻¹‖ = ‖X * Y - 1‖ := by
  have hX0 : X ≠ 0 := by
    intro e
    rw [e, norm_zero] at hX
    exact zero_ne_one hX
  have e : X⁻¹ * (X * Y - 1) = Y - X⁻¹ := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hX0, one_mul, mul_one]
  rw [← e, norm_mul, norm_inv, hX, inv_one, one_mul]

/-- **Lemma 16.1 at a place of the first locus on the curve.** -/
theorem L1_point {m : ℕ} {α β δ : ℤ} {a b d B C r x y X Y : C7} {t0 s0 k : ℕ}
    (hchk : famChk famL1 = true)
    (hfib : fibChkW false (famG famL1) (famDc famL1) t0 s0 k = true)
    (cd : ‖d - t0‖ < 1) (cC : ‖C - s0‖ < 1)
    (P : Asm22.PtFacts a b d B C r m α β δ x y X Y) (hD : ‖hessDet a b d X Y‖ = 1)
    (hG : ‖X * Y - 1‖ < 1) {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {c1 c2 c3 c4 : ℕ}
    (k1 : ‖a / s - (c1 : C7)‖ < 1) (k2 : ‖(b - 1) / s - (c2 : C7)‖ < 1)
    (k3 : ‖(B - 1) / s - (c3 : C7)‖ < 1)
    (k4 : ‖(24 * d * r - d - 12 * C ^ 2) / s - (c4 : C7)‖ < 1)
    (hdir : Norm22.IsDir c1 c2 c3 c4) :
    ∃ rad : FPoly.FP, finW false famL1 t0 s0 c1 c2 c3 c4 = some rad ∧ rad.length ≤ k + 1 ∧
      fzero rad = false ∧ ‖hornerC X rad‖ < 1 := by
  have hX0 : X ≠ 0 := by
    intro e
    have h := P.uX
    rw [e, norm_zero] at h
    exact zero_ne_one h
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hX0
  have hOm : ‖Y - X⁻¹‖ < 1 := by
    rw [om_L1 P.uX]
    exact hG
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (Norm22.unit1 false)‖ = 1 := by
    intro w hw0
    rw [Norm22.eval_unit1_false, hw0, add_comm]
    exact P.uX1
  obtain ⟨h1, hj⟩ := psi_eqs P
  exact place_rootW hchk hfib (fun s' v1 v2 v3 v4 => rep_L1 X Y X⁻¹ s' v1 v2 v3 v4 a b d B C r)
    hTW P.uX hU (int_of_cong cd) (int_of_cong cC) hs0 hs hOm (Norm22.sc_div hs0)
    (Norm22.sc_div hs0) (Norm22.sc_div hs0) (Norm22.sc_div hs0) cd cC k1 k2 k3 k4 hD h1 hj hdir

/-- **On the locus itself** a place on the curve has `XY = 1`. -/
theorem L1_exact {m : ℕ} {α β δ : ℤ} {a b d B C r x y X Y : C7} {t0 s0 k : ℕ}
    (hchk : famChk famL1 = true)
    (hfib : fibChkW false (famG famL1) (famDc famL1) t0 s0 k = true)
    (cd : ‖d - t0‖ < 1) (cC : ‖C - s0‖ < 1)
    (P : Asm22.PtFacts a b d B C r m α β δ x y X Y) (hD : ‖hessDet a b d X Y‖ = 1)
    (hG : ‖X * Y - 1‖ < 1) (h1 : a = 0) (h2 : b - 1 = 0) (h3 : B - 1 = 0)
    (h4 : 24 * d * r - d - 12 * C ^ 2 = 0) :
    X * Y = 1 := by
  have hX0 : X ≠ 0 := by
    intro e
    have h := P.uX
    rw [e, norm_zero] at h
    exact zero_ne_one h
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hX0
  have hOm : ‖Y - X⁻¹‖ < 1 := by
    rw [om_L1 P.uX]
    exact hG
  have hU : ∀ w : ℕ → C7, w 0 = X → ‖eval w (Norm22.unit1 false)‖ = 1 := by
    intro w hw0
    rw [Norm22.eval_unit1_false, hw0, add_comm]
    exact P.uX1
  obtain ⟨hP1, hPj⟩ := psi_eqs P
  by_contra hne
  have hO0 : Y - X⁻¹ ≠ 0 := by
    intro h0
    apply hne
    have e : X * Y - 1 = X * (Y - X⁻¹) := by
      rw [mul_sub, hTW]
    rw [← sub_eq_zero, e, h0, mul_zero]
  have z : ∀ n : C7, n = 0 → ‖n / (Y - X⁻¹)‖ < 1 := by
    intro n hn
    rw [hn, zero_div, norm_zero]
    exact zero_lt_one
  exact phaseW hchk hfib (rep_L1 X Y X⁻¹ (Y - X⁻¹) (a / (Y - X⁻¹)) ((b - 1) / (Y - X⁻¹))
      ((B - 1) / (Y - X⁻¹)) ((24 * d * r - d - 12 * C ^ 2) / (Y - X⁻¹)) a b d B C r)
    hTW P.uX hU (int_of_cong cd) (int_of_cong cC) hO0 hOm rfl (Norm22.sc_div hO0)
    (Norm22.sc_div hO0) (Norm22.sc_div hO0) (Norm22.sc_div hO0) cd cC (z _ h1) (z _ h2) (z _ h3)
    (z _ h4) hD hP1 hPj

/-! ## The count -/

/-- Two places with close residues are equal (`Unit22.unit_unique`). -/
theorem eq_of_close {ι : Type*} {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {a b d B C r : C7}
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ) {x y X Y : ι → C7}
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) {i j : ι} (nXX : ‖X j - X i‖ < 1)
    (nYY : ‖Y j - Y i‖ < 1) : i = j := by
  have P := hpt i
  have Q := hpt j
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

/-- Two places on `XY = 1` with the same residue of `X` have close `X` and `Y`. -/
theorem pair_L1 {X Y X' Y' : C7} (hX : ‖X‖ = 1) (hX' : ‖X'‖ = 1) (hG : ‖X * Y - 1‖ < 1)
    (hG' : ‖X' * Y' - 1‖ < 1) (e : Kap14.res X = Kap14.res X') :
    ‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1 := by
  have hXX : ‖X - X'‖ < 1 := Kap14.close_of_res hX.le hX'.le e
  refine ⟨hXX, ?_⟩
  have hinv : ‖X⁻¹ - X'⁻¹‖ < 1 := Lemma223.inv_cg hX hX' hXX
  have hO : ‖Y - X⁻¹‖ < 1 := by
    rw [om_L1 hX]
    exact hG
  have hO' : ‖Y' - X'⁻¹‖ < 1 := by
    rw [om_L1 hX']
    exact hG'
  have e2 : Y - Y' = (Y - X⁻¹) + -(Y' - X'⁻¹) + (X⁻¹ - X'⁻¹) := by ring
  rw [e2]
  exact nlt_add (nlt_add hO (by rw [norm_neg]; exact hO')) hinv

/-- **At most four places on a fibre `(t₀, s₀)` of the first locus** (Lemma 16.1 and the
isolated points), or the parameters lie on the locus (`a = 0`, `b = 1`) and `XY = 1` at some
place. -/
theorem card_L1 {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (qa : Lemma223.IsRat a) (qb : Lemma223.IsRat b) (qd : Lemma223.IsRat d)
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ) {t0 s0 r0 k n : ℕ}
    (hfib : fibChkW false (famG famL1) (famDc famL1) t0 s0 k = true) (hkn : k + n ≤ 4)
    (hiso : isoChk 0 1 t0 1 s0 r0 gX1 g01 n = true)
    (hr0 : 24 * (t0 : ZMod 7) * (r0 : ZMod 7) - (t0 : ZMod 7) - 12 * (s0 : ZMod 7) ^ 2 = 0)
    (ca : ‖a‖ < 1) (cb : ‖b - 1‖ < 1) (cd : ‖d - t0‖ < 1) (cB : ‖B - 1‖ < 1)
    (cC : ‖C - s0‖ < 1) (cr : ‖r - r0‖ < 1) (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) :
    Fintype.card ι ≤ 4 ∨ (a = 0 ∧ b = 1 ∧ ∃ i, X i * Y i = 1) := by
  classical
  have hchk : famChk famL1 = true := famChk_of_allW famAllW_L1
  -- the residues of the parameters
  have cb' : ‖b - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_one]
    exact cb
  have cB' : ‖B - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_one]
    exact cB
  have ca' : ‖a - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact ca
  have rD : Kap14.RK (Kap14.φκ (t0 : ZMod 7)) d := Kap14.RK.digit cd
  have rC : Kap14.RK (Kap14.φκ (s0 : ZMod 7)) C := Kap14.RK.digit cC
  have rR : Kap14.RK (Kap14.φκ (r0 : ZMod 7)) r := Kap14.RK.digit cr
  -- the normal coordinates are small
  have s1 : ‖a‖ < 1 := ca
  have s2 : ‖b - 1‖ < 1 := cb
  have s3 : ‖B - 1‖ < 1 := cB
  have r24 : Kap14.RK (24 : Kap14.κ7) (24 : C7) := by
    have h := Kap14.RK.nat 24
    simpa using h
  have r12 : Kap14.RK (12 : Kap14.κ7) (12 : C7) := by
    have h := Kap14.RK.nat 12
    simpa using h
  have s4 : ‖24 * d * r - d - 12 * C ^ 2‖ < 1 := by
    refine ((((r24.mul rD).mul rR).sub rD).sub (r12.mul (rC.pow 2))).eq_zero_iff.mp ?_
    have h := congrArg Kap14.φκ hr0
    simp only [map_sub, map_mul, map_pow, map_zero, map_ofNat] at h
    linear_combination h
  -- the residue points of the places
  have hres : ∀ i, BPoly.ev2 Kap14.φκ (Kap14.res (X i)) (Kap14.res (Y i))
      (duF1 0 1 t0 1 s0 r0) = 0 ∧
      BPoly.ev2 Kap14.φκ (Kap14.res (X i)) (Kap14.res (Y i)) (duF2 0 1 t0 1 s0 r0) = 0 ∧
      BPoly.ev2 Kap14.φκ (Kap14.res (X i)) (Kap14.res (Y i)) (duF3 0 1 t0 1 s0 r0) = 0 ∧
      Kap14.res (X i) ≠ 0 ∧ 1 + Kap14.res (X i) ≠ 0 ∧ Kap14.res (Y i) ≠ 0 ∧
      1 + Kap14.res (Y i) ≠ 0 ∧
      BPoly.ev2 Kap14.φκ (Kap14.res (X i)) (Kap14.res (Y i))
        (DU14.Dbp ((0 : ℕ) : ZMod 7) ((1 : ℕ) : ZMod 7) (t0 : ZMod 7)) ≠ 0 := by
    intro i
    have P := hpt i
    have pf := DU14.point_facts ca' cb' cd cB' cC cr P.uX P.uX1 P.uY P.uY1 (hDu i)
      (Asm22.Psi_one P.h1) (Asm22.Psi_zero (P.hl 2 (by decide)))
      (Asm22.Psi_zero (P.hl 3 (by decide))) (Asm22.Psi_zero (P.hl 4 (by decide)))
      (Kap14.RK_res P.uX.le) (Kap14.RK_res P.uY.le)
    exact ⟨pf.1, pf.2.1, pf.2.2.1, pf.2.2.2.1, pf.2.2.2.2.1, pf.2.2.2.2.2.1, pf.2.2.2.2.2.2.1,
      pf.2.2.2.2.2.2.2.1⟩
  -- the places on and off the curve
  set S1 := Finset.univ.filter (fun i => ‖X i * Y i - 1‖ < 1) with hS1
  set S2 := Finset.univ.filter (fun i => ¬ ‖X i * Y i - 1‖ < 1) with hS2
  have hcard : Fintype.card ι = S1.card + S2.card := by
    rw [← Finset.card_univ, hS1, hS2]
    exact (Finset.filter_card_add_filter_neg_card_eq_card _).symm
  -- off the curve: at most `n`
  have hoff : S2.card ≤ n := by
    have hinj2 : Set.InjOn (fun i => (Kap14.res (X i), Kap14.res (Y i))) S2 := by
      intro i hi j hj hij
      have e1 : Kap14.res (X i) = Kap14.res (X j) := congrArg Prod.fst hij
      have e2 : Kap14.res (Y i) = Kap14.res (Y j) := congrArg Prod.snd hij
      have nXX : ‖X j - X i‖ < 1 := by
        rw [norm_sub_rev]
        exact Kap14.close_of_res (hpt i).uX.le (hpt j).uX.le e1
      have nYY : ‖Y j - Y i‖ < 1 := by
        rw [norm_sub_rev]
        exact Kap14.close_of_res (hpt i).uY.le (hpt j).uY.le e2
      exact eq_of_close hm ha hb hd hpt hinj hDu nXX nYY
    rw [← Finset.card_image_of_injOn hinj2]
    refine iso_card Kap14.φκ hiso _ fun z hz => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h1, h2, h3, hx, hx1, hy, hy1, hD⟩ := hres i
    refine ⟨h1, h2, h3, hx, hx1, hy, hy1, hD, ?_⟩
    rw [ev2_XY1]
    intro h0
    have hRK := ((Kap14.RK_res (hpt i).uX.le).mul (Kap14.RK_res (hpt i).uY.le)).sub Kap14.RK.one
    exact (Finset.mem_filter.mp hi).2 (hRK.eq_zero_iff.mp h0)
  by_cases hne : a ≠ 0 ∨ b - 1 ≠ 0 ∨ B - 1 ≠ 0 ∨ 24 * d * r - d - 12 * C ^ 2 ≠ 0
  · left
    have q24 : Lemma223.IsRat (24 : C7) := ⟨24, by norm_num⟩
    have q12 : Lemma223.IsRat (12 : C7) := ⟨12, by norm_num⟩
    have q4' : Lemma223.IsRat (24 * d * r - d - 12 * C ^ 2) :=
      (((q24.mul qd).mul qr).sub qd).sub (q12.mul (qC.pow 2))
    obtain ⟨s, c1, c2, c3, c4, -, hs0, hs, -, -, -, -, k1, k2, k3, k4, hdir⟩ :=
      select_dir' qa (qb.sub Lemma223.isRat_one) (qB.sub Lemma223.isRat_one) q4' hne s1 s2 s3
        s4
    have hpl : ∀ i ∈ S1, ∃ rad : FPoly.FP, finW false famL1 t0 s0 c1 c2 c3 c4 = some rad ∧
        rad.length ≤ k + 1 ∧ fzero rad = false ∧ ‖hornerC (X i) rad‖ < 1 := fun i hi =>
      L1_point hchk hfib cd cC (hpt i) (hDu i) (Finset.mem_filter.mp hi).2 hs0 hs k1 k2 k3 k4
        hdir
    have hon : S1.card ≤ k := by
      by_cases h1 : S1.Nonempty
      · obtain ⟨i0, hi0⟩ := h1
        obtain ⟨rad, hrad, hlen, hz, -⟩ := hpl i0 hi0
        have hroot : ∀ i ∈ S1, BPoly.ev1 Kap14.φκ (Kap14.res (X i)) rad = 0 := by
          intro i hi
          obtain ⟨rad', hrad', -, -, hsm⟩ := hpl i hi
          have e : rad' = rad := Option.some.inj (hrad'.symm.trans hrad)
          rw [e] at hsm
          exact root_of_small (hpt i).uX.le hsm
        have hinj1 : Set.InjOn (fun i => Kap14.res (X i)) S1 := by
          intro i hi j hj hij
          obtain ⟨nXX, nYY⟩ := pair_L1 (hpt j).uX (hpt i).uX (Finset.mem_filter.mp hj).2
            (Finset.mem_filter.mp hi).2 hij.symm
          exact eq_of_close hm ha hb hd hpt hinj hDu nXX nYY
        rw [← Finset.card_image_of_injOn hinj1]
        calc (S1.image fun i => Kap14.res (X i)).card ≤ rad.length - 1 :=
              card_le_roots hz _ fun t ht => by
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
                exact hroot i hi
          _ ≤ k := by omega
      · rw [Finset.not_nonempty_iff_eq_empty] at h1
        rw [h1, Finset.card_empty]
        exact Nat.zero_le k
    omega
  · push_neg at hne
    obtain ⟨h1, h2, h3, h4⟩ := hne
    by_cases hS : S1.Nonempty
    · right
      obtain ⟨i, hi⟩ := hS
      exact ⟨h1, sub_eq_zero.mp h2, i, L1_exact hchk hfib cd cC (hpt i) (hDu i)
        (Finset.mem_filter.mp hi).2 h1 h2 h3 h4⟩
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have : S1.card = 0 := by rw [hS, Finset.card_empty]
      omega

end NahmDR.Sec16
