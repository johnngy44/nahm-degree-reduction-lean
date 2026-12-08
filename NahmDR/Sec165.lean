import NahmDR.Sec16Sem
import NahmDR.Sec16L3
import NahmDR.Lem162
import NahmDR.DU14
import NahmDR.Lemma223
import NahmDR.Norm24

/-!
# Section 16.5: the fibre of `p₀ = (0, 0, 0, 4, 4, 1)` at every depth

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 16.5:
"A four-variable linear system closes every depth." At the representative
`p₀ = (0, 0, 0, 4, 4, 1)` of the curve fibres the residue point of every determinant-unit place
lies on `G = XY + X + Y = 0`. Retract the parameters onto the third exact locus,
`p* = (a, -a, a, 1 - C, C, r*)`, `8(a - 1) r* = (a - 1) + (2C - 1)²`, and put

  `n₁ = a + b`, `n₂ = d - a`, `n₃ = B + C - 1`, `n₄ = 8(a - 1) r - (a - 1) - (2C - 1)²`.

If one of them is nonzero, let `s` be the first one of the largest norm `7^{-(k+1)}`. By
Lemma 16.2, `‖G‖ ≤ 7^{-(k+2)} < ‖s‖`, so in the chart of the third locus the transverse
coordinate `ω = Ω/s` is small, and the census of `Sec16L3.lean` (four-variable linear system,
`ω = 0`) says that `T = X + 1` is congruent to a number `t₀` that depends only on the
direction `(nᵢ/s)` modulo `7` (`p0_point`). The direction is the same at all places (the
parameters are rational), so any two places have the same residues of `X` and `Y`
(`p0_pair`), and the determinant is a unit: there is at most one place (`card_p0`). If all
four are zero, the row sums of the matrix vanish and Lemma 16.2 gives `G = 0` at every place.

* `on_curve_p0`: the residue point lies on `G = 0` (`DU14.point_facts`; at `p₀` the first
  equation is `2X²Y²(XY + X + Y)` modulo `7`, `F1_p0`).
* `select_dir'`: the scale and the normalized direction of four small rationals, not all `0`.
* `int_dvd_of_norm`: `‖N‖ ≤ 7^{-j}` gives `7^j ∣ N` for an integer `N`.
* `rep_L3`: the point of the chart of the third locus at a place.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra

namespace NahmDR.Sec16

/-! ## The residue point lies on the curve -/

/-- At `p₀` the first equation is `2 X² Y² (XY + X + Y)` modulo `7`. -/
theorem F1_p0 : BPoly.bzero (BPoly.bsub (DU14.F1 (DU14.stage2 ((4 : ℕ) : ZMod 7) ((4 : ℕ) : ZMod 7)
    (DU14.stage1 ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) DU14.cR))
    (DU14.Dbp ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)) ((1 : ℕ) : ZMod 7))
    (BPoly.badd (DU14.monXY 2 3 3) (BPoly.badd (DU14.monXY 2 3 2) (DU14.monXY 2 2 3)))) =
      true := by
  native_decide

theorem kap_two_ne : (Kap14.φκ 2 : Kap14.κ7) ≠ 0 := by
  rw [map_ofNat]
  intro h
  have h' : ((2 : ℕ) : Kap14.κ7) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff Kap14.κ7 7] at h'
  omega

/-- **The residue point of a determinant-unit place of the fibre `p₀` lies on `G = 0`.** -/
theorem on_curve_p0 {a b d B C r X Y : C7} (ca : ‖a‖ < 1) (cb : ‖b‖ < 1) (cd : ‖d‖ < 1)
    (cB : ‖B - 4‖ < 1) (cC : ‖C - 4‖ < 1) (cr : ‖r - 1‖ < 1) (nX : ‖X‖ = 1)
    (n1X : ‖1 + X‖ = 1) (nY : ‖Y‖ = 1) (n1Y : ‖1 + Y‖ = 1) (nD : ‖hessDet a b d X Y‖ = 1)
    (h1 : lam a b d B C X Y 1 = r) (hl : ∀ j ∈ [2, 3, 4, 5], lam a b d B C X Y j = 0) :
    ‖X * Y + X + Y‖ < 1 := by
  have z0 : ∀ z : C7, ‖z‖ < 1 → ‖z - ((0 : ℕ) : C7)‖ < 1 := by
    intro z hz
    rw [Nat.cast_zero, sub_zero]
    exact hz
  have c4 : ∀ z : C7, ‖z - 4‖ < 1 → ‖z - ((4 : ℕ) : C7)‖ < 1 := by
    intro z hz
    rw [Nat.cast_ofNat]
    exact hz
  have c1 : ‖r - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_one]
    exact cr
  have rX := Kap14.RK_res nX.le
  have rY := Kap14.RK_res nY.le
  have pf := DU14.point_facts (z0 a ca) (z0 b cb) (z0 d cd) (c4 B cB) (c4 C cC) c1 nX n1X nY
    n1Y nD (Asm22.Psi_one h1) (Asm22.Psi_zero (hl 2 (by decide)))
    (Asm22.Psi_zero (hl 3 (by decide))) (Asm22.Psi_zero (hl 4 (by decide))) rX rY
  have hF : BPoly.ev2 Kap14.φκ (Kap14.res X) (Kap14.res Y) (DU14.F1 (DU14.stage2 ((4 : ℕ) : ZMod 7)
      ((4 : ℕ) : ZMod 7) (DU14.stage1 ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)
        DU14.cR)) (DU14.Dbp ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7))
      ((1 : ℕ) : ZMod 7)) = 0 := pf.1
  have hz := BPoly.ev2_of_bzero Kap14.φκ (Kap14.res X) (Kap14.res Y) F1_p0
  rw [BPoly.ev2_bsub, hF, zero_sub, neg_eq_zero, BPoly.ev2_badd, BPoly.ev2_badd,
    DU14.ev2_monXY, DU14.ev2_monXY, DU14.ev2_monXY] at hz
  have hx0 : Kap14.res X ≠ 0 := rX.ne_zero nX
  have hy0 : Kap14.res Y ≠ 0 := rY.ne_zero nY
  have e : Kap14.φκ 2 * Kap14.res X ^ 3 * Kap14.res Y ^ 3 +
      (Kap14.φκ 2 * Kap14.res X ^ 3 * Kap14.res Y ^ 2 +
        Kap14.φκ 2 * Kap14.res X ^ 2 * Kap14.res Y ^ 3) =
      Kap14.φκ 2 * (Kap14.res X ^ 2 * Kap14.res Y ^ 2) *
        (Kap14.res X * Kap14.res Y + Kap14.res X + Kap14.res Y) := by ring
  rw [e] at hz
  have hG0 : Kap14.res X * Kap14.res Y + Kap14.res X + Kap14.res Y = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' kap_two_ne
      · exact absurd h' (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hy0))
    · exact h
  have hR := ((rX.mul rY).add rX).add rY
  exact hR.eq_zero_iff.mp hG0

/-! ## The scale and the direction -/

/-- **The scale and the direction** of four small rational numbers, not all `0`: the first one
of the largest norm is a rational scale `s`, and the residues of the quotients by `s` are a
normalized direction. -/
theorem select_dir' {n1 n2 n3 n4 : C7} (q1 : Lemma223.IsRat n1) (q2 : Lemma223.IsRat n2)
    (q3 : Lemma223.IsRat n3) (q4 : Lemma223.IsRat n4)
    (hne : n1 ≠ 0 ∨ n2 ≠ 0 ∨ n3 ≠ 0 ∨ n4 ≠ 0) (s1 : ‖n1‖ < 1) (s2 : ‖n2‖ < 1) (s3 : ‖n3‖ < 1)
    (s4 : ‖n4‖ < 1) :
    ∃ (s : C7) (c1 c2 c3 c4 : ℕ), Lemma223.IsRat s ∧ s ≠ 0 ∧ ‖s‖ < 1 ∧ ‖n1‖ ≤ ‖s‖ ∧
      ‖n2‖ ≤ ‖s‖ ∧ ‖n3‖ ≤ ‖s‖ ∧ ‖n4‖ ≤ ‖s‖ ∧ ‖n1 / s - (c1 : C7)‖ < 1 ∧
      ‖n2 / s - (c2 : C7)‖ < 1 ∧ ‖n3 / s - (c3 : C7)‖ < 1 ∧ ‖n4 / s - (c4 : C7)‖ < 1 ∧
      Norm22.IsDir c1 c2 c3 c4 := by
  have pos : ∀ (z w : C7), w ≠ 0 → ‖w‖ ≤ ‖z‖ → z ≠ 0 := by
    intro z w hw h hz
    rw [hz, norm_zero] at h
    exact hw (norm_le_zero_iff.mp h)
  rcases Lemma223.four_cases ‖n1‖ ‖n2‖ ‖n3‖ ‖n4‖ with ⟨a2, a3, a4⟩ | ⟨a1, a3, a4⟩ |
    ⟨a1, a2, a4⟩ | ⟨a1, a2, a3⟩
  · have h0 : n1 ≠ 0 := by
      rcases hne with h | h | h | h
      · exact h
      · exact pos n1 n2 h a2
      · exact pos n1 n3 h a3
      · exact pos n1 n4 h a4
    obtain ⟨c2, hc2, k2⟩ := Lemma223.res_div q2 q1 h0 a2
    obtain ⟨c3, hc3, k3⟩ := Lemma223.res_div q3 q1 h0 a3
    obtain ⟨c4, hc4, k4⟩ := Lemma223.res_div q4 q1 h0 a4
    exact ⟨n1, 1, c2, c3, c4, q1, h0, s1, le_refl _, a2, a3, a4, Lemma223.res_one h0, k2, k3,
      k4, Lemma223.isDir1 hc2 hc3 hc4⟩
  · have h0 : n2 ≠ 0 := by
      rcases hne with h | h | h | h
      · exact pos n2 n1 h a1.le
      · exact h
      · exact pos n2 n3 h a3
      · exact pos n2 n4 h a4
    obtain ⟨c3, hc3, k3⟩ := Lemma223.res_div q3 q2 h0 a3
    obtain ⟨c4, hc4, k4⟩ := Lemma223.res_div q4 q2 h0 a4
    exact ⟨n2, 0, 1, c3, c4, q2, h0, s2, a1.le, le_refl _, a3, a4, Lemma223.res_zero a1,
      Lemma223.res_one h0, k3, k4, Lemma223.isDir2 hc3 hc4⟩
  · have h0 : n3 ≠ 0 := by
      rcases hne with h | h | h | h
      · exact pos n3 n1 h a1.le
      · exact pos n3 n2 h a2.le
      · exact h
      · exact pos n3 n4 h a4
    obtain ⟨c4, hc4, k4⟩ := Lemma223.res_div q4 q3 h0 a4
    exact ⟨n3, 0, 0, 1, c4, q3, h0, s3, a1.le, a2.le, le_refl _, a4, Lemma223.res_zero a1,
      Lemma223.res_zero a2, Lemma223.res_one h0, k4, Lemma223.isDir3 hc4⟩
  · have h0 : n4 ≠ 0 := by
      rcases hne with h | h | h | h
      · exact pos n4 n1 h a1.le
      · exact pos n4 n2 h a2.le
      · exact pos n4 n3 h a3.le
      · exact h
    exact ⟨n4, 0, 0, 0, 1, q4, h0, s4, a1.le, a2.le, a3.le, le_refl _, Lemma223.res_zero a1,
      Lemma223.res_zero a2, Lemma223.res_zero a3, Lemma223.res_one h0, Lemma223.isDir4⟩

/-- **`‖N‖ ≤ 7^{-j}` gives `7^j ∣ N`** for an integer `N`. -/
theorem int_dvd_of_norm (j : ℕ) :
    ∀ {N : ℤ}, ‖(N : C7)‖ ≤ (7⁻¹ : ℝ) ^ j → (7 : ℤ) ^ j ∣ N := by
  induction j with
  | zero =>
    intro N _
    rw [pow_zero]
    exact one_dvd N
  | succ j ih =>
    intro N h
    have h7 : (7 : ℤ) ∣ N := by
      by_contra hn
      have hc : Nat.Coprime 7 N.natAbs := by
        rw [Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 7)]
        intro hd
        exact hn (by exact_mod_cast Int.ofNat_dvd_left.mpr hd)
      have h1 : ‖(N : C7)‖ = 1 := by
        rcases Int.natAbs_eq N with e | e
        · rw [e, Int.cast_natCast]
          exact C7.norm_natCast_eq_one hc
        · rw [e, Int.cast_neg, Int.cast_natCast, norm_neg]
          exact C7.norm_natCast_eq_one hc
      rw [h1] at h
      have hlt : (7⁻¹ : ℝ) ^ (j + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
    obtain ⟨N', rfl⟩ := h7
    have hN : ‖(N' : C7)‖ ≤ (7⁻¹ : ℝ) ^ j := by
      have e : ((7 * N' : ℤ) : C7) = 7 * (N' : C7) := by simp
      rw [e, norm_mul, C7.norm_seven, pow_succ] at h
      have h7pos : (0 : ℝ) < 7⁻¹ := by norm_num
      nlinarith [norm_nonneg (N' : C7)]
    obtain ⟨M, hM⟩ := ih hN
    exact ⟨M, by rw [hM, pow_succ]; ring⟩

/-! ## The chart of the third locus at a place -/

section Coords

variable (T W sc z1 z2 z3 z4 th a f Om n1 n2 n3 : C7)

theorem ev_y4 : eval (Norm22.wN T W sc z1 z2 z3 z4 th a f Om n1 n2 n3) Norm22.y4 = th := by
  rw [Norm22.y4, xC, eval_var, Norm22.wN29]

end Coords

theorem famL3_X : famL3.X = sub Norm22.yT (cC 1) := by
  unfold famL3
  with_reducible rfl

theorem famL3_Yc : famL3.Yc = sub Norm22.yW (cC 1) := by
  unfold famL3
  with_reducible rfl

theorem famL3_a : famL3.a = Norm22.yA := by
  unfold famL3
  with_reducible rfl

theorem famL3_b : famL3.b = add (neg Norm22.yA) Norm22.y1 := by
  unfold famL3
  with_reducible rfl

theorem famL3_d : famL3.d = add Norm22.yA Norm22.y2 := by
  unfold famL3
  with_reducible rfl

theorem famL3_B : famL3.B = add (sub (cC 1) Norm22.yF) Norm22.y3 := by
  unfold famL3
  with_reducible rfl

theorem famL3_C : famL3.C = Norm22.yF := by
  unfold famL3
  with_reducible rfl

theorem famL3_c1 : famL3.c1 = sub (smul 8 Norm22.yA) (cC 8) := by
  unfold famL3
  with_reducible rfl

theorem famL3_c1r : famL3.c1r =
    add (add (sub Norm22.yA (cC 1)) (pow nvC (sub (smul 2 Norm22.yF) (cC 1)) 2)) Norm22.y4 := by
  unfold famL3
  with_reducible rfl

theorem am8 : algebraMap ℚ C7 8 = 8 := map_ofNat (algebraMap ℚ C7) 8

/-- **The third locus at a place**: `T = X + 1`, the kept parameters `a, C`,
`Ω = Y - (W - 1)`, `n₁ = b + a`, `n₂ = d - a`, `n₃ = B + C - 1`,
`n₄ = 8(a - 1) r - (a - 1) - (2C - 1)²`. -/
theorem rep_L3 (X Y W sc z1 z2 z3 z4 a b d B C r : C7) :
    ChartRep16 famL3 (Norm22.wN (X + 1) W sc z1 z2 z3 z4
      (8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2) a C (Y - (W - 1)) (b + a) (d - a)
      (B + C - 1)) a b d B C r X Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [famL3_X, eval_sub, Norm22.ev_yT, Norm22.eval_cC, Nat.cast_one]
    ring
  · rw [famY, famL3_Yc, eval_add, eval_sub, Norm22.ev_yW, Norm22.eval_cC, Norm22.ev_yO,
      Nat.cast_one]
    ring
  · rw [famL3_a, Norm22.ev_yA]
  · rw [famL3_b, eval_add, eval_neg, Norm22.ev_yA, Norm22.ev_y1]
    ring
  · rw [famL3_d, eval_add, Norm22.ev_yA, Norm22.ev_y2]
    ring
  · rw [famL3_B, eval_add, eval_sub, Norm22.eval_cC, Norm22.ev_yF, Norm22.ev_y3, Nat.cast_one]
    ring
  · rw [famL3_C, Norm22.ev_yF]
  · rw [famL3_c1r, famL3_c1, eval_add, eval_add, eval_sub, eval_pow, eval_sub, eval_smul,
      eval_sub, eval_smul, Norm22.eval_cC, Norm22.eval_cC, Norm22.ev_yA, Norm22.ev_yF, ev_y4,
      Norm22.am2, am8, Nat.cast_one, Nat.cast_ofNat]
    ring

/-! ## A place of the fibre `p₀` -/

theorem lt_sub' {x y : C7} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x - y‖ < 1 := by
  rw [sub_eq_add_neg]
  exact nlt_add hx (by rw [norm_neg]; exact hy)

/-- **The census at a place of the fibre `p₀`.** With a scale `s` of norm `7^{-(k+1)}` and the
normal coordinates at most `‖s‖`, the derivation of the direction `(nᵢ/s)` announces a residue
`t₀`, and `X + 1 ≡ t₀`. -/
theorem p0_point {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {a b d B C r x y X Y : C7}
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ) (ca : ‖a‖ < 1) (cC : ‖C - 4‖ < 1)
    (P : Asm22.PtFacts a b d B C r m α β δ x y X Y) (hD : ‖hessDet a b d X Y‖ = 1)
    (Ix : Lem162.IntRoot x) (Iy : Lem162.IntRoot y) (hG : ‖X * Y + X + Y‖ < 1) {s : C7}
    (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {k : ℕ} (hsk : ‖s‖ = (7⁻¹ : ℝ) ^ (k + 1))
    (b1 : ‖b + a‖ ≤ ‖s‖) (b2 : ‖d - a‖ ≤ ‖s‖) (b3 : ‖B + C - 1‖ ≤ ‖s‖)
    (b4 : ‖8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2‖ ≤ ‖s‖) {c1 c2 c3 c4 : ℕ}
    (k1 : ‖(b + a) / s - (c1 : C7)‖ < 1) (k2 : ‖(d - a) / s - (c2 : C7)‖ < 1)
    (k3 : ‖(B + C - 1) / s - (c3 : C7)‖ < 1)
    (k4 : ‖(8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2) / s - (c4 : C7)‖ < 1)
    (hdir : Norm22.IsDir c1 c2 c3 c4) :
    ∃ t0 : ℕ, ptZ true famL3 0 4 c1 c2 c3 c4 = some t0 ∧ ‖X + 1 - (t0 : C7)‖ < 1 := by
  have nm : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  -- Lemma 16.2: `G` is smaller than the scale
  have he : (7 : ℤ) ^ (k + 1) ∣ α + β := by
    refine int_dvd_of_norm (k + 1) ?_
    have e : ((α + β : ℤ) : C7) = (m : C7) * (b + a) := by
      push_cast
      rw [← ha, ← hb]
      ring
    rw [e, norm_mul, nm, one_mul, ← hsk]
    exact b1
  have hf : (7 : ℤ) ^ (k + 1) ∣ β + δ := by
    refine int_dvd_of_norm (k + 1) ?_
    have e : ((β + δ : ℤ) : C7) = (m : C7) * ((b + a) + (d - a)) := by
      push_cast
      rw [← hb, ← hd]
      ring
    rw [e, norm_mul, nm, one_mul, ← hsk]
    exact nle_add b1 b2
  have hG2 := Lem162.lemma162 hm ha hb hd P.ux P.u1x P.uy P.u1y P.hXx P.hYy P.E1 P.E2 hD Ix Iy
    hG he hf
  have hGs : ‖X * Y + X + Y‖ < ‖s‖ := by
    rw [hsk]
    refine lt_of_le_of_lt hG2 ?_
    rw [pow_succ (7⁻¹ : ℝ) (k + 1)]
    have hp : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := pow_pos (by norm_num) _
    nlinarith
  -- the point of the chart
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
  have hOm : ‖Y - (W - 1)‖ = ‖X * Y + X + Y‖ := by
    have e : W * (X * Y + X + Y) = Y - (W - 1) := by
      have e1 : X * Y + X + Y = (X + 1) * (Y + 1) - 1 := by ring
      rw [e1, mul_sub, ← mul_assoc, mul_comm W (X + 1), hTW, one_mul, mul_one]
      ring
    have nW : ‖W‖ = 1 := by
      rw [hWd, norm_inv, hT, inv_one]
    rw [← e, norm_mul, nW, one_mul]
  have hom : ‖(Y - (W - 1)) / s‖ < 1 := by
    rw [norm_div, hOm, div_lt_one (norm_pos_iff.mpr hs0)]
    exact hGs
  have hU : ∀ w : ℕ → C7, w 0 = X + 1 → ‖eval w (Norm22.unit1 true)‖ = 1 := by
    intro w hw0
    rw [Norm22.eval_unit1_true, hw0, add_sub_cancel_right]
    exact P.uX
  have hC1 : ‖C‖ ≤ 1 := by
    have h4 : ‖C - ((4 : ℕ) : C7)‖ < 1 := by
      rw [Nat.cast_ofNat]
      exact cC
    exact int_of_cong h4
  have ca' : ‖a - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact ca
  have cf : ‖C - ((4 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_ofNat]
    exact cC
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
  have hchk : famChk famL3 = true := famChk_of_allZ famAllZ_L3
  have hfib : fibChkZ true (famG famL3) (famDc famL3) 0 4 = true :=
    fibChkZ_of_allZ famAllZ_L3 (by simp [fibs165])
  exact normal_dirZ hchk hfib (rep_L3 X Y W s ((b + a) / s) ((d - a) / s) ((B + C - 1) / s)
      ((8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2) / s) a b d B C r) hTW hT hU ca.le hC1
    hs0 hs hom (Norm22.sc_div hs0) (Norm22.sc_div hs0) (Norm22.sc_div hs0) (Norm22.sc_div hs0)
    (Norm22.sc_div hs0) ca' cf k1 k2 k3 k4 hD hP1 hPj hdir

/-! ## Two places, and the count -/

/-- The fourth normal coordinate is small at the fibre `p₀`. -/
theorem n4_small {a r C : C7} (ca : ‖a‖ < 1) (cr : ‖r - 1‖ < 1) (cC : ‖C - 4‖ < 1) :
    ‖8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2‖ < 1 := by
  have i8 : ‖(8 : C7)‖ ≤ 1 := by exact_mod_cast norm_nat_le 8
  have i4 : ‖(4 : C7)‖ ≤ 1 := by exact_mod_cast norm_nat_le 4
  have i28 : ‖(28 : C7)‖ ≤ 1 := by exact_mod_cast norm_nat_le 28
  have ir : ‖r - 1‖ ≤ 1 := cr.le
  have iC : ‖C - 4‖ ≤ 1 := cC.le
  have hs7 : ∀ z : C7, ‖z‖ ≤ 1 → ‖7 * z‖ < 1 := fun z hz =>
    lt_of_le_of_lt (norm_seven_mul_le z hz) (by norm_num)
  have m1 : ∀ u v : C7, ‖u‖ ≤ 1 → ‖v‖ < 1 → ‖u * v‖ < 1 := by
    intro u v hu hv
    rw [norm_mul]
    calc ‖u‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      _ = ‖v‖ := one_mul _
      _ < 1 := hv
  have e : 8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2 =
      7 * a + 8 * (a * (r - 1)) - 8 * (r - 1) - 7 * (4 * (C - 4)) - 4 * ((C - 4) * (C - 4)) -
        7 * 8 := by ring
  rw [e]
  refine lt_sub' (lt_sub' (lt_sub' (lt_sub' (nlt_add (hs7 a ca.le) ?_) ?_) ?_) ?_) ?_
  · exact m1 _ _ i8 (m1 _ _ ca.le cr)
  · exact m1 _ _ i8 cr
  · exact hs7 _ (by rw [norm_mul]; exact mul_le_one₀ i4 (norm_nonneg _) iC)
  · exact m1 _ _ i4 (m1 _ _ iC cC)
  · exact hs7 _ i8

/-- **Two determinant-unit places of the fibre `p₀` have the same residues of `X` and `Y`**,
unless the parameters lie on the third exact locus. -/
theorem p0_pair {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) {a b d B C r : C7}
    (qa : Lemma223.IsRat a) (qb : Lemma223.IsRat b) (qd : Lemma223.IsRat d)
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ) (ca : ‖a‖ < 1) (cb : ‖b‖ < 1)
    (cd : ‖d‖ < 1) (cB : ‖B - 4‖ < 1) (cC : ‖C - 4‖ < 1) (cr : ‖r - 1‖ < 1)
    (hne : b + a ≠ 0 ∨ d - a ≠ 0 ∨ B + C - 1 ≠ 0 ∨
      8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2 ≠ 0)
    {x y X Y x' y' X' Y' : C7}
    (P : Asm22.PtFacts a b d B C r m α β δ x y X Y) (hD : ‖hessDet a b d X Y‖ = 1)
    (Ix : Lem162.IntRoot x) (Iy : Lem162.IntRoot y)
    (P' : Asm22.PtFacts a b d B C r m α β δ x' y' X' Y') (hD' : ‖hessDet a b d X' Y'‖ = 1)
    (Ix' : Lem162.IntRoot x') (Iy' : Lem162.IntRoot y') :
    ‖X - X'‖ < 1 ∧ ‖Y - Y'‖ < 1 := by
  -- the normal coordinates are small
  have s1 : ‖b + a‖ < 1 := nlt_add cb ca
  have s2 : ‖d - a‖ < 1 := lt_sub' cd ca
  have s3 : ‖B + C - 1‖ < 1 := by
    have e : B + C - 1 = (B - 4) + (C - 4) + 7 * 1 := by ring
    rw [e]
    exact nlt_add (nlt_add cB cC)
      (lt_of_le_of_lt (norm_seven_mul_le 1 (le_of_eq norm_one)) (by norm_num))
  have s4 := n4_small ca cr cC
  have q8 : Lemma223.IsRat (8 : C7) := ⟨8, by norm_num⟩
  have q4' : Lemma223.IsRat (8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2) :=
    (((q8.mul (qa.sub Lemma223.isRat_one)).mul qr).sub (qa.sub Lemma223.isRat_one)).sub
      (((Lemma223.isRat_two.mul qC).sub Lemma223.isRat_one).pow 2)
  obtain ⟨s, c1, c2, c3, c4, qs, hs0, hs, b1, b2, b3, b4, k1, k2, k3, k4, hdir⟩ :=
    select_dir' (qb.add qa) (qd.sub qa) ((qB.add qC).sub Lemma223.isRat_one) q4' hne s1 s2 s3 s4
  obtain ⟨sq, rfl⟩ := qs
  have hsq0 : sq ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero] at hs0
    exact hs0 rfl
  obtain ⟨k, hsk⟩ := Asm24.rat_norm_pow hsq0 hs
  -- the residue points lie on the curve
  have hG := on_curve_p0 ca cb cd cB cC cr P.uX P.uX1 P.uY P.uY1 hD P.h1 P.hl
  have hG' := on_curve_p0 ca cb cd cB cC cr P'.uX P'.uX1 P'.uY P'.uY1 hD' P'.h1 P'.hl
  -- the two points
  obtain ⟨t0, e0, hT⟩ := p0_point hm ha hb hd ca cC P hD Ix Iy hG hs0 hs hsk b1 b2 b3 b4 k1 k2
    k3 k4 hdir
  obtain ⟨t0', e0', hT'⟩ := p0_point hm ha hb hd ca cC P' hD' Ix' Iy' hG' hs0 hs hsk b1 b2 b3 b4
    k1 k2 k3 k4 hdir
  have et : t0 = t0' := Lemma223.same_pt e0 e0'
  rw [← et] at hT'
  have hTT : ‖(X + 1) - (X' + 1)‖ < 1 := Lemma223.cg_trans hT (Lemma223.cg_symm hT')
  have hXX : ‖X - X'‖ < 1 := by
    have e : X - X' = (X + 1) - (X' + 1) := by ring
    rw [e]
    exact hTT
  refine ⟨hXX, ?_⟩
  have n1 : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact P.uX1
  have n1' : ‖X' + 1‖ = 1 := by
    rw [add_comm]
    exact P'.uX1
  have hinv : ‖(X + 1)⁻¹ - (X' + 1)⁻¹‖ < 1 := Lemma223.inv_cg n1 n1' hTT
  have hO : ‖Y - ((X + 1)⁻¹ - 1)‖ < 1 :=
    Norm22.Om_dual P.uX1 (by rw [← add_assoc]; exact hG)
  have hO' : ‖Y' - ((X' + 1)⁻¹ - 1)‖ < 1 :=
    Norm22.Om_dual P'.uX1 (by rw [← add_assoc]; exact hG')
  have e : Y - Y' = (Y - ((X + 1)⁻¹ - 1)) + -(Y' - ((X' + 1)⁻¹ - 1)) +
      ((X + 1)⁻¹ - (X' + 1)⁻¹) := by ring
  rw [e]
  exact nlt_add (nlt_add hO (by rw [norm_neg]; exact hO')) hinv

/-- **At most one determinant-unit place in the fibre `p₀`**, or the parameters lie on the
third exact locus and then `G = XY + X + Y = 0` at every place (Section 16.5). -/
theorem card_p0 {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (qa : Lemma223.IsRat a) (qb : Lemma223.IsRat b)
    (qd : Lemma223.IsRat d) (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C)
    (qr : Lemma223.IsRat r) (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (ca : ‖a‖ < 1) (cb : ‖b‖ < 1) (cd : ‖d‖ < 1) (cB : ‖B - 4‖ < 1) (cC : ‖C - 4‖ < 1)
    (cr : ‖r - 1‖ < 1) (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) (Ix : ∀ i, Lem162.IntRoot (x i))
    (Iy : ∀ i, Lem162.IntRoot (y i)) :
    Fintype.card ι ≤ 1 ∨ ∀ i, X i * Y i + X i + Y i = 0 := by
  by_cases hne : b + a ≠ 0 ∨ d - a ≠ 0 ∨ B + C - 1 ≠ 0 ∨
      8 * (a - 1) * r - (a - 1) - (2 * C - 1) ^ 2 ≠ 0
  · left
    refine Fintype.card_le_one_iff.mpr fun i j => ?_
    have P := hpt i
    have Q := hpt j
    obtain ⟨nXX, nYY⟩ := p0_pair hm qa qb qd qB qC qr ha hb hd ca cb cd cB cC cr hne Q (hDu j)
      (Ix j) (Iy j) P (hDu i) (Ix i) (Iy i)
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
  · right
    intro i
    have P := hpt i
    push_neg at hne
    obtain ⟨h1, h2, -, -⟩ := hne
    have hG := on_curve_p0 ca cb cd cB cC cr P.uX P.uX1 P.uY P.uY1 (hDu i) P.h1 P.hl
    have hab : α + β = 0 := by
      have e : ((α + β : ℤ) : C7) = (m : C7) * (b + a) := by
        push_cast
        rw [← ha, ← hb]
        ring
      rw [h1, mul_zero] at e
      exact_mod_cast e
    have hbd : β + δ = 0 := by
      have e : ((β + δ : ℤ) : C7) = (m : C7) * ((b + a) + (d - a)) := by
        push_cast
        rw [← hb, ← hd]
        ring
      rw [h1, h2, add_zero, mul_zero] at e
      exact_mod_cast e
    exact Lem162.lemma162_zero hm P.ux P.u1x P.uy P.u1y P.hXx P.hYy P.E1 P.E2 hG hab hbd

end NahmDR.Sec16
