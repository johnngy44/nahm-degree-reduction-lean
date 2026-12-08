import NahmDR.Sec16XRep
import NahmDR.Sec16XL4
import NahmDR.Sec161L3

/-!
# Lemma 16.1 on the fourth exact locus

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.1 and
16.2. The representative `(0, 0, 0, 1, 1, 0)` of the fourth locus (`a = d = t`, `b = -t`,
`B = C = 1`, `8 (t - 1) r = t`, curve `XY + X + Y = 0`): the residue point of every
determinant-unit place lies on the curve (`on_curve0`), the chart is `famL4` with the kept
parameter `a` and the five normal coordinates `b + a`, `d - a`, `B - 1`, `8 (a - 1) r - a`,
`C - 1`.

* `L4_point`: with a rational scale and a normalized direction, the census of `Sec16XL4.lean`
  gives the radical `rad`, and `rad(X + 1)` is small.
* `L4_exact`: on the locus itself, `XY + X + Y = 0` (phase A with the scale `Ω`).
* `card_L4`: at most four determinant-unit places, or the parameters lie on the locus
  (`b = -a`, `d = a`) and `XY + X + Y = 0` at every place (then the real signed Nahm equations
  force `x = y = 2`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.FPoly

namespace NahmDR.Sec16

/-- **Lemma 16.1 at a place of the fourth locus.** -/
theorem L4_point {m : ℕ} {α β δ : ℤ} {a b d B C r x y X Y : C7} {k : ℕ}
    (hchk : famChkX ex5 famL4 = true)
    (hfib : fibChkX true ([3, 4, 5, 6] ++ ex5.map Prod.snd) (famGX ex5 famL4) (famDc famL4) 0 0
      k = true)
    (ca : ‖a‖ < 1) (P : Asm22.PtFacts a b d B C r m α β δ x y X Y)
    (hD : ‖hessDet a b d X Y‖ = 1) (hG : ‖X * Y + X + Y‖ < 1) {s : C7} (hs0 : s ≠ 0)
    (hs : ‖s‖ < 1) (b1 : ‖b + a‖ ≤ ‖s‖) (b2 : ‖d - a‖ ≤ ‖s‖) (b3 : ‖B - 1‖ ≤ ‖s‖)
    (b4 : ‖8 * (a - 1) * r - a‖ ≤ ‖s‖) (b5 : ‖C - 1‖ ≤ ‖s‖) {c1 c2 c3 c4 c5 : ℕ}
    (k1 : ‖(b + a) / s - (c1 : C7)‖ < 1) (k2 : ‖(d - a) / s - (c2 : C7)‖ < 1)
    (k3 : ‖(B - 1) / s - (c3 : C7)‖ < 1) (k4 : ‖(8 * (a - 1) * r - a) / s - (c4 : C7)‖ < 1)
    (k5 : ‖(C - 1) / s - (c5 : C7)‖ < 1) (hdir : IsDirL [c1, c2, c3, c4, c5]) :
    ∃ rad : FPoly.FP, finX true ex5 famL4 0 0 [c1, c2, c3, c4, c5] = some rad ∧
      rad.length ≤ k + 1 ∧ fzero rad = false ∧ ‖hornerC (X + 1) rad‖ < 1 := by
  have hT : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact P.uX1
  have hT0 : X + 1 ≠ 0 := by
    intro e
    rw [e, norm_zero] at hT
    exact absurd hT zero_ne_one
  have hTW : (X + 1) * (X + 1)⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hOm : ‖Y - ((X + 1)⁻¹ - 1)‖ < 1 := by
    rw [om_dual hT]
    exact hG
  have hU : ∀ v : ℕ → C7, v 0 = X + 1 → ‖eval v (Norm22.unit1 true)‖ = 1 := by
    intro v hv
    rw [Norm22.eval_unit1_true, hv, add_sub_cancel_right]
    exact P.uX
  obtain ⟨hP1, hPj⟩ := psi_eqsX P
  exact place_root5 hchk hfib
    (fun s' v1 v2 v3 v4 v5 => rep_L4 X Y (X + 1)⁻¹ s' v1 v2 v3 v4 v5 0 a b d B C r)
    hTW hT hU hOm ca.le (sub0_lt ca) hs0 hs b1 b2 b3 b4 b5 k1 k2 k3 k4 k5 hdir hD hP1 hPj

/-- **On the fourth locus itself** a place on the curve has `XY + X + Y = 0`. -/
theorem L4_exact {m : ℕ} {α β δ : ℤ} {a b d B C r x y X Y : C7} {k : ℕ}
    (hchk : famChkX ex5 famL4 = true)
    (hfib : fibChkX true ([3, 4, 5, 6] ++ ex5.map Prod.snd) (famGX ex5 famL4) (famDc famL4) 0 0
      k = true)
    (ca : ‖a‖ < 1) (P : Asm22.PtFacts a b d B C r m α β δ x y X Y)
    (hD : ‖hessDet a b d X Y‖ = 1) (hG : ‖X * Y + X + Y‖ < 1) (h1 : b + a = 0) (h2 : d - a = 0)
    (h3 : B - 1 = 0) (h4 : 8 * (a - 1) * r - a = 0) (h5 : C - 1 = 0) :
    X * Y + X + Y = 0 := by
  have hT : ‖X + 1‖ = 1 := by
    rw [add_comm]
    exact P.uX1
  have hT0 : X + 1 ≠ 0 := by
    intro e
    rw [e, norm_zero] at hT
    exact absurd hT zero_ne_one
  have hTW : (X + 1) * (X + 1)⁻¹ = 1 := mul_inv_cancel₀ hT0
  have hOm : ‖Y - ((X + 1)⁻¹ - 1)‖ < 1 := by
    rw [om_dual hT]
    exact hG
  have hU : ∀ v : ℕ → C7, v 0 = X + 1 → ‖eval v (Norm22.unit1 true)‖ = 1 := by
    intro v hv
    rw [Norm22.eval_unit1_true, hv, add_sub_cancel_right]
    exact P.uX
  obtain ⟨hP1, hPj⟩ := psi_eqsX P
  have hO := place_exact5 hchk hfib
    (fun s' v1 v2 v3 v4 v5 => rep_L4 X Y (X + 1)⁻¹ s' v1 v2 v3 v4 v5 0 a b d B C r)
    hTW hT hU hOm ca.le (sub0_lt ca) h1 h2 h3 h4 h5 hD hP1 hPj
  have e : (X + 1)⁻¹ * (X * Y + X + Y) = Y - ((X + 1)⁻¹ - 1) := by
    have e1 : X * Y + X + Y = (X + 1) * (Y + 1) - 1 := by ring
    rw [e1, mul_sub, ← mul_assoc, inv_mul_cancel₀ hT0, one_mul, mul_one]
    ring
  rw [← e] at hO
  exact (mul_eq_zero.mp hO).resolve_left (inv_ne_zero hT0)

/-- **At most four places on the fourth locus** (Lemma 16.1) at the representative
`(0, 0, 0, 1, 1, 0)`, or the parameters lie on the locus (`b = -a`, `d = a`) and
`XY + X + Y = 0` at every place.
`F₀ ≡ c X² Y² (XY + X + Y)` there (`onCurveChk`). -/
theorem card_L4 {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (qa : Lemma223.IsRat a) (qb : Lemma223.IsRat b) (qd : Lemma223.IsRat d)
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {c : ZMod 7} (hc : c ≠ 0) (hon : onCurveChk 1 1 0 c gXYXY = true)
    (ca : ‖a‖ < 1) (cb : ‖b‖ < 1) (cd : ‖d‖ < 1) (cB : ‖B - 1‖ < 1) (cC : ‖C - 1‖ < 1)
    (cr : ‖r‖ < 1) (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) :
    Fintype.card ι ≤ 4 ∨ (b + a = 0 ∧ d - a = 0 ∧ ∀ i, X i * Y i + X i + Y i = 0) := by
  classical
  have hchk : famChkX ex5 famL4 = true := famChkX_of_all famAllX_L4
  have hfib : fibChkX true ([3, 4, 5, 6] ++ ex5.map Prod.snd) (famGX ex5 famL4) (famDc famL4)
      0 0 4 = true := fibChkX_of_all famAllX_L4 (by decide)
  have cB' : ‖B - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_one]
    exact cB
  have cC' : ‖C - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_one]
    exact cC
  have hG : ∀ i, ‖X i * Y i + X i + Y i‖ < 1 := fun i =>
    on_curve0 hc hon ca cb cd cB' cC' (sub0_lt cr) (hpt i).uX (hpt i).uX1 (hpt i).uY
      (hpt i).uY1 (hDu i) (hpt i).h1 (hpt i).hl
  -- the normal coordinates are small
  have rA := RK_zero_of_small ca
  have rR := RK_zero_of_small cr
  have s1 : ‖b + a‖ < 1 := nlt_add cb ca
  have s2 : ‖d - a‖ < 1 := lt_sub' cd ca
  have r8 : Kap14.RK (8 : Kap14.κ7) (8 : C7) := by
    have h := Kap14.RK.nat 8
    simpa using h
  have s4 : ‖8 * (a - 1) * r - a‖ < 1 :=
    (((r8.mul (rA.sub Kap14.RK.one)).mul rR).sub rA).eq_zero_iff.mp (by ring)
  by_cases hne : b + a ≠ 0 ∨ d - a ≠ 0 ∨ B - 1 ≠ 0 ∨ 8 * (a - 1) * r - a ≠ 0 ∨ C - 1 ≠ 0
  · left
    have q8 : Lemma223.IsRat (8 : C7) := ⟨8, by norm_num⟩
    have hq : ∀ n ∈ [b + a, d - a, B - 1, 8 * (a - 1) * r - a, C - 1], Lemma223.IsRat n := by
      intro n hn
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · exact qb.add qa
      · exact qd.sub qa
      · exact qB.sub Lemma223.isRat_one
      · exact ((q8.mul (qa.sub Lemma223.isRat_one)).mul qr).sub qa
      · exact qC.sub Lemma223.isRat_one
    have hsm : ∀ n ∈ [b + a, d - a, B - 1, 8 * (a - 1) * r - a, C - 1], ‖n‖ < 1 := by
      intro n hn
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · exact s1
      · exact s2
      · exact cB
      · exact s4
      · exact cC
    have hne' : ∃ n ∈ [b + a, d - a, B - 1, 8 * (a - 1) * r - a, C - 1], n ≠ 0 := by
      rcases hne with h | h | h | h | h
      · exact ⟨b + a, by simp, h⟩
      · exact ⟨d - a, by simp, h⟩
      · exact ⟨B - 1, by simp, h⟩
      · exact ⟨8 * (a - 1) * r - a, by simp, h⟩
      · exact ⟨C - 1, by simp, h⟩
    obtain ⟨s, cs, -, hs0, hs, hle, hdir, hf2⟩ := select_dirL _ hq hne' hsm
    obtain ⟨c1, c2, c3, c4, c5, rfl, k1, k2, k3, k4, k5⟩ := forall₂_five hf2
    have hpl : ∀ i, ∃ rad : FPoly.FP, finX true ex5 famL4 0 0 [c1, c2, c3, c4, c5] = some rad ∧
        rad.length ≤ 4 + 1 ∧ fzero rad = false ∧ ‖hornerC (X i + 1) rad‖ < 1 := fun i =>
      L4_point hchk hfib ca (hpt i) (hDu i) (hG i) hs0 hs (hle (b + a) (by simp))
        (hle (d - a) (by simp)) (hle (B - 1) (by simp)) (hle (8 * (a - 1) * r - a) (by simp))
        (hle (C - 1) (by simp)) k1 k2 k3 k4 k5 hdir
    by_cases hι : Nonempty ι
    · obtain ⟨i0⟩ := hι
      obtain ⟨rad, hrad, hlen, hz, -⟩ := hpl i0
      have hroot : ∀ i, BPoly.ev1 Kap14.φκ (Kap14.res (X i + 1)) rad = 0 := by
        intro i
        obtain ⟨rad', hrad', -, -, hsm'⟩ := hpl i
        have e : rad' = rad := Option.some.inj (hrad'.symm.trans hrad)
        rw [e] at hsm'
        have hT : ‖X i + 1‖ ≤ 1 := by
          rw [add_comm]
          exact (hpt i).uX1.le
        exact root_of_small hT hsm'
      have hres : Function.Injective fun i => Kap14.res (X i + 1) := by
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
      rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hres]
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
    obtain ⟨h1, h2, h3, h4, h5⟩ := hne
    exact ⟨h1, h2, fun i => L4_exact hchk hfib ca (hpt i) (hDu i) (hG i) h1 h2 h3 h4 h5⟩

end NahmDR.Sec16
