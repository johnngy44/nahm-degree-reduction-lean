import NahmDR.Sec16XRep
import NahmDR.Sec16XZC
import NahmDR.Sec161L3

/-!
# Lemma 16.1 at the zero centre

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.1 and
16.2. The representative `(0, 0, 0, 0, 0, 0)`: all six parameters `a, b, d, B, C, r` are small,
the residue point of every determinant-unit place lies on `XY + X + Y = 0` (`on_curve0`), and
the six parameters are the normal coordinates of the chart `famZC`.

* `ZC_point`: with a rational scale `s` and a normalized direction of the six parameters divided
  by `s`, the census of `Sec16XZC.lean` gives the radical `rad`, and `rad(X + 1)` is small.
* `card_ZC`: at most four determinant-unit places, or the matrix is zero (`a = b = d = 0`; then
  the real signed Nahm equations force `x = y = 2`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.FPoly

namespace NahmDR.Sec16

/-- **Lemma 16.1 at a place of the zero centre.** The residue point lies on `XY + X + Y = 0`;
with a rational scale `s` and a normalized direction of `b, d, B, r, C, a` divided by `s`, the
census gives the radical `rad` of the direction, and `rad(X + 1)` is small. -/
theorem ZC_point {m : ℕ} {α β δ : ℤ} {a b d B C r x y X Y : C7} {k : ℕ}
    (hchk : famChkX ex6 famZC = true)
    (hfib : fibChkX true ([3, 4, 5, 6] ++ ex6.map Prod.snd) (famGX ex6 famZC) (famDc famZC) 0 0
      k = true)
    (P : Asm22.PtFacts a b d B C r m α β δ x y X Y) (hD : ‖hessDet a b d X Y‖ = 1)
    (hG : ‖X * Y + X + Y‖ < 1) {s : C7} (hs0 : s ≠ 0) (hs : ‖s‖ < 1)
    (b1 : ‖b‖ ≤ ‖s‖) (b2 : ‖d‖ ≤ ‖s‖) (b3 : ‖B‖ ≤ ‖s‖) (b4 : ‖r‖ ≤ ‖s‖) (b5 : ‖C‖ ≤ ‖s‖)
    (b6 : ‖a‖ ≤ ‖s‖) {c1 c2 c3 c4 c5 c6 : ℕ} (k1 : ‖b / s - (c1 : C7)‖ < 1)
    (k2 : ‖d / s - (c2 : C7)‖ < 1) (k3 : ‖B / s - (c3 : C7)‖ < 1)
    (k4 : ‖r / s - (c4 : C7)‖ < 1) (k5 : ‖C / s - (c5 : C7)‖ < 1)
    (k6 : ‖a / s - (c6 : C7)‖ < 1) (hdir : IsDirL [c1, c2, c3, c4, c5, c6]) :
    ∃ rad : FPoly.FP, finX true ex6 famZC 0 0 [c1, c2, c3, c4, c5, c6] = some rad ∧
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
  exact place_root6 hchk hfib
    (fun s' v1 v2 v3 v4 v5 v6 => rep_ZC X Y (X + 1)⁻¹ s' v1 v2 v3 v4 v5 v6 a b d B C r)
    hTW hT hU hOm hs0 hs b1 b2 b3 b4 b5 b6 k1 k2 k3 k4 k5 k6 hdir hD hP1 hPj

/-- **At most four places at the zero centre** (Lemma 16.1): the residues of `a, b, d, B, C, r`
are `0` and `F₀ ≡ c X² Y² (XY + X + Y)` there (`onCurveChk`); or the matrix is zero. -/
theorem card_ZC {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (qa : Lemma223.IsRat a) (qb : Lemma223.IsRat b) (qd : Lemma223.IsRat d)
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {c : ZMod 7} (hc : c ≠ 0) (hon : onCurveChk 0 0 0 c gXYXY = true)
    (ca : ‖a‖ < 1) (cb : ‖b‖ < 1) (cd : ‖d‖ < 1) (cB : ‖B‖ < 1) (cC : ‖C‖ < 1)
    (cr : ‖r‖ < 1) (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) :
    Fintype.card ι ≤ 4 ∨ (a = 0 ∧ b = 0 ∧ d = 0) := by
  classical
  have hchk : famChkX ex6 famZC = true := famChkX_of_all famAllX_ZC
  have hfib : fibChkX true ([3, 4, 5, 6] ++ ex6.map Prod.snd) (famGX ex6 famZC) (famDc famZC)
      0 0 4 = true := fibChkX_of_all famAllX_ZC (by decide)
  have hG : ∀ i, ‖X i * Y i + X i + Y i‖ < 1 := fun i =>
    on_curve0 hc hon ca cb cd (sub0_lt cB) (sub0_lt cC) (sub0_lt cr) (hpt i).uX (hpt i).uX1
      (hpt i).uY (hpt i).uY1 (hDu i) (hpt i).h1 (hpt i).hl
  by_cases hne : b ≠ 0 ∨ d ≠ 0 ∨ B ≠ 0 ∨ r ≠ 0 ∨ C ≠ 0 ∨ a ≠ 0
  · left
    -- the direction of the six normal coordinates
    have hq : ∀ n ∈ [b, d, B, r, C, a], Lemma223.IsRat n := by
      intro n hn
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
      · exact qb
      · exact qd
      · exact qB
      · exact qr
      · exact qC
      · exact qa
    have hsm : ∀ n ∈ [b, d, B, r, C, a], ‖n‖ < 1 := by
      intro n hn
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
      · exact cb
      · exact cd
      · exact cB
      · exact cr
      · exact cC
      · exact ca
    have hne' : ∃ n ∈ [b, d, B, r, C, a], n ≠ 0 := by
      rcases hne with h | h | h | h | h | h
      · exact ⟨b, by simp, h⟩
      · exact ⟨d, by simp, h⟩
      · exact ⟨B, by simp, h⟩
      · exact ⟨r, by simp, h⟩
      · exact ⟨C, by simp, h⟩
      · exact ⟨a, by simp, h⟩
    obtain ⟨s, cs, -, hs0, hs, hle, hdir, hf2⟩ :=
      select_dirL [b, d, B, r, C, a] hq hne' hsm
    obtain ⟨c1, c2, c3, c4, c5, c6, rfl, k1, k2, k3, k4, k5, k6⟩ := forall₂_six hf2
    have hpl : ∀ i, ∃ rad : FPoly.FP, finX true ex6 famZC 0 0 [c1, c2, c3, c4, c5, c6] = some rad ∧
        rad.length ≤ 4 + 1 ∧ fzero rad = false ∧ ‖hornerC (X i + 1) rad‖ < 1 := fun i =>
      ZC_point hchk hfib (hpt i) (hDu i) (hG i) hs0 hs (hle b (by simp)) (hle d (by simp))
        (hle B (by simp)) (hle r (by simp)) (hle C (by simp)) (hle a (by simp)) k1 k2 k3 k4 k5
        k6 hdir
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
    obtain ⟨h1, h2, -, -, -, h6⟩ := hne
    exact ⟨h6, h1, h2⟩

end NahmDR.Sec16
