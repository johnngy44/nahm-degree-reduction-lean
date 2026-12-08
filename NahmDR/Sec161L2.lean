import NahmDR.Sec16XRep
import NahmDR.Sec16XL2
import NahmDR.Sec161L1

/-!
# Lemma 16.1 on the second exact locus

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.1 and
16.2. The three representatives `(0, 1, t₀, 2, C₀, r₀)` of the second locus (`a = 0`, `b = 1`,
`d = t`, `B = 2`, `C = t - 1/2`, `24 t r = t + 12 (t - 1/2)²`, curve `XY = 1`), with
`t₀ = 1, 2, 3`: the chart `famL2` with the kept parameter `d` and the five normal coordinates
`a`, `b - 1`, `B - 2`, `24 d r - d - 3 (2d - 1)²`, `C - (d - 1/2)`.

* `L2_point`, `L2_exact`: Lemma 16.1 at a place on the curve, and phase A on the locus itself.
* `card_L2`: the places on the curve are at most `k` (the census), those off the curve at most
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

/-- **Lemma 16.1 at a place of the second locus on the curve.** -/
theorem L2_point {m : ℕ} {α β δ : ℤ} {a b d B C r x y X Y : C7} {t0 k : ℕ}
    (hchk : famChkX ex5 famL2 = true)
    (hfib : fibChkX false ([3, 4, 5, 6] ++ ex5.map Prod.snd) (famGX ex5 famL2) (famDc famL2) t0
      0 k = true)
    (cd : ‖d - t0‖ < 1) (P : Asm22.PtFacts a b d B C r m α β δ x y X Y)
    (hD : ‖hessDet a b d X Y‖ = 1) (hG : ‖X * Y - 1‖ < 1) {s : C7} (hs0 : s ≠ 0)
    (hs : ‖s‖ < 1) (b1 : ‖a‖ ≤ ‖s‖) (b2 : ‖b - 1‖ ≤ ‖s‖) (b3 : ‖B - 2‖ ≤ ‖s‖)
    (b4 : ‖24 * d * r - d - 3 * (2 * d - 1) ^ 2‖ ≤ ‖s‖) (b5 : ‖C - (d - 1 / 2)‖ ≤ ‖s‖)
    {c1 c2 c3 c4 c5 : ℕ} (k1 : ‖a / s - (c1 : C7)‖ < 1) (k2 : ‖(b - 1) / s - (c2 : C7)‖ < 1)
    (k3 : ‖(B - 2) / s - (c3 : C7)‖ < 1)
    (k4 : ‖(24 * d * r - d - 3 * (2 * d - 1) ^ 2) / s - (c4 : C7)‖ < 1)
    (k5 : ‖(C - (d - 1 / 2)) / s - (c5 : C7)‖ < 1) (hdir : IsDirL [c1, c2, c3, c4, c5]) :
    ∃ rad : FPoly.FP, finX false ex5 famL2 t0 0 [c1, c2, c3, c4, c5] = some rad ∧
      rad.length ≤ k + 1 ∧ fzero rad = false ∧ ‖hornerC X rad‖ < 1 := by
  have hX0 : X ≠ 0 := by
    intro e
    have h := P.uX
    rw [e, norm_zero] at h
    exact zero_ne_one h
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hX0
  have hOm : ‖Y - X⁻¹‖ < 1 := by
    rw [om_L1 P.uX]
    exact hG
  have hU : ∀ v : ℕ → C7, v 0 = X → ‖eval v (Norm22.unit1 false)‖ = 1 := by
    intro v hv
    rw [Norm22.eval_unit1_false, hv, add_comm]
    exact P.uX1
  obtain ⟨hP1, hPj⟩ := psi_eqsX P
  exact place_root5 hchk hfib
    (fun s' v1 v2 v3 v4 v5 => rep_L2 X Y X⁻¹ s' v1 v2 v3 v4 v5 0 a b d B C r)
    hTW P.uX hU hOm (int_of_cong cd) cd hs0 hs b1 b2 b3 b4 b5 k1 k2 k3 k4 k5 hdir hD hP1 hPj

/-- **On the second locus itself** a place on the curve has `XY = 1`. -/
theorem L2_exact {m : ℕ} {α β δ : ℤ} {a b d B C r x y X Y : C7} {t0 k : ℕ}
    (hchk : famChkX ex5 famL2 = true)
    (hfib : fibChkX false ([3, 4, 5, 6] ++ ex5.map Prod.snd) (famGX ex5 famL2) (famDc famL2) t0
      0 k = true)
    (cd : ‖d - t0‖ < 1) (P : Asm22.PtFacts a b d B C r m α β δ x y X Y)
    (hD : ‖hessDet a b d X Y‖ = 1) (hG : ‖X * Y - 1‖ < 1) (h1 : a = 0) (h2 : b - 1 = 0)
    (h3 : B - 2 = 0) (h4 : 24 * d * r - d - 3 * (2 * d - 1) ^ 2 = 0)
    (h5 : C - (d - 1 / 2) = 0) :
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
  have hU : ∀ v : ℕ → C7, v 0 = X → ‖eval v (Norm22.unit1 false)‖ = 1 := by
    intro v hv
    rw [Norm22.eval_unit1_false, hv, add_comm]
    exact P.uX1
  obtain ⟨hP1, hPj⟩ := psi_eqsX P
  have hO := place_exact5 hchk hfib
    (fun s' v1 v2 v3 v4 v5 => rep_L2 X Y X⁻¹ s' v1 v2 v3 v4 v5 0 a b d B C r)
    hTW P.uX hU hOm (int_of_cong cd) cd h1 h2 h3 h4 h5 hD hP1 hPj
  have e : X * Y - 1 = X * (Y - X⁻¹) := by
    rw [mul_sub, hTW]
  rw [← sub_eq_zero, e, hO, mul_zero]

/-- **At most four places on a fibre `t₀` of the second locus** (Lemma 16.1 and the isolated
points), or the parameters lie on the locus (`a = 0`, `b = 1`) and `XY = 1` at some place. The
residues are `(0, 1, t₀, 2, C₀, r₀)` with `2 C₀ - 2 t₀ + 1 ≡ 0` and
`24 t₀ r₀ - t₀ - 3 (2 t₀ - 1)² ≡ 0`. -/
theorem card_L2 {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r : C7} (qa : Lemma223.IsRat a) (qb : Lemma223.IsRat b) (qd : Lemma223.IsRat d)
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ) {t0 C0 r0 k n : ℕ}
    (hfib : fibChkX false ([3, 4, 5, 6] ++ ex5.map Prod.snd) (famGX ex5 famL2) (famDc famL2) t0
      0 k = true) (hkn : k + n ≤ 4)
    (hiso : isoChk 0 1 t0 2 C0 r0 gX1 g01 n = true)
    (hC0 : 2 * (C0 : ZMod 7) - 2 * (t0 : ZMod 7) + 1 = 0)
    (hr0 : 24 * (t0 : ZMod 7) * (r0 : ZMod 7) - (t0 : ZMod 7) -
      3 * (2 * (t0 : ZMod 7) - 1) ^ 2 = 0)
    (ca : ‖a‖ < 1) (cb : ‖b - 1‖ < 1) (cd : ‖d - t0‖ < 1) (cB : ‖B - 2‖ < 1)
    (cC : ‖C - C0‖ < 1) (cr : ‖r - r0‖ < 1) (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) :
    Fintype.card ι ≤ 4 ∨ (a = 0 ∧ b = 1 ∧ ∃ i, X i * Y i = 1) := by
  classical
  have hchk : famChkX ex5 famL2 = true := famChkX_of_all famAllX_L2
  -- the residues of the parameters
  have cb' : ‖b - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_one]
    exact cb
  have cB' : ‖B - ((2 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_ofNat]
    exact cB
  have ca' : ‖a - ((0 : ℕ) : C7)‖ < 1 := sub0_lt ca
  have rD : Kap14.RK (Kap14.φκ (t0 : ZMod 7)) d := Kap14.RK.digit cd
  have rC : Kap14.RK (Kap14.φκ (C0 : ZMod 7)) C := Kap14.RK.digit cC
  have rR : Kap14.RK (Kap14.φκ (r0 : ZMod 7)) r := Kap14.RK.digit cr
  have r2 : Kap14.RK (2 : Kap14.κ7) (2 : C7) := by
    have h := Kap14.RK.nat 2
    simpa using h
  have r3 : Kap14.RK (3 : Kap14.κ7) (3 : C7) := by
    have h := Kap14.RK.nat 3
    simpa using h
  have r24 : Kap14.RK (24 : Kap14.κ7) (24 : C7) := by
    have h := Kap14.RK.nat 24
    simpa using h
  -- the normal coordinates are small
  have s4 : ‖24 * d * r - d - 3 * (2 * d - 1) ^ 2‖ < 1 := by
    refine ((((r24.mul rD).mul rR).sub rD).sub
      (r3.mul (((r2.mul rD).sub Kap14.RK.one).pow 2))).eq_zero_iff.mp ?_
    have h := congrArg Kap14.φκ hr0
    simp only [map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat] at h
    linear_combination h
  have s5 : ‖C - (d - 1 / 2)‖ < 1 := by
    have e : C - (d - 1 / 2) = (2 : C7)⁻¹ * (2 * C - 2 * d + 1) := by ring
    have h2 : ‖(2 : C7)⁻¹‖ = 1 := by
      rw [norm_inv, C7.norm_two, inv_one]
    rw [e, norm_mul, h2, one_mul]
    refine (((r2.mul rC).sub (r2.mul rD)).add Kap14.RK.one).eq_zero_iff.mp ?_
    have h := congrArg Kap14.φκ hC0
    simp only [map_sub, map_add, map_mul, map_one, map_zero, map_ofNat] at h
    linear_combination h
  -- the residue points of the places
  have hres : ∀ i, BPoly.ev2 Kap14.φκ (Kap14.res (X i)) (Kap14.res (Y i))
      (duF1 0 1 t0 2 C0 r0) = 0 ∧
      BPoly.ev2 Kap14.φκ (Kap14.res (X i)) (Kap14.res (Y i)) (duF2 0 1 t0 2 C0 r0) = 0 ∧
      BPoly.ev2 Kap14.φκ (Kap14.res (X i)) (Kap14.res (Y i)) (duF3 0 1 t0 2 C0 r0) = 0 ∧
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
  by_cases hne : a ≠ 0 ∨ b - 1 ≠ 0 ∨ B - 2 ≠ 0 ∨ 24 * d * r - d - 3 * (2 * d - 1) ^ 2 ≠ 0 ∨
      C - (d - 1 / 2) ≠ 0
  · left
    have q3 : Lemma223.IsRat (3 : C7) := ⟨3, by norm_num⟩
    have q24 : Lemma223.IsRat (24 : C7) := ⟨24, by norm_num⟩
    have qh : Lemma223.IsRat (1 / 2 : C7) := ⟨1 / 2, by norm_num⟩
    have hq : ∀ n ∈ [a, b - 1, B - 2, 24 * d * r - d - 3 * (2 * d - 1) ^ 2, C - (d - 1 / 2)],
        Lemma223.IsRat n := by
      intro n hn
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · exact qa
      · exact qb.sub Lemma223.isRat_one
      · exact qB.sub Lemma223.isRat_two
      · exact (((q24.mul qd).mul qr).sub qd).sub
          (q3.mul (((Lemma223.isRat_two.mul qd).sub Lemma223.isRat_one).pow 2))
      · exact qC.sub (qd.sub qh)
    have hsm : ∀ n ∈ [a, b - 1, B - 2, 24 * d * r - d - 3 * (2 * d - 1) ^ 2, C - (d - 1 / 2)],
        ‖n‖ < 1 := by
      intro n hn
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · exact ca
      · exact cb
      · exact cB
      · exact s4
      · exact s5
    have hne' : ∃ n ∈ [a, b - 1, B - 2, 24 * d * r - d - 3 * (2 * d - 1) ^ 2, C - (d - 1 / 2)],
        n ≠ 0 := by
      rcases hne with h | h | h | h | h
      · exact ⟨a, by simp, h⟩
      · exact ⟨b - 1, by simp, h⟩
      · exact ⟨B - 2, by simp, h⟩
      · exact ⟨24 * d * r - d - 3 * (2 * d - 1) ^ 2, by simp, h⟩
      · exact ⟨C - (d - 1 / 2), by simp, h⟩
    obtain ⟨s, cs, -, hs0, hs, hle, hdir, hf2⟩ := select_dirL _ hq hne' hsm
    obtain ⟨c1, c2, c3, c4, c5, rfl, k1, k2, k3, k4, k5⟩ := forall₂_five hf2
    have hpl : ∀ i ∈ S1, ∃ rad : FPoly.FP, finX false ex5 famL2 t0 0 [c1, c2, c3, c4, c5] =
        some rad ∧ rad.length ≤ k + 1 ∧ fzero rad = false ∧ ‖hornerC (X i) rad‖ < 1 :=
      fun i hi =>
        L2_point hchk hfib cd (hpt i) (hDu i) (Finset.mem_filter.mp hi).2 hs0 hs
          (hle a (by simp)) (hle (b - 1) (by simp)) (hle (B - 2) (by simp))
          (hle (24 * d * r - d - 3 * (2 * d - 1) ^ 2) (by simp))
          (hle (C - (d - 1 / 2)) (by simp)) k1 k2 k3 k4 k5 hdir
    have hon : S1.card ≤ k := by
      by_cases h1 : S1.Nonempty
      · obtain ⟨i0, hi0⟩ := h1
        obtain ⟨rad, hrad, hlen, hz, -⟩ := hpl i0 hi0
        have hroot : ∀ i ∈ S1, BPoly.ev1 Kap14.φκ (Kap14.res (X i)) rad = 0 := by
          intro i hi
          obtain ⟨rad', hrad', -, -, hsm'⟩ := hpl i hi
          have e : rad' = rad := Option.some.inj (hrad'.symm.trans hrad)
          rw [e] at hsm'
          exact root_of_small (hpt i).uX.le hsm'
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
    obtain ⟨h1, h2, h3, h4, h5⟩ := hne
    by_cases hS : S1.Nonempty
    · right
      obtain ⟨i, hi⟩ := hS
      exact ⟨h1, sub_eq_zero.mp h2, i, L2_exact hchk hfib cd (hpt i) (hDu i)
        (Finset.mem_filter.mp hi).2 h1 h2 h3 h4 h5⟩
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have : S1.card = 0 := by rw [hS, Finset.card_empty]
      omega

end NahmDR.Sec16
