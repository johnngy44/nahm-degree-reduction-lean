import NahmDR.Cyc23
import NahmDR.Asm22
import NahmDR.Con23
import NahmDR.FoldX23

/-!
# Section 23.9: the assembly of the count

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 23.9.

`assemble` reduces the place count to the configuration count `Cyc23.config_le_four`. The
places are the embeddings of the field (`ι`); a place with a small determinant is a fold place
(the class `F`, over one residue pair `PF`) or a critical place (the class `Cs`, over one residue
pair `PC`); at most one place has a unit determinant, and its residues are rational because the
norms of `X, 1 + X, Y, 1 + Y` are `±1` (`rat_unit_res`); it is not over a cyclotomic pair
(`Cyc23.unit_not_cyc`) and it is not over a critical pair (its determinant is a unit).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Res22 NahmDR.R2

namespace NahmDR.Asm23

/-! ## Residues -/

theorem res_nat_iff {XO : O7} {n : ℕ} :
    res XO = φ7 (n : ZMod 7) ↔ ‖(XO : C7) - (n : C7)‖ < 1 := by
  rw [φ7_natCast, res_eq, coe_natCast]

theorem near_of_res {XO : O7} {z : ZMod 7} (h : res XO = φ7 z) :
    ‖(XO : C7) - ((z.val : ℕ) : C7)‖ < 1 := by
  apply res_nat_iff.mp
  rw [ZMod.natCast_zmod_val]
  exact h

theorem cyc_nat {z : ZMod 7} (h : z = 2 ∨ z = 4) :
    ∃ c : ℕ, (c = 2 ∨ c = 4) ∧ z = (c : ZMod 7) := by
  rcases h with rfl | rfl
  · exact ⟨2, Or.inl rfl, by norm_num⟩
  · exact ⟨4, Or.inr rfl, by norm_num⟩

theorem res_one_add (XO : O7) : res (1 + XO) = 1 + res XO := by
  rw [RingHom.map_add res, RingHom.map_one res]

/-- A residue whose product with rational residues is `±1` is rational. -/
theorem rat_unit_res {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → k7) (u : ι)
    (hr : ∀ i, i ≠ u → ∃ z : ZMod 7, r i = φ7 z) (hne : ∀ i, r i ≠ 0)
    (hN : ∏ i, r i = 1 ∨ ∏ i, r i = -1) : ∃ z : ZMod 7, r u = φ7 z := by
  classical
  have hr' : ∀ i, ∃ z : ZMod 7, i ≠ u → r i = φ7 z := by
    intro i
    by_cases h : i = u
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨z, hz⟩ := hr i h
      exact ⟨z, fun _ => hz⟩
  choose z hz using hr'
  obtain ⟨w, hwd⟩ : ∃ w : ZMod 7, w = ∏ i ∈ Finset.univ.erase u, z i := ⟨_, rfl⟩
  have hprod : ∏ i ∈ Finset.univ.erase u, r i = φ7 w := by
    rw [hwd, map_prod φ7]
    exact Finset.prod_congr rfl fun i hi => hz i (Finset.ne_of_mem_erase hi)
  have hsplit : r u * φ7 w = ∏ i, r i := by
    rw [← hprod]
    exact Finset.mul_prod_erase Finset.univ r (Finset.mem_univ u)
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, RingHom.map_zero φ7, mul_zero] at hsplit
    rcases hN with h | h
    · rw [← hsplit] at h
      exact zero_ne_one h
    · rw [← hsplit] at h
      exact one_ne_zero (neg_eq_zero.mp h.symm)
  have hw5 : φ7 w * φ7 (w ^ 5) = 1 := by
    rw [← RingHom.map_mul φ7, mul_comm, Asm22.fermat7 w hw0, RingHom.map_one φ7]
  rcases hN with h | h
  · refine ⟨w ^ 5, ?_⟩
    linear_combination (-r u) * hw5 + φ7 (w ^ 5) * (hsplit.trans h)
  · refine ⟨-(w ^ 5), ?_⟩
    rw [RingHom.map_neg φ7]
    linear_combination (-r u) * hw5 + φ7 (w ^ 5) * (hsplit.trans h)

/-- The norm of rational residues. -/
theorem norm_zmod {ι : Type*} [Fintype ι] (g : ι → ZMod 7) (f : ι → O7)
    (hfg : ∀ i, res (f i) = φ7 (g i)) (h : ∏ i, res (f i) = 1 ∨ ∏ i, res (f i) = -1) :
    ∏ i, g i = 1 ∨ ∏ i, g i = -1 := by
  have e : ∏ i, res (f i) = φ7 (∏ i, g i) := by
    rw [map_prod φ7]
    exact Finset.prod_congr rfl fun i _ => hfg i
  rw [e] at h
  rcases h with h | h
  · left
    exact φ7_injective (h.trans (RingHom.map_one φ7).symm)
  · right
    apply φ7_injective
    rw [h, RingHom.map_neg φ7, RingHom.map_one φ7]


/-! ## Shared helpers -/

theorem sol_of_pt {a b d B C r : C7} {m : ℕ} {α β δ : ℤ} {x y X Y : C7}
    (h : Asm22.PtFacts a b d B C r m α β δ x y X Y) : Ndc23.Sol m α β δ x y X Y :=
  ⟨h.hXx, h.hYy, h.ux, h.u1x, h.uy, h.u1y, h.uX, h.uX1, h.uY, h.uY1, h.E1, h.E2⟩

/-- **The points of a residue class** lie in one residue disc. -/
theorem disc_points {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {α β δ : ℤ}
    {a b d B C r : C7} (xc yc Xc Yc : ι → C7) (XO YO : ι → O7)
    (eXO : ∀ i, (XO i : C7) = Xc i) (eYO : ∀ i, (YO i : C7) = Yc i)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (xc i) (yc i) (Xc i) (Yc i))
    (hinj : ∀ i j, xc i = xc j → yc i = yc j → i = j)
    (S : Finset ι) (j : ι) (hjS : j ∈ S)
    (hres : ∀ i ∈ S, res (XO i) = res (XO j) ∧ res (YO i) = res (YO j)) :
    ∃ P : Finset (C7 × C7), P.card = S.card ∧ (xc j, yc j) ∈ P ∧
      ∀ p ∈ P, ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
        (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
        ‖p.1 - xc j‖ < 1 ∧ ‖p.2 - yc j‖ < 1 := by
  classical
  refine ⟨S.image fun i => (xc i, yc i), ?_, ?_, ?_⟩
  · exact Finset.card_image_of_injOn fun i _ i' _ e =>
      hinj i i' (congrArg Prod.fst e) (congrArg Prod.snd e)
  · exact Finset.mem_image.mpr ⟨j, hjS, rfl⟩
  · intro p hp
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ex, ey⟩ := hres i hiS
    have cX : ‖Xc i - Xc j‖ < 1 := by
      have h := res_eq.mp ex
      rwa [eXO, eXO] at h
    have cY : ‖Yc i - Yc j‖ < 1 := by
      have h := res_eq.mp ey
      rwa [eYO, eYO] at h
    exact ⟨(hpt i).ux, (hpt i).u1x, (hpt i).uy, (hpt i).u1y, (hpt i).E1, (hpt i).E2,
      Asm22.x_cong (hpt i).hXx (hpt j).hXx (hpt i).uX1 (hpt j).uX1 cX,
      Asm22.x_cong (hpt i).hYy (hpt j).hYy (hpt i).uY1 (hpt j).uY1 cY⟩

/-- **A coordinate determines the other in a residue disc** when its exponent is a unit. -/
theorem root_det {m : ℕ} {κ γ : ℤ} (hγ : ‖(γ : C7)‖ = 1) {z w u u' : C7} (hw : w ≠ 0)
    (uu : ‖u‖ = 1) (uu' : ‖u'‖ = 1) (huu : ‖u - u'‖ < 1)
    (E : (1 - z) ^ m = w ^ κ * u ^ γ) (E' : (1 - z) ^ m = w ^ κ * u' ^ γ) : u = u' := by
  have hu0' : u' ≠ 0 := Ndc23.ne_zero_of_norm_one uu'
  have e1 : u ^ γ = u' ^ γ := mul_left_cancel₀ (zpow_ne_zero κ hw) (E.symm.trans E')
  have hq1 : ‖u / u' - 1‖ < 1 := by
    rw [show u / u' - 1 = (u - u') / u' by rw [sub_div, div_self hu0'], norm_div, uu', div_one]
    exact huu
  have h1 : ‖(1 : C7) - 1‖ < 1 := by
    rw [sub_self, norm_zero]
    exact zero_lt_one
  have hq : (u / u') ^ γ = 1 := by rw [div_zpow, e1, div_self (zpow_ne_zero γ hu0')]
  have key : u / u' = 1 := by
    rcases Int.eq_nat_or_neg γ with ⟨n, hn | hn⟩
    · rw [hn, zpow_natCast] at hq
      rw [hn, Int.cast_natCast] at hγ
      exact Branch7.eq_of_pow_eq_pow hγ hq1 h1 (by rw [hq, one_pow])
    · rw [hn, zpow_neg, zpow_natCast, inv_eq_one] at hq
      rw [hn, Int.cast_neg, norm_neg, Int.cast_natCast] at hγ
      exact Branch7.eq_of_pow_eq_pow hγ hq1 h1 (by rw [hq, one_pow])
  exact (div_eq_one_iff_eq hu0').mp key

/-- **The fold excludes a determinant-unit place** (Lemma 23.9; `FoldX23.fold_excl23` after
normalizing the shift by `θ = 1/B`). -/
theorem excl_UF {a b d B C r θ : C7} {βr : ℝ} (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C)
    (qr : Lemma223.IsRat r)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (hM : Cen23.inM a0 b0 d0 = true) (ca : ‖a - (a0 : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1)
    (cd : ‖d - (d0 : C7)‖ < 1) (hβ : 7 ≤ βr) (hθ : ‖θ‖ * βr = 1) (hB : ‖B‖ ≤ βr)
    (hC : ‖C‖ ≤ βr) (hprim : ‖θ * B‖ = 1 ∨ ‖θ * C‖ = 1)
    {Xf Yf : C7} (iXf : ‖Xf‖ ≤ 1) (iYf : ‖Yf‖ ≤ 1) (uhf : ‖a + Xf‖ = 1)
    (uqf : ‖Cubic22.qcub a b d (a + Xf)‖ = 1) (hD0f : hessDet a b d Xf Yf ≠ 0)
    (sDf : ‖hessDet a b d Xf Yf‖ < 1) (h1f : lam a b d B C Xf Yf 1 = r)
    (h2f : lam a b d B C Xf Yf 2 = 0) (h3f : lam a b d B C Xf Yf 3 = 0)
    {Xu Yu : C7} (uXu : ‖Xu‖ = 1) (uXu1 : ‖1 + Xu‖ = 1) (uYu : ‖Yu‖ = 1) (uYu1 : ‖1 + Yu‖ = 1)
    (hDu : ‖hessDet a b d Xu Yu‖ = 1) (h1u : lam a b d B C Xu Yu 1 = r)
    (h2u : lam a b d B C Xu Yu 2 = 0) (h3u : lam a b d B C Xu Yu 3 = 0) : False := by
  have ib : ‖b‖ ≤ 1 := Cen22.int_of_cong cb
  have hβ1 : (1 : ℝ) < βr := by linarith
  have hβ0 : (0 : ℝ) < βr := by linarith
  have hθ0 : 0 < ‖θ‖ := by
    rcases (norm_nonneg θ).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hθ
      exact absurd hθ zero_ne_one
  have iu : ‖θ * B‖ ≤ 1 := by
    rw [norm_mul, ← hθ]
    exact mul_le_mul_of_nonneg_left hB (norm_nonneg θ)
  have fp := Con23.fold_point ib uhf iXf iYf uqf hD0f sDf hβ1 hθ iu hprim h1f h2f h3f
  have nB : ‖B‖ = βr := by
    have h := fp.2.2.1
    rw [norm_mul] at h
    exact mul_left_cancel₀ hθ0.ne' (h.trans hθ.symm)
  have hB0 : B ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at nB
    linarith
  have hBB : B⁻¹ * B = 1 := inv_mul_cancel₀ hB0
  have nBi : ‖B⁻¹‖ * βr = 1 := by rw [norm_inv, nB, inv_mul_cancel₀ hβ0.ne']
  have iu' : ‖B⁻¹ * B‖ ≤ 1 := by rw [hBB, norm_one]
  have hp' : ‖B⁻¹ * B‖ = 1 ∨ ‖B⁻¹ * C‖ = 1 := Or.inl (by rw [hBB, norm_one])
  have fp' := Con23.fold_point ib uhf iXf iYf uqf hD0f sDf hβ1 nBi iu' hp' h1f h2f h3f
  rw [hBB] at fp'
  obtain ⟨f1, -, -, f4, f5⟩ := fp'
  -- the residue `ρ` of `r/B²`
  have qR : Lemma223.IsRat (B⁻¹ ^ 2 * r) := (qB.inv.pow 2).mul qr
  obtain ⟨rho, hr7, hρ⟩ := Lemma223.res_rat qR (le_of_eq f5)
  have hr1 : 1 ≤ rho := by
    rcases Nat.eq_zero_or_pos rho with h | h
    · exfalso
      rw [h, Nat.cast_zero, sub_zero, f5] at hρ
      exact lt_irrefl _ hρ
    · exact h
  -- the residue of `C/B`
  have iV : ‖B⁻¹ * C‖ ≤ 1 := by
    rw [norm_mul, norm_inv, nB]
    calc βr⁻¹ * ‖C‖ ≤ βr⁻¹ * βr := mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hβ0.le)
      _ = 1 := inv_mul_cancel₀ hβ0.ne'
  have iR : ‖B⁻¹ ^ 2 * r‖ ≤ 1 := le_of_eq f5
  have i2 : ‖(2 : C7)‖ ≤ 1 := le_of_eq norm_two_C7
  have sV : ‖b - (a + Xf) * (B⁻¹ * C)‖ < 1 := by
    have h := lt_of_le_of_lt f1 sDf
    rwa [mul_one] at h
  have sR : ‖(a + Xf) * (B⁻¹ ^ 2 * r) - 1 / 2‖ < 1 := by
    have e : (1 : C7) ^ 2 / 2 = 1 / 2 := by norm_num
    rwa [e] at f4
  have hv0 : ‖B⁻¹ * C - ((2 * b0 * rho : ℕ) : C7)‖ < 1 := by
    have e : B⁻¹ * C - ((2 * b0 * rho : ℕ) : C7) =
        -(2 * (B⁻¹ * C) * ((a + Xf) * (B⁻¹ ^ 2 * r) - 1 / 2)) -
          2 * (b - (a + Xf) * (B⁻¹ * C)) * (B⁻¹ ^ 2 * r) + 2 * (b - b0) * (B⁻¹ ^ 2 * r) +
            2 * (b0 : C7) * (B⁻¹ ^ 2 * r - rho) := by
      first
        | (push_cast; ring)
        | push_cast
    rw [e]
    have t1 : ‖-(2 * (B⁻¹ * C) * ((a + Xf) * (B⁻¹ ^ 2 * r) - 1 / 2))‖ < 1 := by
      rw [norm_neg]
      exact Ndc23.nle_mul_lt (Cubic22.i_mul i2 iV) sR
    have t2 : ‖2 * (b - (a + Xf) * (B⁻¹ * C)) * (B⁻¹ ^ 2 * r)‖ < 1 :=
      Ndc23.nlt_mul_le (Ndc23.nle_mul_lt i2 sV) iR
    have t3 : ‖2 * (b - b0) * (B⁻¹ ^ 2 * r)‖ < 1 :=
      Ndc23.nlt_mul_le (Ndc23.nle_mul_lt i2 cb) iR
    have t4 : ‖2 * (b0 : C7) * (B⁻¹ ^ 2 * r - rho)‖ < 1 :=
      Ndc23.nle_mul_lt (Cubic22.i_mul i2 (norm_num_le b0)) hρ
    exact nlt_add2 (nlt_add2 (Ndc23.nlt_sub t1 t2) t3) t4
  have hmod : ‖((2 * b0 * rho : ℕ) : C7) - (((2 * b0 * rho) % 7 : ℕ) : C7)‖ < 1 := by
    have e : ((2 * b0 * rho : ℕ) : C7) - (((2 * b0 * rho) % 7 : ℕ) : C7) =
        7 * (((2 * b0 * rho) / 7 : ℕ) : C7) := by
      have h := Nat.div_add_mod (2 * b0 * rho) 7
      have h' : ((7 * ((2 * b0 * rho) / 7) + (2 * b0 * rho) % 7 : ℕ) : C7) =
          ((2 * b0 * rho : ℕ) : C7) := by rw [h]
      rw [← h']
      first
        | (push_cast; ring)
        | push_cast
    rw [e]
    exact Ndc23.seven_mul_lt _ (norm_num_le _)
  have hv : ‖B⁻¹ * C - (((2 * b0 * rho) % 7 : ℕ) : C7)‖ < 1 := by
    have e : B⁻¹ * C - (((2 * b0 * rho) % 7 : ℕ) : C7) =
        (B⁻¹ * C - ((2 * b0 * rho : ℕ) : C7)) +
          (((2 * b0 * rho : ℕ) : C7) - (((2 * b0 * rho) % 7 : ℕ) : C7)) := by ring
    rw [e]
    exact nlt_add2 hv0 hmod
  have hu : ‖B⁻¹ * B - 1‖ < 1 := by
    rw [hBB, sub_self, norm_zero]
    exact zero_lt_one
  exact FoldX23.fold_excl23 ha0 hb0 hd0 hM hr1 hr7 ca cb cd hu hv hρ uXu uXu1 uYu uYu1 hDu hβ nBi
    hB hC h1u h2u h3u

/-- Every residue row with `b ≡ 0` is in `M23`. -/
theorem inM_b0 : ∀ a d : Fin 7, Cen23.inM a.val 0 d.val = true := by
  native_decide

/-! ## The assembly -/

set_option maxHeartbeats 4000000 in
/-- **Lemma 23.9, assembly.** -/
theorem assemble {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {α β δ : ℤ}
    (hm : Nat.Coprime 7 m) {a b d B C r : C7} (ha : a * m = α) (hb : b * m = β)
    (hd : d * m = δ) (ia : ‖a‖ ≤ 1) (ib : ‖b‖ ≤ 1) (id : ‖d‖ ≤ 1)
    (xc yc Xc Yc : ι → C7) (XO YO : ι → O7) (eXO : ∀ i, (XO i : C7) = Xc i)
    (eYO : ∀ i, (YO i : C7) = Yc i)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (xc i) (yc i) (Xc i) (Yc i))
    (hunit : ∀ i j, ‖hessDet a b d (Xc i) (Yc i)‖ = 1 → ‖hessDet a b d (Xc j) (Yc j)‖ = 1 →
      i = j)
    (nX : ∏ i, Xc i = 1 ∨ ∏ i, Xc i = -1)
    (nX1 : ∏ i, (1 + Xc i) = 1 ∨ ∏ i, (1 + Xc i) = -1)
    (nY : ∏ i, Yc i = 1 ∨ ∏ i, Yc i = -1)
    (nY1 : ∏ i, (1 + Yc i) = 1 ∨ ∏ i, (1 + Yc i) = -1)
    (hcx : ∀ i, xc i ^ 2 - xc i + 1 ≠ 0)
    (F Cs : Finset ι) (PF PC : ZMod 7 × ZMod 7) {capc : ℕ}
    (hsmall : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 → i ∈ F ∨ i ∈ Cs)
    (hCD : ∀ i ∈ Cs, ‖hessDet a b d (Xc i) (Yc i)‖ < 1)
    (hFr : ∀ i ∈ F, res (XO i) = φ7 PF.1 ∧ res (YO i) = φ7 PF.2)
    (hCr : ∀ i ∈ Cs, res (XO i) = φ7 PC.1 ∧ res (YO i) = φ7 PC.2)
    (hF2 : F.card ≤ 2) (hCcap : Cs.card ≤ capc) (hcap5 : capc ≤ 5)
    (hPFC : F.Nonempty → Cs.Nonempty → PF ≠ PC)
    (hUF : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ = 1 → F = ∅)
    (hrem : F.Nonempty → Cs.Nonempty → Cyc23.Opp PF PC → Cs.card + 1 ≤ capc)
    (hT : F.card = 1 → Cs.card = 4 → (∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ < 1) →
      Cyc23.Opp PF PC → False) :
    Fintype.card ι ≤ 4 := by
  classical
  have iD : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≤ 1 := by
    intro i
    unfold hessDet
    exact Cubic22.i_sub (Cubic22.i_mul (Cubic22.i_add ia (le_of_eq (hpt i).uX))
      (Cubic22.i_add id (le_of_eq (hpt i).uY))) (Cubic22.i_pow ib 2)
  -- nonzero residue letters
  have hX0 : ∀ i, res (XO i) ≠ 0 := fun i =>
    res_ne_zero.mpr (by rw [eXO]; exact (hpt i).uX)
  have hY0 : ∀ i, res (YO i) ≠ 0 := fun i =>
    res_ne_zero.mpr (by rw [eYO]; exact (hpt i).uY)
  have eX1 : ∀ i, ((1 + XO i : O7) : C7) = 1 + Xc i := fun i => by
    show (1 : C7) + (XO i : C7) = 1 + Xc i
    rw [eXO]
  have eY1 : ∀ i, ((1 + YO i : O7) : C7) = 1 + Yc i := fun i => by
    show (1 : C7) + (YO i : C7) = 1 + Yc i
    rw [eYO]
  have hX10 : ∀ i, 1 + res (XO i) ≠ 0 := fun i => by
    rw [← res_one_add]
    exact res_ne_zero.mpr (by rw [eX1]; exact (hpt i).uX1)
  have hY10 : ∀ i, 1 + res (YO i) ≠ 0 := fun i => by
    rw [← res_one_add]
    exact res_ne_zero.mpr (by rw [eY1]; exact (hpt i).uY1)
  -- the residue norms
  have pX := Asm22.t_prod XO Xc eXO nX
  have pY := Asm22.t_prod YO Yc eYO nY
  have pX1 := Asm22.t_prod (fun i => 1 + XO i) (fun i => 1 + Xc i) eX1 nX1
  have pY1 := Asm22.t_prod (fun i => 1 + YO i) (fun i => 1 + Yc i) eY1 nY1
  -- rational residues
  have hrat_small : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 →
      ∃ P : ZMod 7 × ZMod 7, res (XO i) = φ7 P.1 ∧ res (YO i) = φ7 P.2 := by
    intro i hi
    rcases hsmall i hi with h | h
    · exact ⟨PF, hFr i h⟩
    · exact ⟨PC, hCr i h⟩
  have hrat : ∀ i, ∃ P : ZMod 7 × ZMod 7, res (XO i) = φ7 P.1 ∧ res (YO i) = φ7 P.2 := by
    intro i
    by_cases hi : ‖hessDet a b d (Xc i) (Yc i)‖ = 1
    · have hoth : ∀ j, j ≠ i → ‖hessDet a b d (Xc j) (Yc j)‖ ≠ 1 := fun j hj hj1 =>
        hj (hunit j i hj1 hi)
      obtain ⟨zX, hzX⟩ := rat_unit_res (fun j => res (XO j)) i
        (fun j hj => by obtain ⟨P, hP, -⟩ := hrat_small j (hoth j hj); exact ⟨P.1, hP⟩) hX0 pX
      obtain ⟨zY, hzY⟩ := rat_unit_res (fun j => res (YO j)) i
        (fun j hj => by obtain ⟨P, -, hP⟩ := hrat_small j (hoth j hj); exact ⟨P.2, hP⟩) hY0 pY
      exact ⟨(zX, zY), hzX, hzY⟩
    · exact hrat_small i hi
  choose pt hptX hptY using hrat
  -- the residue pairs of the classes
  have ptF : ∀ i ∈ F, pt i = PF := fun i hi =>
    Prod.ext (φ7_injective ((hptX i).symm.trans (hFr i hi).1))
      (φ7_injective ((hptY i).symm.trans (hFr i hi).2))
  have ptC : ∀ i ∈ Cs, pt i = PC := fun i hi =>
    Prod.ext (φ7_injective ((hptX i).symm.trans (hCr i hi).1))
      (φ7_injective ((hptY i).symm.trans (hCr i hi).2))
  -- the letters
  have hlet : ∀ i, Cyc23.LetOK (pt i) := by
    intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      apply hX0 i
      rw [hptX i, h0, RingHom.map_zero φ7]
    · intro h0
      apply hX10 i
      rw [hptX i, ← RingHom.map_one φ7, ← RingHom.map_add φ7, h0, RingHom.map_zero φ7]
    · intro h0
      apply hY0 i
      rw [hptY i, h0, RingHom.map_zero φ7]
    · intro h0
      apply hY10 i
      rw [hptY i, ← RingHom.map_one φ7, ← RingHom.map_add φ7, h0, RingHom.map_zero φ7]
  -- the norms in `𝔽₇`
  have n1 := norm_zmod (fun i => (pt i).1) XO hptX pX
  have n3 := norm_zmod (fun i => (pt i).2) YO hptY pY
  have hfg2 : ∀ i, res (1 + XO i) = φ7 (1 + (pt i).1) := fun i => by
    rw [res_one_add, hptX i, RingHom.map_add φ7, RingHom.map_one φ7]
  have hfg4 : ∀ i, res (1 + YO i) = φ7 (1 + (pt i).2) := fun i => by
    rw [res_one_add, hptY i, RingHom.map_add φ7, RingHom.map_one φ7]
  have n2 := norm_zmod (fun i => 1 + (pt i).1) (fun i => 1 + XO i) hfg2 pX1
  have n4 := norm_zmod (fun i => 1 + (pt i).2) (fun i => 1 + YO i) hfg4 pY1
  -- the determinant-unit class
  let U : Finset ι := Finset.univ.filter (fun i => ‖hessDet a b d (Xc i) (Yc i)‖ = 1)
  have hU : ∀ i, i ∈ U ↔ ‖hessDet a b d (Xc i) (Yc i)‖ = 1 := fun i => by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcov : ∀ i, i ∈ U ∨ i ∈ F ∨ i ∈ Cs := by
    intro i
    by_cases hi : ‖hessDet a b d (Xc i) (Yc i)‖ = 1
    · exact Or.inl ((hU i).mpr hi)
    · exact Or.inr (hsmall i hi)
  have hU1 : U.card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj => hunit i j ((hU i).mp hi) ((hU j).mp hj)
  have hUF' : U.Nonempty → F = ∅ := fun ⟨u, hu⟩ => hUF u ((hU u).mp hu)
  have hFpt : ∀ i ∈ F, ∀ j ∈ F, pt i = pt j := fun i hi j hj => by
    rw [ptF i hi, ptF j hj]
  have hCpt : ∀ i ∈ Cs, ∀ j ∈ Cs, pt i = pt j := fun i hi j hj => by
    rw [ptC i hi, ptC j hj]
  -- a determinant-unit place is not over the critical pair
  have hUC : ∀ i ∈ U, ∀ j ∈ Cs, pt i ≠ pt j := by
    intro i hi j hj hij
    have ex : res (XO i) = res (XO j) := by rw [hptX i, hptX j, hij]
    have ey : res (YO i) = res (YO j) := by rw [hptY i, hptY j, hij]
    have nx : ‖Xc i - Xc j‖ < 1 := by
      have h := res_eq.mp ex
      rwa [eXO, eXO] at h
    have ny : ‖Yc i - Yc j‖ < 1 := by
      have h := res_eq.mp ey
      rwa [eYO, eYO] at h
    have hnear := Cyc23.norm_hess_near ia ib id (le_of_eq (hpt j).uX) (le_of_eq (hpt j).uY)
      nx ny
    have e : hessDet a b d (Xc i) (Yc i) =
        hessDet a b d (Xc j) (Yc j) + (hessDet a b d (Xc i) (Yc i) - hessDet a b d (Xc j) (Yc j)) := by
      ring
    have hlt : ‖hessDet a b d (Xc i) (Yc i)‖ < 1 := by
      rw [e]
      exact nlt_add2 (hCD j hj) hnear
    rw [(hU i).mp hi] at hlt
    exact lt_irrefl _ hlt
  have hFC : ∀ i ∈ F, ∀ j ∈ Cs, pt i ≠ pt j := by
    intro i hi j hj
    rw [ptF i hi, ptC j hj]
    exact hPFC ⟨i, hi⟩ ⟨j, hj⟩
  -- a determinant-unit place is not over a cyclotomic pair
  have hUcyc : ∀ i ∈ U, ¬Cyc23.Cyc (pt i) := by
    rintro i hi ⟨h1, h2⟩
    obtain ⟨c1, hc1, e1⟩ := cyc_nat h1
    obtain ⟨c2, hc2, e2⟩ := cyc_nat h2
    have rX : ‖Xc i - (c1 : C7)‖ < 1 := by
      have h := res_nat_iff.mp ((hptX i).trans (congrArg φ7 e1))
      rwa [eXO] at h
    have rY : ‖Yc i - (c2 : C7)‖ < 1 := by
      have h := res_nat_iff.mp ((hptY i).trans (congrArg φ7 e2))
      rwa [eYO] at h
    exact Cyc23.unit_not_cyc hm ha hb hd (hpt i).ux (hpt i).u1x (hpt i).uy (hpt i).u1y
      (hpt i).hXx (hpt i).hYy (hpt i).E1 (hpt i).E2 ((hU i).mp hi) hc1 hc2 rX rY (hcx i)
  have hrem' : ∀ i ∈ F, ∀ j ∈ Cs, Cyc23.Opp (pt i) (pt j) → Cs.card + 1 ≤ capc := by
    intro i hi j hj hopp
    rw [ptF i hi, ptC j hj] at hopp
    exact hrem ⟨i, hi⟩ ⟨j, hj⟩ hopp
  have hT' : ∀ i ∈ F, ∀ j ∈ Cs, U = ∅ → F.card = 1 → Cs.card = 4 →
      Cyc23.Opp (pt i) (pt j) → False := by
    intro i hi j hj hU0 hF1 hC4 hopp
    rw [ptF i hi, ptC j hj] at hopp
    refine hT hF1 hC4 (fun k => lt_of_le_of_ne (iD k) fun hk => ?_) hopp
    have hkU : k ∈ U := (hU k).mpr hk
    rw [hU0] at hkU
    simp at hkU
  exact Cyc23.config_le_four pt hlet n1 n2 n3 n4 U F Cs hcov hU1 hUF' hFpt hF2 hCpt hCcap
    hcap5 hUC hFC hUcyc hrem' hT'

end NahmDR.Asm23
