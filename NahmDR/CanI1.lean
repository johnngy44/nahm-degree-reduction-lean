import NahmDR.Int14
import NahmDR.Pole14
import NahmDR.U1SPole

/-!
# Local-unit versions of the regular and simple-residue rows (Sections 11, 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 11.3(i): in
the canonical setting only `X` and `y` are global units, but Proposition 11.1 makes the four
letters `x, 1 - x, y, 1 - y` local units at seven, and the bounds of Section 14 at regular
residues (Propositions 14.7, 14.8, 14.13) and at the uncovered simple residues for a scalar pole
are norm-free: their proofs use the global units only to make the letters local units. These are
copies of `Int14.finrank_le_four_int`, `Pole14.finrank_le_four_pole`,
`Pole14.finrank_le_four_reg` and `U1S.finrank_le_four_pole76` with the hypothesis `hU` (the
four letters local units at every embedding) in place of the four global units.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

open Polynomial NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Res14 NahmDR.Cen14J
  NahmDR.Cfg14 NahmDR.Ent14

namespace NahmDR.Int14

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 2000000 in
/-- **`Int14.finrank_le_four_int` with local units.** The same hypotheses, except that the
four letters `x, 1 - x, y, 1 - y` are only assumed to be local units at every embedding into
`ℚ̄₇` (`hU`); the proof uses the global units only for this. -/
theorem finrank_le_four_intL {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hreg : Cen22.regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) (hr : ‖(rq : C7)‖ ≤ 1) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖Ncap.emb σ x‖ = 1 ∧ ‖Ncap.emb σ (1 - x)‖ = 1 ∧
      ‖Ncap.emb σ y‖ = 1 ∧ ‖Ncap.emb σ (1 - y)‖ = 1) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have hpt : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ
        (Ncap.emb σ x) (Ncap.emb σ y) (Ncap.emb σ (x / (1 - x))) (Ncap.emb σ (y / (1 - y))) :=
    fun σ => Thm221.pt_of aq bq dq Bq Cq rq hx1 hy1 E1 E2 hDK hl1 hl σ (hU σ)
  -- the parameters in `ℂ₇`
  have haC : (aq : C7) * m = α := by
    have h := congrArg (fun q : ℚ => (q : C7)) haq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbC : (bq : C7) * m = β := by
    have h := congrArg (fun q : ℚ => (q : C7)) hbq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdC : (dq : C7) * m = δ := by
    have h := congrArg (fun q : ℚ => (q : C7)) hdq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  -- the residues of the shifts and of the scalar
  obtain ⟨B0, hB0, cB⟩ := UCap.exists_res hB
  obtain ⟨C0, hC0, cC⟩ := UCap.exists_res hC
  obtain ⟨r0, hr0, cr⟩ := UCap.exists_res hr
  -- every place has a unit determinant
  have hDu : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖hessDet (aq : C7) (bq : C7) (dq : C7) (Ncap.emb σ (x / (1 - x)))
        (Ncap.emb σ (y / (1 - y)))‖ = 1 :=
    fun σ => no_small_int hm haC hbC hdC ha0 hb0 hd0 ca cb cd hreg hB0 hC0 cB cC hr (hpt σ)
  have hc := Branch7.card_embeddings (K := K)
  rw [← hc]
  exact DU14.du_card hm haC hbC hdC hB0 hC0 hr0 ca cb cd cB cC cr
    (DU14.matOK_regular ha0 hb0 hd0 hreg)
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => Ncap.emb σ x) (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => Ncap.emb σ y)
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => Ncap.emb σ (x / (1 - x)))
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => Ncap.emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => Branch7.embedding_ext hgen hx hy) hDu

end NahmDR.Int14

namespace NahmDR.Pole14

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 4000000 in
/-- **`Pole14.finrank_le_four_pole` with local units** (`hU` in place of the four global
units, which the proof uses only for it). -/
theorem finrank_le_four_poleL {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hreg : Cen22.regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) (hr : 1 < ‖(rq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖Ncap.emb σ x‖ = 1 ∧ ‖Ncap.emb σ (1 - x)‖ = 1 ∧
      ‖Ncap.emb σ y‖ = 1 ∧ ‖Ncap.emb σ (1 - y)‖ = 1) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have hpt : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ
        (Ncap.emb σ x) (Ncap.emb σ y) (Ncap.emb σ (x / (1 - x))) (Ncap.emb σ (y / (1 - y))) :=
    fun σ => Thm221.pt_of aq bq dq Bq Cq rq hx1 hy1 E1 E2 hDK hl1 hl σ (hU σ)
  -- the parameters in `ℂ₇`
  have haC : (aq : C7) * m = α := by
    have h := congrArg (fun q : ℚ => (q : C7)) haq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbC : (bq : C7) * m = β := by
    have h := congrArg (fun q : ℚ => (q : C7)) hbq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdC : (dq : C7) * m = δ := by
    have h := congrArg (fun q : ℚ => (q : C7)) hdq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  -- the residues of the shifts, the order of the pole
  obtain ⟨B0, hB0, cB⟩ := UCap.exists_res hB
  obtain ⟨C0, hC0, cC⟩ := UCap.exists_res hC
  obtain ⟨mr, hmr, hrm⟩ := pole_exp hr
  obtain ⟨M, hM, hMa, hMb, hMd⟩ := Int14.mat_of_regular ha0 hb0 hd0 hreg
  subst hMa hMb hMd
  -- `b` and `β` are units
  have hb0z : (M.b : ZMod 7) ≠ 0 := Ctr14.regular_b hreg
  have hb0' : M.b ≠ 0 := fun h => hb0z (by rw [h, Nat.cast_zero])
  have nb0 : ‖(M.b : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one (coprime_seven hb0 hb0')
  have nb : ‖(bq : C7)‖ = 1 := by
    refine Ctr14.unit_of_close nb0 ?_
    rw [norm_sub_rev]
    exact cb
  have nm : ‖(m : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one hm
  have hβ : ‖(β : C7)‖ = 1 := by
    rw [← hbC, norm_mul, nb, nm, mul_one]
  -- every place
  have hP := fun σ : K →ₐ[ℚ] PadicAlgCl 7 =>
    pole_place hm haC hbC hdC hM ha0 hb0 hd0 ca cb cd hreg hB0 hC0 cB cC hmr hrm (hpt σ)
  -- one place
  have hcardK := Branch7.card_embeddings (K := K)
  have hpos : 0 < Fintype.card (K →ₐ[ℚ] PadicAlgCl 7) := by
    rw [hcardK]
    exact Module.finrank_pos
  obtain ⟨σ0⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨E0, hE0, θ0, hroot0, hc0, hh0, -, hdisc0, hq0, hdq0, hsq0, hm1, hop0⟩ := hP σ0
  subst hm1
  -- the residue of `r' = 7r`
  have n7r : ‖((7 * rq : ℚ) : C7)‖ = 1 := by
    rw [Rat.cast_mul, Rat.cast_ofNat, norm_mul, NahmDR.Gauss7.C7.norm_seven, hrm, pow_one]
    norm_num
  obtain ⟨r0, hr07, hres0, hr00⟩ := rat_res n7r.le
  have hr0z : r0 ≠ 0 := fun h0 => by
    have h := hr00.mp h0
    rw [n7r] at h
    exact lt_irrefl _ h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k + 1 = r0 := ⟨r0 - 1, by omega⟩
  have hk6 : k < 6 := by omega
  have hrk : Rg (ιk 1) ((k + 1 : ℕ) : F7) (7 * (rq : C7)) := by
    rw [hk]
    have h := hres0
    rwa [Rat.cast_mul, Rat.cast_ofNat] at h
  -- one open centre, and it is rational
  have hcov : covOK (matRes M) = true := by
    have h := Int14.mats_ok hM
    simp only [matOK, Bool.and_eq_true] at h
    exact h.2
  have hn49 : 7 * B0 + C0 < 49 := by omega
  have hlen : E0.m.length = 1 :=
    (cov_spec hcov hn49 hk6 (mem_matRes hE0) (mem_matRes hE0) (hop0 hk6 hrk) (hop0 hk6 hrk)).2
  obtain ⟨m0, hm0⟩ := List.length_eq_one_iff.mp hlen
  have hθ0 : θ0 = -(m0 : C7) := by
    rw [hm0] at hroot0
    exact mev1 hroot0
  have nθ0 : ‖θ0‖ = 1 := Ctr14.unit_of_close hh0 hc0
  have hall : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖(aq : C7) + Ncap.emb σ (x / (1 - x)) - θ0‖ < 1 ∧
        ‖hessDet (aq : C7) bq dq (Ncap.emb σ (x / (1 - x))) (Ncap.emb σ (y / (1 - y)))‖ < 1 := by
    intro σ
    obtain ⟨E, hE, θ, hroot, hc, -, hDσ, -, -, -, -, -, hop⟩ := hP σ
    have hEE : E = E0 :=
      (cov_spec hcov hn49 hk6 (mem_matRes hE) (mem_matRes hE0) (hop hk6 hrk) (hop0 hk6 hrk)).1
    rw [hEE, hm0] at hroot
    rw [hθ0, ← mev1 hroot]
    exact ⟨hc, hDσ⟩
  -- the points of all places, in the disc of the rational centre `θ₀`
  have hfr : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      Ncap.emb σ x / (1 - Ncap.emb σ x) = Ncap.emb σ (x / (1 - x)) ∧
        Ncap.emb σ y / (1 - Ncap.emb σ y) = Ncap.emb σ (y / (1 - y)) := by
    intro σ
    have P := hpt σ
    have h1x' : (1 : C7) - Ncap.emb σ x ≠ 0 := fun h => by
      have := P.u1x
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have h1y' : (1 : C7) - Ncap.emb σ y ≠ 0 := fun h => by
      have := P.u1y
      rw [h, norm_zero] at this
      exact zero_ne_one this
    exact ⟨(eq_div_of_mul_eq h1x' P.hXx).symm, (eq_div_of_mul_eq h1y' P.hYy).symm⟩
  have hS : ∀ p ∈ Finset.univ.image
      (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (Ncap.emb σ x, Ncap.emb σ y)),
      (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
      ‖hessDet (aq : C7) bq dq (p.1 / (1 - p.1)) (p.2 / (1 - p.2))‖ < 1 ∧
      ‖(aq : C7) + p.1 / (1 - p.1) - θ0‖ < 1 := by
    intro p hp
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hp
    have P := hpt σ
    obtain ⟨hcσ, hDσ⟩ := hall σ
    dsimp only
    rw [(hfr σ).1, (hfr σ).2]
    exact ⟨P.E1, P.E2, P.ux, P.u1x, P.uy, P.u1y, hDσ, hcσ⟩
  have hmem0 : (Ncap.emb σ0 x, Ncap.emb σ0 y) ∈ Finset.univ.image
      (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (Ncap.emb σ x, Ncap.emb σ y)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ σ0)
  obtain ⟨hdich, hE3, hN3⟩ :=
    Ctr14.tau_cases hm hβ haC hbC hdC hdisc0 nθ0 hq0 hdq0 _ hS ⟨_, hmem0⟩
  -- the centre is Eisenstein
  have h7 : ‖Ctr14.epsC m α β δ aq bq dq θ0‖ = 7⁻¹ := by
    rcases hdich with h | h
    · exact h
    · exfalso
      have h2 := hN3 h _ hmem0
      dsimp only at h2
      rw [(hfr σ0).1] at h2
      exact hsq0 h2
  have hcard3 := (hE3 h7).1
  -- at most three places
  have hinj : Function.Injective
      (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (Ncap.emb σ x, Ncap.emb σ y)) :=
    fun σ τ h => Branch7.embedding_ext hgen (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [← hcardK]
  exact le_trans (card_le_three _ hinj _ (fun σ => Finset.mem_image_of_mem _ (Finset.mem_univ σ))
    hcard3) (by norm_num)

/-- **`Pole14.finrank_le_four_reg` with local units**: a regular residue matrix, integral
shifts, any rational scalar, the four letters local units. -/
theorem finrank_le_four_regL {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hreg : Cen22.regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖Ncap.emb σ x‖ = 1 ∧ ‖Ncap.emb σ (1 - x)‖ = 1 ∧
      ‖Ncap.emb σ y‖ = 1 ∧ ‖Ncap.emb σ (1 - y)‖ = 1) :
    Module.finrank ℚ K ≤ 4 := by
  rcases le_or_gt ‖(rq : C7)‖ 1 with h | h
  · exact Int14.finrank_le_four_intL hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0 hd0 ca cb cd hreg
      hB hC h hgen hx1 hy1 E1 E2 hDK hl1 hl hU
  · exact finrank_le_four_poleL hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0 hd0 ca cb cd hreg
      hB hC h hgen hx1 hy1 E1 E2 hDK hl1 hl hU

end NahmDR.Pole14

namespace NahmDR.U1S

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 4000000 in
/-- **`U1S.finrank_le_four_pole76` with local units** (`hU` in place of the four global
units, which the proof uses only for it). -/
theorem finrank_le_four_pole76L {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hv : (a0, b0, d0) ∉ Graph7.coveredList ∧ Graph7.simpleStratum (a0, b0, d0))
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) (hr : 1 < ‖(rq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖Ncap.emb σ x‖ = 1 ∧ ‖Ncap.emb σ (1 - x)‖ = 1 ∧
      ‖Ncap.emb σ y‖ = 1 ∧ ‖Ncap.emb σ (1 - y)‖ = 1) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have hpt : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ
        (Ncap.emb σ x) (Ncap.emb σ y) (Ncap.emb σ (x / (1 - x))) (Ncap.emb σ (y / (1 - y))) :=
    fun σ => Thm221.pt_of aq bq dq Bq Cq rq hx1 hy1 E1 E2 hDK hl1 hl σ (hU σ)
  -- the parameters in `ℂ₇`
  have haC : (aq : C7) * m = α := by
    have h := congrArg (fun q : ℚ => (q : C7)) haq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbC : (bq : C7) * m = β := by
    have h := congrArg (fun q : ℚ => (q : C7)) hbq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdC : (dq : C7) * m = δ := by
    have h := congrArg (fun q : ℚ => (q : C7)) hdq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  -- the residues of the shifts, the order of the pole
  obtain ⟨B0, hB0, cB⟩ := UCap.exists_res hB
  obtain ⟨C0, hC0, cC⟩ := UCap.exists_res hC
  obtain ⟨mr, hmr, hrm⟩ := Pole14.pole_exp hr
  have hb0z' : (b0 : ZMod 7) ≠ 0 := by
    intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hb0] at h1
    exact hv.2.1 h1
  obtain ⟨M, hM, hMa, hMb, hMd⟩ := mat76_of ha0 hb0 hd0 hv
  subst hMa hMb hMd
  -- `b` and `β` are units
  have hb0z : (M.b : ZMod 7) ≠ 0 := hb0z'
  have hb0' : M.b ≠ 0 := fun h => hb0z (by rw [h, Nat.cast_zero])
  have nb0 : ‖(M.b : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one (coprime_seven hb0 hb0')
  have nb : ‖(bq : C7)‖ = 1 := by
    refine Ctr14.unit_of_close nb0 ?_
    rw [norm_sub_rev]
    exact cb
  have nm : ‖(m : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one hm
  have hβ : ‖(β : C7)‖ = 1 := by
    rw [← hbC, norm_mul, nb, nm, mul_one]
  -- every place
  have hP := fun σ : K →ₐ[ℚ] PadicAlgCl 7 =>
    Pole14.pole_place' hm haC hbC hdC (fun E hE => mats76_ent hM hE) (mats76_locOK hM)
      (fun E hE => mats76_nonE hM hE) (fun E hE => mats76_kill hM hE) ha0 hb0 hd0 ca cb cd hb0z
      hB0 hC0 cB cC hmr hrm (hpt σ)
  -- one place
  have hcardK := Branch7.card_embeddings (K := K)
  have hpos : 0 < Fintype.card (K →ₐ[ℚ] PadicAlgCl 7) := by
    rw [hcardK]
    exact Module.finrank_pos
  obtain ⟨σ0⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨E0, hE0, θ0, hroot0, hc0, hh0, -, hdisc0, hq0, hdq0, hsq0, hm1, hop0⟩ := hP σ0
  subst hm1
  -- the residue of `r' = 7r`
  have n7r : ‖((7 * rq : ℚ) : C7)‖ = 1 := by
    rw [Rat.cast_mul, Rat.cast_ofNat, norm_mul, NahmDR.Gauss7.C7.norm_seven, hrm, pow_one]
    norm_num
  obtain ⟨r0, hr07, hres0, hr00⟩ := rat_res n7r.le
  have hr0z : r0 ≠ 0 := fun h0 => by
    have h := hr00.mp h0
    rw [n7r] at h
    exact lt_irrefl _ h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k + 1 = r0 := ⟨r0 - 1, by omega⟩
  have hk6 : k < 6 := by omega
  have hrk : Rg (ιk 1) ((k + 1 : ℕ) : F7) (7 * (rq : C7)) := by
    rw [hk]
    have h := hres0
    rwa [Rat.cast_mul, Rat.cast_ofNat] at h
  -- one open centre, and it is rational
  have hcov : covOK (matRes M) = true := mats76_covOK hM
  have hn49 : 7 * B0 + C0 < 49 := by omega
  have hlen : E0.m.length = 1 :=
    (Pole14.cov_spec hcov hn49 hk6 (Pole14.mem_matRes hE0) (Pole14.mem_matRes hE0) (hop0 hk6 hrk) (hop0 hk6 hrk)).2
  obtain ⟨m0, hm0⟩ := List.length_eq_one_iff.mp hlen
  have hθ0 : θ0 = -(m0 : C7) := by
    rw [hm0] at hroot0
    exact mev1 hroot0
  have nθ0 : ‖θ0‖ = 1 := Ctr14.unit_of_close hh0 hc0
  have hall : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖(aq : C7) + Ncap.emb σ (x / (1 - x)) - θ0‖ < 1 ∧
        ‖hessDet (aq : C7) bq dq (Ncap.emb σ (x / (1 - x))) (Ncap.emb σ (y / (1 - y)))‖ < 1 := by
    intro σ
    obtain ⟨E, hE, θ, hroot, hc, -, hDσ, -, -, -, -, -, hop⟩ := hP σ
    have hEE : E = E0 :=
      (Pole14.cov_spec hcov hn49 hk6 (Pole14.mem_matRes hE) (Pole14.mem_matRes hE0) (hop hk6 hrk) (hop0 hk6 hrk)).1
    rw [hEE, hm0] at hroot
    rw [hθ0, ← mev1 hroot]
    exact ⟨hc, hDσ⟩
  -- the points of all places, in the disc of the rational centre `θ₀`
  have hfr : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      Ncap.emb σ x / (1 - Ncap.emb σ x) = Ncap.emb σ (x / (1 - x)) ∧
        Ncap.emb σ y / (1 - Ncap.emb σ y) = Ncap.emb σ (y / (1 - y)) := by
    intro σ
    have P := hpt σ
    have h1x' : (1 : C7) - Ncap.emb σ x ≠ 0 := fun h => by
      have := P.u1x
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have h1y' : (1 : C7) - Ncap.emb σ y ≠ 0 := fun h => by
      have := P.u1y
      rw [h, norm_zero] at this
      exact zero_ne_one this
    exact ⟨(eq_div_of_mul_eq h1x' P.hXx).symm, (eq_div_of_mul_eq h1y' P.hYy).symm⟩
  have hS : ∀ p ∈ Finset.univ.image
      (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (Ncap.emb σ x, Ncap.emb σ y)),
      (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
      ‖hessDet (aq : C7) bq dq (p.1 / (1 - p.1)) (p.2 / (1 - p.2))‖ < 1 ∧
      ‖(aq : C7) + p.1 / (1 - p.1) - θ0‖ < 1 := by
    intro p hp
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hp
    have P := hpt σ
    obtain ⟨hcσ, hDσ⟩ := hall σ
    dsimp only
    rw [(hfr σ).1, (hfr σ).2]
    exact ⟨P.E1, P.E2, P.ux, P.u1x, P.uy, P.u1y, hDσ, hcσ⟩
  have hmem0 : (Ncap.emb σ0 x, Ncap.emb σ0 y) ∈ Finset.univ.image
      (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (Ncap.emb σ x, Ncap.emb σ y)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ σ0)
  obtain ⟨hdich, hE3, hN3⟩ :=
    Ctr14.tau_cases hm hβ haC hbC hdC hdisc0 nθ0 hq0 hdq0 _ hS ⟨_, hmem0⟩
  -- the centre is Eisenstein
  have h7 : ‖Ctr14.epsC m α β δ aq bq dq θ0‖ = 7⁻¹ := by
    rcases hdich with h | h
    · exact h
    · exfalso
      have h2 := hN3 h _ hmem0
      dsimp only at h2
      rw [(hfr σ0).1] at h2
      exact hsq0 h2
  have hcard3 := (hE3 h7).1
  -- at most three places
  have hinj : Function.Injective
      (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (Ncap.emb σ x, Ncap.emb σ y)) :=
    fun σ τ h => Branch7.embedding_ext hgen (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [← hcardK]
  exact le_trans (Pole14.card_le_three _ hinj _ (fun σ => Finset.mem_image_of_mem _ (Finset.mem_univ σ))
    hcard3) (by norm_num)

end NahmDR.U1S
