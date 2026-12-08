import NahmDR.Flat24D
import NahmDR.Con24L2D12

/-!
# The conic contribution: counting

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 15.3 and 17.
The conic (`G1`) places of an integral-shift datum, `‖D‖ = ‖t‖` and `‖XY − 1‖ < ‖t‖`, number at
most `bnd r̄` (`2` if `r̄ = 0`, else `4`):

* off the flat fibres, the residue `h̄` of `h = tα + X` is a root of the census polynomial `gp`
  and determines the place (`conic_count`);
* in a flat fibre with `γ ≡ 1` there is no place on the exact locus (`flat_none`, Lemma 15.17;
  `XY = 1` means `x + y = 1`), and off it `h̄` is a root of `g_{c̄,η̄}` of degree at most two and
  determines the place (`flat_trans_count`, Proposition 15.16, Lemma 15.15);
* the flat fibres with `γ ≡ 0` (direction `(1, 0, 0)`) are exchanged with those of direction
  `(0, 0, 1)` by `(X, Y, α, γ, B, C) ↦ (Y, X, γ, α, C, B)` (`Pl.swap`, `flat_count_all`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Calc NahmDR.QPoly NahmDR.Cen22 NahmDR.Cusp24 NahmDR.FPoly
  NahmDR.Res22 NahmDR.Lemma223

namespace NahmDR.Con24

namespace Pl

variable {a b g B0 C0 r : ℕ} {t α β γ B C rr X Y δ : C7}

/-- `Y` is a unit at a conic place. -/
theorem hY (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) : ‖Y‖ = 1 := by
  have h1 : ‖X * Y - 1‖ < ‖(1 : C7)‖ := by
    rw [norm_one]
    exact P.hσ.trans P.ht
  have h2 := UCensus.norm_eq_of_sub_lt h1
  rw [norm_one, norm_mul, P.hX, one_mul] at h2
  exact h2

/-- **The exchange** `(X, Y, α, γ, B, C) ↦ (Y, X, γ, α, C, B)` of conic places. -/
theorem swap (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) (hY1 : ‖1 + Y‖ = 1) :
    Pl g b a C0 B0 r t γ β α C B rr Y X δ := by
  have hs : hessDet (t * γ) (1 + t * β) (t * α) Y X =
      hessDet (t * α) (1 + t * β) (t * γ) X Y := by
    unfold hessDet
    ring
  exact {
    ht0 := P.ht0
    ht := P.ht
    cα := P.cγ
    cβ := P.cβ
    cγ := P.cα
    cB := P.cC
    cC := P.cB
    cρ := P.cρ
    hX := P.hY
    hX1 := hY1
    hD := by
      rw [hs]
      exact P.hD
    hδ := P.hδ
    hσ := by
      rw [mul_comm]
      exact P.hσ
    e1 := by
      rw [Psi_swap, hs]
      exact P.e1
    e2 := by
      rw [Psi_swap]
      exact P.e2
    e3 := by
      rw [Psi_swap]
      exact P.e3
    e4 := by
      rw [Psi_swap]
      exact P.e4 }

end Pl

/-! ## Off the flat fibres -/

set_option maxHeartbeats 1000000 in
/-- **The conic places of a non-flat datum** number at most `bnd r̄`. -/
theorem conic_count {a b g B0 C0 r : ℕ} (hd : (a, b, g) ∈ Ent24.dirs57) (hB : B0 < 7)
    (hC : C0 < 7) (hr : r < 7) (hf : (a, b, g, B0, C0, r) ∉ flat24) {t α β γ B C rr : C7}
    {ι : Type*} (S : Finset ι) (X Y δ : ι → C7)
    (hP : ∀ i ∈ S, Pl a b g B0 C0 r t α β γ B C rr (X i) (Y i) (δ i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, X i = X j → Y i = Y j → i = j) :
    S.card ≤ bnd (r : ZMod 7) := by
  refine le_trans (Finset.card_le_card_of_injOn (fun i => Flat.resC (t * α + X i)) ?_ ?_)
    (gp_card hd hB hC hr hf)
  · intro i hi
    have P := hP i (Finset.mem_coe.mp hi)
    have h0 := P.gp_root hd hB hC hr hf
    rw [← Flat.resC_eq P.hh.le] at h0
    exact mem_roots_gp hd hB hC hr hf h0
  · intro i hi j hj hij
    have hi' := Finset.mem_coe.mp hi
    have hj' := Finset.mem_coe.mp hj
    have P := hP i hi'
    have P' := hP j hj'
    have hij' : Flat.resC (t * α + X i) = Flat.resC (t * α + X j) := hij
    have e : res (oc (t * α + X i) P.hh.le) = res (oc (t * α + X j) P'.hh.le) := by
      rw [← Flat.resC_eq P.hh.le, ← Flat.resC_eq P'.hh.le]
      exact hij'
    obtain ⟨hX, hY⟩ := P.unique P' hd hB hC hr hf e
    exact hinj i hi' j hj' hX hY

namespace Flat

/-! ## The exact locus -/

set_option maxHeartbeats 1000000 in
/-- **No conic place on the exact locus** (Lemma 15.17): there `XY = 1`. -/
theorem flat_none {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ℕ}
    (hfib : flatFib f (c : ZMod 7) = true) {a b g B0 C0 r : ℕ} {t α β γ B C rr X Y δ : C7}
    (P : Pl a b g B0 C0 r t α β γ B C rr X Y δ) (nγ : ‖γ‖ = 1)
    (cC : (f = 1 ∨ f = 3) → ‖C - (c : C7)‖ < 1)
    (eA : α * γ⁻¹ = aS f) (eβ : β * γ⁻¹ = bS f) (eB : B = lBs f C)
    (eC : C = lCs f (t * γ) C) (eR : t * γ * rr = lR f (t * γ) C) : X * Y = 1 := by
  have hγ0 : γ ≠ 0 := by
    intro e
    rw [e, norm_zero] at nγ
    exact zero_ne_one nγ
  have hgi : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ0
  have nγi : ‖γ⁻¹‖ = 1 := by rw [norm_inv, nγ, inv_one]
  have ntγ1 : ‖t * γ‖ < 1 := by
    rw [norm_mul, nγ, mul_one]
    exact P.ht
  have hδ0 : δ ≠ 0 := by
    intro e
    have h1 := P.hδ
    rw [e, norm_zero] at h1
    exact zero_ne_one h1
  have hF : ∀ j ∈ [1, 2, 3, 4], Fv j (t * γ) (t * α + X) (δ * γ⁻¹) (aS f) (bS f) (lBs f C)
      (lCs f (t * γ) C) (lR f (t * γ) C) = 0 := by
    intro j hj
    rw [← eA, ← eβ, ← eB, ← eC, ← eR]
    exact P.flat_eqs hγ0 hj
  have s0 : ‖α * γ⁻¹ - aS f‖ < 1 := by
    rw [eA, sub_self, norm_zero]
    exact zero_lt_one
  have s1 : ‖β * γ⁻¹ - bS f‖ < 1 := by
    rw [eβ, sub_self, norm_zero]
    exact zero_lt_one
  have iδ : ‖δ * γ⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_mul, P.hδ, nγi, one_mul])
  have hδ' := flat_exact hf hfib chk2H1_ok chk2H2_ok chk2H3_ok chk2H4_ok
    (chkP_facts chkP1_ok).1 (chkP_facts chkP2_ok).1 (chkP_facts chkP3_ok).1
    (chkP_facts chkP4_ok).1 (mul_ne_zero P.ht0 hγ0) ntγ1 P.hh P.hh1 iδ
    (mul_ne_zero hδ0 (inv_ne_zero hγ0)) (flat_dg P nγ s0 s1) P.iC cC hF
  have hxy := exact_XY ntγ1 P.hh hδ'
  rw [← eA, ← eβ, P.flat_Y hγ0] at hxy
  have e1 : t * α + X - t * γ * (α * γ⁻¹) = X := by
    linear_combination (-(t * α)) * hgi
  rw [e1] at hxy
  exact hxy

/-! ## Off the exact locus -/

set_option maxHeartbeats 1000000 in
/-- **At most two conic places off the exact locus** (Proposition 15.16, Lemma 15.15). -/
theorem flat_trans_count {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ℕ}
    (hfib : flatFib f (c : ZMod 7) = true) (hjac : jacFib f (c : ZMod 7) = true)
    {a b g B0 C0 r : ℕ} {t α β γ B C rr : C7} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (nγ : ‖γ‖ = 1)
    (iC : ‖C‖ ≤ 1) (cC : (f = 1 ∨ f = 3) → ‖C - (c : C7)‖ < 1)
    (s0 : ‖α * γ⁻¹ - aS f‖ < 1) (s1 : ‖β * γ⁻¹ - bS f‖ < 1)
    {w : C7} {e0 e1 e3 e4 e5 : ℕ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1)
    (c0 : ‖(α * γ⁻¹ - aS f) * w⁻¹ - (e0 : C7)‖ < 1)
    (c1 : ‖(β * γ⁻¹ - bS f) * w⁻¹ - (e1 : C7)‖ < 1)
    (c3 : ‖(B - lBs f C) * w⁻¹ - (e3 : C7)‖ < 1)
    (c4 : ‖(C - lCs f (t * γ) C) * w⁻¹ - (e4 : C7)‖ < 1)
    (c5 : ‖(t * γ * rr - lR f (t * γ) C) * w⁻¹ - (e5 : C7)‖ < 1)
    (he4 : (f = 1 ∨ f = 3) → (e4 : ZMod 7) = 0)
    (hne : (e0 : ZMod 7) ≠ 0 ∨ (e1 : ZMod 7) ≠ 0 ∨ (e3 : ZMod 7) ≠ 0 ∨ (e4 : ZMod 7) ≠ 0 ∨
      (e5 : ZMod 7) ≠ 0)
    {ι : Type*} (S : Finset ι) (X Y δ : ι → C7)
    (hP : ∀ i ∈ S, Pl a b g B0 C0 r t α β γ B C rr (X i) (Y i) (δ i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, X i = X j → Y i = Y j → i = j) : S.card ≤ 2 := by
  have hγ0 : γ ≠ 0 := by
    intro e
    rw [e, norm_zero] at nγ
    exact zero_ne_one nγ
  have nγi : ‖γ⁻¹‖ = 1 := by rw [norm_inv, nγ, inv_one]
  have ntγ1 : ‖t * γ‖ < 1 := by
    rw [norm_mul, nγ, mul_one]
    exact ht
  have htγ0 : t * γ ≠ 0 := mul_ne_zero ht0 hγ0
  have hcan : ∀ z : C7, z * w⁻¹ * w = z := fun z => inv_mul_cancel_right₀ hw0 z
  have i0 : aS f + (α * γ⁻¹ - aS f) * w⁻¹ * w = α * γ⁻¹ := by
    rw [hcan]
    ring
  have i1 : bS f + (β * γ⁻¹ - bS f) * w⁻¹ * w = β * γ⁻¹ := by
    rw [hcan]
    ring
  have i3 : lBs f C + (B - lBs f C) * w⁻¹ * w = B := by
    rw [hcan]
    ring
  have i4 : lCs f (t * γ) C + (C - lCs f (t * γ) C) * w⁻¹ * w = C := by
    rw [hcan]
    ring
  have i5 : lR f (t * γ) C + (t * γ * rr - lR f (t * γ) C) * w⁻¹ * w = t * γ * rr := by
    rw [hcan]
    ring
  have hF : ∀ i ∈ S, ∀ j ∈ [1, 2, 3, 4], Fv j (t * γ) (t * α + X i) (δ i * γ⁻¹)
      (aS f + (α * γ⁻¹ - aS f) * w⁻¹ * w) (bS f + (β * γ⁻¹ - bS f) * w⁻¹ * w)
      (lBs f C + (B - lBs f C) * w⁻¹ * w) (lCs f (t * γ) C + (C - lCs f (t * γ) C) * w⁻¹ * w)
      (lR f (t * γ) C + (t * γ * rr - lR f (t * γ) C) * w⁻¹ * w) = 0 := by
    intro i hi j hj
    rw [i0, i1, i3, i4, i5]
    exact (hP i hi).flat_eqs hγ0 hj
  have iδ : ∀ i ∈ S, ‖δ i * γ⁻¹‖ ≤ 1 := fun i hi =>
    le_of_eq (by rw [norm_mul, (hP i hi).hδ, nγi, one_mul])
  have hδ0 : ∀ i ∈ S, δ i * γ⁻¹ ≠ 0 := by
    intro i hi
    refine mul_ne_zero (fun e => ?_) (inv_ne_zero hγ0)
    have h1 := (hP i hi).hδ
    rw [e, norm_zero] at h1
    exact zero_ne_one h1
  have hδg : ∀ i ∈ S, ‖δ i * γ⁻¹ - gOf f (t * γ) (t * α + X i)‖ < 1 :=
    fun i hi => flat_dg (hP i hi) nγ s0 s1
  have hlen := eOf_length hf (e0 : ZMod 7) (e1 : ZMod 7) (e3 : ZMod 7) (e4 : ZMod 7)
    (e5 : ZMod 7)
  have hne' := eOf_ne hf he4 hne
  have hroot : ∀ i ∈ S, (toPoly (gpF f (c : ZMod 7) (eOf f (e0 : ZMod 7) (e1 : ZMod 7)
      (e3 : ZMod 7) (e4 : ZMod 7) (e5 : ZMod 7)))).eval₂ φ7 (resC (t * α + X i)) = 0 :=
    fun i hi => flat_root hf hfib chk2H1_ok chk2H2_ok chk2H3_ok chk2H4_ok
      (chkP_facts chkP1_ok).1 (chkP_facts chkP2_ok).1 (chkP_facts chkP3_ok).1
      (chkP_facts chkP4_ok).1 htγ0 ntγ1 (hP i hi).hh (hP i hi).hh1 (iδ i hi) (hδ0 i hi)
      (hδg i hi) iC cC hw0 hw1 c0 c1 c3 c4 c5 he4 hne (hF i hi)
  refine le_trans (Finset.card_le_card_of_injOn (fun i => resC (t * α + X i)) ?_ ?_)
    (gpF_card hfib hlen hne').1
  · intro i hi
    exact mem_roots_gpF hfib hlen hne' (hroot i (Finset.mem_coe.mp hi))
  · intro i hi j hj hij
    have hi' := Finset.mem_coe.mp hi
    have hj' := Finset.mem_coe.mp hj
    have hij' : resC (t * α + X i) = resC (t * α + X j) := hij
    obtain ⟨hh, hd⟩ := flat_unique hf hfib hjac chk2H1_ok chk2H2_ok chk2H3_ok chk2H4_ok
      (chkP_facts chkP1_ok).1 (chkP_facts chkP2_ok).1 (chkP_facts chkP3_ok).1
      (chkP_facts chkP4_ok).1 htγ0 ntγ1 iC cC hw0 hw1 c0 c1 c3 c4 c5 he4 hne
      (hP i hi').hh (hP i hi').hh1 (iδ i hi') (hδ0 i hi') (hδg i hi')
      (hP j hj').hh (hP j hj').hh1 (iδ j hj') (hδ0 j hj') (hδg j hj') (hF i hi') (hF j hj')
      hij'
    have hX : X i = X j := add_left_cancel hh
    have hY := (hP i hi').flat_Y hγ0
    rw [hh, hd, (hP j hj').flat_Y hγ0] at hY
    exact hinj i hi' j hj' hX hY.symm

/-! ## The flat fibres -/

set_option maxHeartbeats 1000000 in
/-- **At most two conic places in a flat fibre with `γ ≡ 1`.** -/
theorem flat_count {a b g B0 C0 r : ℕ} (hfl : (a, b, g, B0, C0, r) ∈ flat24) (hg : g = 1)
    {t α β γ B C rr : C7} (rt : IsRat t) (rα : IsRat α) (rβ : IsRat β) (rγ : IsRat γ)
    (rB : IsRat B) (rC : IsRat C) (rr' : IsRat rr)
    {ι : Type*} (S : Finset ι) (X Y δ : ι → C7)
    (hP : ∀ i ∈ S, Pl a b g B0 C0 r t α β γ B C rr (X i) (Y i) (δ i))
    (hXY : ∀ i ∈ S, X i * Y i ≠ 1)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, X i = X j → Y i = Y j → i = j) : S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with hS | ⟨i0, hi0⟩
  · rw [hS, Finset.card_empty]
    exact Nat.zero_le 2
  subst hg
  have P0 := hP i0 hi0
  obtain ⟨hf, -, -, -, -⟩ := flat_fam hfl rfl
  have h24 := h24_of hfl rfl
  have h24' : (famOf a B0 C0 = 2 ∨ famOf a B0 C0 = 4) → ((C0 : ℕ) : ZMod 7) = 3 :=
    fun h => by rw [h24 h] <;> decide
  have hfib := flatFib_of hf h24'
  have hjac := jacFib_ofZ hf h24'
  have nγ : ‖γ‖ = 1 := (near_one_inv P0.cγ).2
  obtain ⟨s0, s1, -, -, -⟩ := flat_small hfl rfl P0.ht P0.cα P0.cβ P0.cγ P0.cB P0.cC P0.cρ h24
  by_cases hτ : (α * γ⁻¹ - aS (famOf a B0 C0) = 0 ∧ β * γ⁻¹ - bS (famOf a B0 C0) = 0 ∧
      B - lBs (famOf a B0 C0) C = 0 ∧ C - lCs (famOf a B0 C0) (t * γ) C = 0 ∧
      t * γ * rr - lR (famOf a B0 C0) (t * γ) C = 0)
  · exfalso
    obtain ⟨z0, z1, z3, z4, z5⟩ := hτ
    exact hXY i0 hi0 (flat_none hf hfib P0 nγ (fun _ => P0.cC) (sub_eq_zero.mp z0)
      (sub_eq_zero.mp z1) (sub_eq_zero.mp z3) (sub_eq_zero.mp z4) (sub_eq_zero.mp z5))
  · obtain ⟨w, e0, e1, e3, e4, e5, hw0, hw1, c0, c1, c3, c4, c5, he4, hne⟩ :=
      flat_transverse hfl rfl rt rα rβ rγ rB rC rr' P0.ht P0.cα P0.cβ P0.cγ P0.cB P0.cC P0.cρ
        hτ
    exact flat_trans_count hf hfib hjac P0.ht0 P0.ht nγ P0.iC (fun _ => P0.cC) s0 s1 hw0 hw1
      c0 c1 c3 c4 c5 he4 hne S X Y δ hP hinj

/-- The flat entries: `γ ≡ 1`, or `α ≡ 1, γ ≡ 0` with the exchanged entry flat. -/
theorem flat_g : ∀ e ∈ flat24, e.2.2.1 = 1 ∨
    (e.1 = 1 ∧ (e.2.2.1, e.2.1, e.1, e.2.2.2.2.1, e.2.2.2.1, e.2.2.2.2.2) ∈ flat24) := by
  decide

/-- **At most two conic places in a flat fibre.** -/
theorem flat_count_all {a b g B0 C0 r : ℕ} (hfl : (a, b, g, B0, C0, r) ∈ flat24)
    {t α β γ B C rr : C7} (rt : IsRat t) (rα : IsRat α) (rβ : IsRat β) (rγ : IsRat γ)
    (rB : IsRat B) (rC : IsRat C) (rr' : IsRat rr)
    {ι : Type*} (S : Finset ι) (X Y δ : ι → C7)
    (hP : ∀ i ∈ S, Pl a b g B0 C0 r t α β γ B C rr (X i) (Y i) (δ i))
    (hY1 : ∀ i ∈ S, ‖1 + Y i‖ = 1) (hXY : ∀ i ∈ S, X i * Y i ≠ 1)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, X i = X j → Y i = Y j → i = j) : S.card ≤ 2 := by
  rcases flat_g _ hfl with hg | ⟨ha, hsw⟩
  · exact flat_count hfl hg rt rα rβ rγ rB rC rr' S X Y δ hP hXY hinj
  · have ha' : a = 1 := ha
    have hsw' : (g, b, a, C0, B0, r) ∈ flat24 := hsw
    exact flat_count hsw' ha' rt rγ rβ rα rC rB rr' S Y X δ
      (fun i hi => (hP i hi).swap (hY1 i hi))
      (fun i hi => by
        rw [mul_comm]
        exact hXY i hi)
      (fun i hi j hj hY hX => hinj i hi j hj hX hY)

end Flat

/-! ## All conic places -/

/-- **The conic places of an integral-shift datum number at most `bnd r̄`.** -/
theorem g1_count {a b g B0 C0 r : ℕ} (hd : (a, b, g) ∈ Ent24.dirs57) (hB : B0 < 7)
    (hC : C0 < 7) (hr : r < 7) {t α β γ B C rr : C7} (rt : IsRat t) (rα : IsRat α)
    (rβ : IsRat β) (rγ : IsRat γ) (rB : IsRat B) (rC : IsRat C) (rr' : IsRat rr)
    {ι : Type*} (S : Finset ι) (X Y δ : ι → C7)
    (hP : ∀ i ∈ S, Pl a b g B0 C0 r t α β γ B C rr (X i) (Y i) (δ i))
    (hY1 : ∀ i ∈ S, ‖1 + Y i‖ = 1) (hXY : ∀ i ∈ S, X i * Y i ≠ 1)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, X i = X j → Y i = Y j → i = j) :
    S.card ≤ bnd (r : ZMod 7) := by
  by_cases hf : (a, b, g, B0, C0, r) ∈ flat24
  · refine le_trans (Flat.flat_count_all hf rt rα rβ rγ rB rC rr' S X Y δ hP hY1 hXY hinj) ?_
    unfold bnd
    split_ifs <;> norm_num
  · exact conic_count hd hB hC hr hf S X Y δ hP hinj

end NahmDR.Con24
