import NahmDR.UPl24
import NahmDR.Flat24D

/-!
# Determinant-unit places: counting

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 17 and 20.2.
At a determinant-unit place (`‖D‖ = 1`) of an integral-shift datum the scalar `r` is integral
(`u_int`), the residue point `(h̄, D̄)` determines the place (`u_inj`, by the Nahm Jacobian at a
unit determinant, `Unit22.unit_unique`), and these residue points satisfy the census equations
and, at the six exact centres, the rank conditions of Section 20.2 in the normalised direction
`η̄` of `θ = (tα, tβ, tγ, B − B₀, C − C₀)`; so there are at most two such places (`u_count`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Cusp24 NahmDR.FPoly NahmDR.Res22 NahmDR.Lemma223

namespace NahmDR.Con24.UC

set_option maxHeartbeats 1000000 in
/-- **`r` is integral at a determinant-unit place.** -/
theorem u_int {a β d B C rr X Y : C7} (na : ‖a‖ < 1) (nβ : ‖β‖ < 1) (nd : ‖d‖ < 1)
    (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1) (hX : ‖X‖ = 1) (hD : ‖hessDet a (1 + β) d X Y‖ = 1)
    (e1 : Psi a (1 + β) d B C X Y 1 = rr * hessDet a (1 + β) d X Y ^ 3) : ‖rr‖ ≤ 1 := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = max ‖a‖ (max ‖β‖ ‖d‖) := ⟨_, rfl⟩
  have hε1 : ε < 1 := by
    rw [hε]
    exact max_lt na (max_lt nβ nd)
  have na' : ‖a‖ ≤ ε := by
    rw [hε]
    exact le_max_left _ _
  have nβ' : ‖β‖ ≤ ε := by
    rw [hε]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have nd' : ‖d‖ ≤ ε := by
    rw [hε]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hh : ‖a + X‖ = 1 := by
    refine norm_eq_of_close hX ?_
    rw [add_sub_cancel_right]
    exact na
  have hD0 : hessDet a (1 + β) d X Y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hD
    exact zero_ne_one hD
  have L := u_lit (j := 1) (by simp) hε1 na' nβ' nd' iB iC hh hD.le hD0
  have i0 : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  obtain ⟨hl, -⟩ := Flat.resC_evN2 hh.le hD.le na.le nβ.le nd.le iB iC i0 (parseN2 (sUof 1))
  have h1 : ‖(a + X) ^ (3 * 1) * Psi a (1 + β) d B C X Y 1‖ ≤ 1 := by
    have e : (a + X) ^ (3 * 1) * Psi a (1 + β) d B C X Y 1 =
        ((a + X) ^ (3 * 1) * Psi a (1 + β) d B C X Y 1 -
          evN2 (a + X) (hessDet a (1 + β) d X Y) a β d B C 0 (parseN2 (sUof 1))) +
        evN2 (a + X) (hessDet a (1 + β) d X Y) a β d B C 0 (parseN2 (sUof 1)) := by ring
    rw [e]
    exact Excl7.ultra_add_le L.le hl
  rw [e1, norm_mul, norm_mul, norm_pow, norm_pow, hh, hD] at h1
  simp only [one_pow, one_mul, mul_one] at h1
  exact h1

set_option maxHeartbeats 1000000 in
/-- **Two determinant-unit places with the same residue point are equal.** -/
theorem u_inj {B0 C0 r0 : ℕ} {t α β γ B C rr : C7} {m : ℕ} (hm : Nat.Coprime 7 m)
    {ea eb ed : ℤ} (hea : t * α * (m : C7) = (ea : C7))
    (heb : (1 + t * β) * (m : C7) = (eb : C7)) (hed : t * γ * (m : C7) = (ed : C7))
    {x y x' y' : C7}
    (P : PlU B0 C0 r0 (t * α) (t * β) (t * γ) B C rr (x / (1 - x)) (y / (1 - y)))
    (P' : PlU B0 C0 r0 (t * α) (t * β) (t * γ) B C rr (x' / (1 - x')) (y' / (1 - y')))
    (hx : ‖x‖ = 1) (h1x : ‖1 - x‖ = 1) (hy : ‖y‖ = 1) (h1y : ‖1 - y‖ = 1)
    (h1x' : ‖1 - x'‖ = 1) (h1y' : ‖1 - y'‖ = 1)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (E1' : (1 - x') ^ m = x' ^ ea * y' ^ eb) (E2' : (1 - y') ^ m = x' ^ eb * y' ^ ed)
    (hres : Flat.resC (t * α + x / (1 - x)) = Flat.resC (t * α + x' / (1 - x')))
    (hresD : Flat.resC (hessDet (t * α) (1 + t * β) (t * γ) (x / (1 - x)) (y / (1 - y))) =
      Flat.resC (hessDet (t * α) (1 + t * β) (t * γ) (x' / (1 - x')) (y' / (1 - y')))) :
    x' = x ∧ y' = y := by
  have h1x0 : (1 : C7) - x ≠ 0 := fun h => by rw [h, norm_zero] at h1x; exact zero_ne_one h1x
  have h1y0 : (1 : C7) - y ≠ 0 := fun h => by rw [h, norm_zero] at h1y; exact zero_ne_one h1y
  have h1x0' : (1 : C7) - x' ≠ 0 := fun h => by
    rw [h, norm_zero] at h1x'
    exact zero_ne_one h1x'
  have h1y0' : (1 : C7) - y' ≠ 0 := fun h => by
    rw [h, norm_zero] at h1y'
    exact zero_ne_one h1y'
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x0
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y0
  have hXx' : x' / (1 - x') * (1 - x') = x' := div_mul_cancel₀ x' h1x0'
  have hYy' : y' / (1 - y') * (1 - y') = y' := div_mul_cancel₀ y' h1y0'
  -- the congruences of `X` and `Y`
  have hhX : ‖(t * α + x / (1 - x)) - (t * α + x' / (1 - x'))‖ < 1 :=
    Flat.sub_lt_of_resC P.hh.le P'.hh.le hres
  have dX : ‖x / (1 - x) - x' / (1 - x')‖ < 1 := by
    have e : x / (1 - x) - x' / (1 - x') = (t * α + x / (1 - x)) - (t * α + x' / (1 - x')) := by
      ring
    rw [e]
    exact hhX
  have dD : ‖hessDet (t * α) (1 + t * β) (t * γ) (x / (1 - x)) (y / (1 - y)) -
      hessDet (t * α) (1 + t * β) (t * γ) (x' / (1 - x')) (y' / (1 - y'))‖ < 1 :=
    Flat.sub_lt_of_resC P.hD.le P'.hD.le hresD
  have iY : ‖y / (1 - y)‖ ≤ 1 := P.hY.le
  have ntg : ‖t * γ + y / (1 - y)‖ ≤ 1 := FlatExtra.nle_add (le_of_lt P.nd) iY
  have dY : ‖y / (1 - y) - y' / (1 - y')‖ < 1 := by
    have e : (t * α + x' / (1 - x')) * (y / (1 - y) - y' / (1 - y')) =
        (hessDet (t * α) (1 + t * β) (t * γ) (x / (1 - x)) (y / (1 - y)) -
          hessDet (t * α) (1 + t * β) (t * γ) (x' / (1 - x')) (y' / (1 - y'))) -
        ((t * α + x / (1 - x)) - (t * α + x' / (1 - x'))) * (t * γ + y / (1 - y)) := by
      unfold hessDet
      ring
    have h2 : ‖(t * α + x' / (1 - x')) * (y / (1 - y) - y' / (1 - y'))‖ < 1 := by
      rw [e]
      exact nlt_sub dD (BP.slt_mul_right hhX ntg)
    rw [norm_mul, P'.hh, one_mul] at h2
    exact h2
  -- back to `x` and `y`
  have ex : x' - x = (x' / (1 - x') - x / (1 - x)) * (1 - x') * (1 - x) := by
    linear_combination (-(1 - x)) * hXx' + (1 - x') * hXx
  have ey : y' - y = (y' / (1 - y') - y / (1 - y)) * (1 - y') * (1 - y) := by
    linear_combination (-(1 - y)) * hYy' + (1 - y') * hYy
  have hxx : ‖x' - x‖ < 1 := by
    rw [ex, norm_mul, norm_mul, h1x', h1x, mul_one, mul_one, norm_sub_rev]
    exact dX
  have hyy : ‖y' - y‖ < 1 := by
    rw [ey, norm_mul, norm_mul, h1y', h1y, mul_one, mul_one, norm_sub_rev]
    exact dY
  exact Unit22.unit_unique hm hea heb hed hx h1x hy h1y hXx hYy E1 E2 E1' E2' P.hD hxx hyy

/-- The exceptional centres and their linear literals. -/
theorem exc_cs {B0 C0 : ℕ} (hB : B0 < 7) (hC : C0 < 7)
    (h : excOK (B0 : ZMod 7) (C0 : ZMod 7) = true) :
    (B0, C0, (excS (B0 : ZMod 7) (C0 : ZMod 7)).1) ∈ csOf 2 ∧
      (B0, C0, (excS (B0 : ZMod 7) (C0 : ZMod 7)).2) ∈ csOf 4 := by
  have key : (B0 = 0 ∧ C0 = 0) ∨ (B0 = 0 ∧ C0 = 1) ∨ (B0 = 1 ∧ C0 = 0) := by
    unfold excOK at h
    have h' := of_decide_eq_true h
    interval_cases B0 <;> interval_cases C0 <;> revert h' <;> decide
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have c1 : ((0 : ℕ) : ZMod 7) = 0 ∧ ((0 : ℕ) : ZMod 7) = 0 := by decide
    have e : excS ((0 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) = (sG2a, sG4a) := by
      unfold excS
      rw [if_pos c1]
    rw [e]
    exact ⟨List.Mem.head _, List.Mem.head _⟩
  · have c1 : ¬ (((0 : ℕ) : ZMod 7) = 0 ∧ ((1 : ℕ) : ZMod 7) = 0) := by decide
    have c2 : ((0 : ℕ) : ZMod 7) = 0 ∧ ((1 : ℕ) : ZMod 7) = 1 := by decide
    have e : excS ((0 : ℕ) : ZMod 7) ((1 : ℕ) : ZMod 7) = (sG2b, sG4b) := by
      unfold excS
      rw [if_neg c1, if_pos c2]
    rw [e]
    exact ⟨List.Mem.tail _ (List.Mem.head _), List.Mem.tail _ (List.Mem.head _)⟩
  · have c1 : ¬ (((1 : ℕ) : ZMod 7) = 0 ∧ ((0 : ℕ) : ZMod 7) = 0) := by decide
    have c2 : ¬ (((1 : ℕ) : ZMod 7) = 0 ∧ ((0 : ℕ) : ZMod 7) = 1) := by decide
    have e : excS ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) = (sG2c, sG4c) := by
      unfold excS
      rw [if_neg c1, if_neg c2]
    rw [e]
    exact ⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩

set_option maxHeartbeats 1000000 in
/-- **The rank condition at a determinant-unit place over an exceptional centre.** -/
theorem u_rankC {j : ℕ} (hj : j = 2 ∨ j = 4) {B0 C0 r0 : ℕ} {s : String}
    (hc : (B0, C0, s) ∈ csOf j) {t α β γ B C rr X Y w : C7} {ea' eb' ed' eB' eC' : ℕ}
    (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1)
    (ca : ‖t * α * w⁻¹ - (ea' : C7)‖ < 1) (cb : ‖t * β * w⁻¹ - (eb' : C7)‖ < 1)
    (cd : ‖t * γ * w⁻¹ - (ed' : C7)‖ < 1) (cB : ‖(B - (B0 : C7)) * w⁻¹ - (eB' : C7)‖ < 1)
    (cC : ‖(C - (C0 : C7)) * w⁻¹ - (eC' : C7)‖ < 1)
    (P : PlU B0 C0 r0 (t * α) (t * β) (t * γ) B C rr X Y)
    (hPsi : Psi (t * α) (1 + t * β) (t * γ) B C X Y j = 0) :
    rankC [(ea' : ZMod 7), (eb' : ZMod 7), (ed' : ZMod 7), (eB' : ZMod 7), (eC' : ZMod 7)] s
      (Flat.resC (t * α + X)) (Flat.resC (hessDet (t * α) (1 + t * β) (t * γ) X Y)) := by
  have sc : ∀ z : C7, w * (z * w⁻¹) = z := fun z => by
    rw [mul_comm w, inv_mul_cancel_right₀ hw0]
  have sa := sc (t * α)
  have sb := sc (t * β)
  have sd := sc (t * γ)
  have sB : (B0 : C7) + w * ((B - (B0 : C7)) * w⁻¹) = B := by
    rw [sc]
    ring
  have sC : (C0 : C7) + w * ((C - (C0 : C7)) * w⁻¹) = C := by
    rw [sc]
    ring
  have ia := Cen22.int_of_cong ca
  have ib := Cen22.int_of_cong cb
  have idd := Cen22.int_of_cong cd
  have iB := Cen22.int_of_cong cB
  have iC := Cen22.int_of_cong cC
  have hh : ‖w * (t * α * w⁻¹) + X‖ = 1 := by
    rw [sa]
    exact P.hh
  have hD : ‖hessDet (w * (t * α * w⁻¹)) (1 + w * (t * β * w⁻¹)) (w * (t * γ * w⁻¹)) X Y‖ = 1 := by
    rw [sa, sb, sd]
    exact P.hD
  have hP' : Psi (w * (t * α * w⁻¹)) (1 + w * (t * β * w⁻¹)) (w * (t * γ * w⁻¹))
      ((B0 : C7) + w * ((B - (B0 : C7)) * w⁻¹)) ((C0 : C7) + w * ((C - (C0 : C7)) * w⁻¹)) X Y j =
      0 := by
    rw [sa, sb, sd, sB, sC]
    exact hPsi
  have hr := u_rank hj hc hw0 hw1 ia ib idd iB iC hh hD hP'
  rw [sa, sb, sd] at hr
  have i0 : ‖(0 : C7)‖ ≤ 1 := by
    rw [norm_zero]
    exact zero_le_one
  obtain ⟨-, hres⟩ := Flat.resC_evN2 P.hh.le P.hD.le ia ib idd iB iC i0 (parseN2 s)
  rw [Flat.resC_eq_zero hr, Flat.resC_nat ca, Flat.resC_nat cb, Flat.resC_nat cd,
    Flat.resC_nat cB, Flat.resC_nat cC, Flat.resC_zero] at hres
  exact hres.symm

set_option maxHeartbeats 1000000 in
/-- **At most two determinant-unit places** (Section 17, Section 20.2). -/
theorem u_count {B0 C0 r0 : ℕ} (hB0 : B0 < 7) (hC0 : C0 < 7) {t α β γ B C rr : C7}
    (rt : IsRat t) (rα : IsRat α) (rβ : IsRat β) (rγ : IsRat γ) (rB : IsRat B) (rC : IsRat C)
    (nta : ‖t * α‖ < 1) (ntb : ‖t * β‖ < 1) (ntd : ‖t * γ‖ < 1)
    (cB : ‖B - (B0 : C7)‖ < 1) (cC : ‖C - (C0 : C7)‖ < 1)
    (hθ : ¬ (t * α = 0 ∧ t * β = 0 ∧ t * γ = 0 ∧ B - (B0 : C7) = 0 ∧ C - (C0 : C7) = 0))
    {m : ℕ} (hm : Nat.Coprime 7 m) {ea eb ed : ℤ} (hea : t * α * (m : C7) = (ea : C7))
    (heb : (1 + t * β) * (m : C7) = (eb : C7)) (hed : t * γ * (m : C7) = (ed : C7))
    {ι : Type*} (S : Finset ι) (x y : ι → C7)
    (hU : ∀ i ∈ S, PlU B0 C0 r0 (t * α) (t * β) (t * γ) B C rr (x i / (1 - x i))
      (y i / (1 - y i)))
    (hx : ∀ i ∈ S, ‖x i‖ = 1) (h1x : ∀ i ∈ S, ‖1 - x i‖ = 1)
    (hy : ∀ i ∈ S, ‖y i‖ = 1) (h1y : ∀ i ∈ S, ‖1 - y i‖ = 1)
    (E1 : ∀ i ∈ S, (1 - x i) ^ m = x i ^ ea * y i ^ eb)
    (E2 : ∀ i ∈ S, (1 - y i) ^ m = x i ^ eb * y i ^ ed)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, x i = x j → y i = y j → i = j) : S.card ≤ 2 := by
  classical
  -- the normalised direction of `θ`
  have rB0 : IsRat (B0 : C7) := ⟨(B0 : ℚ), Rat.cast_natCast B0⟩
  have rC0 : IsRat (C0 : C7) := ⟨(C0 : ℚ), Rat.cast_natCast C0⟩
  obtain ⟨w, ea', eb', ed', eB', eC', hw0, hw1, ca, cb, cd, cBB, cCC, hne⟩ :=
    Flat.normalize5 (rt.mul rα) (rt.mul rβ) (rt.mul rγ) (rB.sub rB0) (rC.sub rC0) nta ntb ntd
      cB cC hθ
  -- the residue points
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ι → k7 × k7, ψ = fun i => (Flat.resC (t * α + x i / (1 - x i)),
      Flat.resC (hessDet (t * α) (1 + t * β) (t * γ) (x i / (1 - x i)) (y i / (1 - y i)))) :=
    ⟨_, rfl⟩
  have hinjψ : Set.InjOn ψ (S : Set ι) := by
    intro i hi j hj hij
    have hi' := Finset.mem_coe.mp hi
    have hj' := Finset.mem_coe.mp hj
    rw [hψ] at hij
    obtain ⟨h1, h2⟩ := Prod.mk.inj hij
    obtain ⟨ex, ey⟩ := u_inj hm hea heb hed (hU i hi') (hU j hj') (hx i hi') (h1x i hi')
      (hy i hi') (h1y i hi') (h1x j hj') (h1y j hj') (E1 i hi') (E2 i hi') (E1 j hj')
      (E2 j hj') h1 h2
    exact hinj i hi' j hj' ex.symm ey.symm
  have hcard : (S.image ψ).card = S.card := Finset.card_image_of_injOn hinjψ
  rw [← hcard]
  refine fib_card (B := (B0 : ZMod 7)) (C := (C0 : ZMod 7)) (r := (r0 : ZMod 7)) (S.image ψ) ?_
    (e := [(ea' : ZMod 7), (eb' : ZMod 7), (ed' : ZMod 7), (eB' : ZMod 7), (eC' : ZMod 7)]) rfl
    ?_ ?_
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have h := (hU i hi).ueq
    rw [← Flat.resC_eq, ← Flat.resC_eq] at h
    rw [hψ]
    exact h
  · rcases hne with h | h | h | h | h
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩
  · intro hex p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hc2, hc4⟩ := exc_cs hB0 hC0 hex
    rw [hψ]
    exact ⟨u_rankC (Or.inl rfl) hc2 hw0 hw1 ca cb cd cBB cCC (hU i hi) (hU i hi).e2,
      u_rankC (Or.inr rfl) hc4 hw0 hw1 ca cb cd cBB cCC (hU i hi) (hU i hi).e4⟩

end NahmDR.Con24.UC
