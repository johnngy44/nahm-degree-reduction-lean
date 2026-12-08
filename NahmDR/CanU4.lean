import NahmDR.CanU1
import NahmDR.CanU2
import NahmDR.CanU3
import NahmDR.Thm221

/-!
# Canonical shift poles at the 39 simple residues (Sections 11.17–11.19)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 11.18 and
11.19 ("Assembly at simple rows"): for the canonical matrix `(1, b; b, d)` with a simple residue
(`CanU2.simpleC`), a rational shift pole, `λ₁ = r`, `λ₂ = … = λ₅ = 0` and the four letters local
units at every embedding, `[K : ℚ] ≤ 4`.

The places over `7` are the embeddings. A place with `D` small is soft (`bu ≡ hv`): a nonsoft
one is excluded by `CanU.nonsoft_none`, whose hypothesis `q(h) ≡ 0 → q'(h) ≢ 0` holds by the
certificate of the residue (`CanU.dq_unit`). The soft places have the same residues of `X` and
`Y`, so they lie in one residue disc of the Nahm system, where there are at most three of them
(`Soft22.soft_core`: two if `q(h)` is a unit, three if `q(h)` is small and `q'(h)` a unit). At
most one place has `D` a unit (`CanU.ucountC`, Proposition 11.4). So at most `3 + 1` places.

* `core_le_fourC`: the count, over `ℂ₇`;
* `simple_finrank`: the theorem over `K = ℚ(x, y)`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.Wt22 NahmDR.Deep22 NahmDR.Iface22 NahmDR.Bdry22 NahmDR.Res22
  NahmDR.Asm22 NahmDR.BP

open NahmDR.Cubic22 (qcub dqcub)

namespace NahmDR.CanU

set_option maxHeartbeats 4000000 in
/-- **At most four places** at a simple canonical residue: the places are indexed by `ι`,
different places have different points, at most one place has a unit determinant. -/
theorem core_le_fourC {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r θ : C7} {βr : ℝ} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    {b0 d0 u0 v0 N : ℕ} {Ac Bc : List ℕ}
    (hc : fadd (fmul Ac (qL b0 d0)) (fmul Bc (dqL b0 d0)) = fpowL (FL b0 d0) N)
    (ca : ‖a - ((1 : ℕ) : C7)‖ < 1) (cb : ‖b - (b0 : C7)‖ < 1) (cd : ‖d - (d0 : C7)‖ < 1)
    (ub : ‖b‖ = 1) (cu : ‖θ * B - (u0 : C7)‖ < 1) (cv : ‖θ * C - (v0 : C7)‖ < 1)
    (hβ : 7 ≤ βr) (hθ : ‖θ‖ * βr = 1) (hB : ‖B‖ ≤ βr) (hC : ‖C‖ ≤ βr)
    (hprim : ‖θ * B‖ = 1 ∨ ‖θ * C‖ = 1) (xc yc Xc Yc : ι → C7)
    (hpt : ∀ i, PtFacts a b d B C r m α β δ (xc i) (yc i) (Xc i) (Yc i))
    (hinj : ∀ i j, xc i = xc j → yc i = yc j → i = j)
    (hunit : ∀ i j, ‖hessDet a b d (Xc i) (Yc i)‖ = 1 → ‖hessDet a b d (Xc j) (Yc j)‖ = 1 →
      i = j) : Fintype.card ι ≤ 4 := by
  classical
  have ia : ‖a‖ ≤ 1 := int_of_cong ca
  have ib : ‖b‖ ≤ 1 := le_of_eq ub
  have id : ‖d‖ ≤ 1 := int_of_cong cd
  have iu : ‖θ * B‖ ≤ 1 := int_of_cong cu
  have iv : ‖θ * C‖ ≤ 1 := int_of_cong cv
  -- the elements of the unit disc
  obtain ⟨aO, eaO⟩ : ∃ aO : O7, (aO : C7) = a := ⟨oc a ia, rfl⟩
  obtain ⟨bO, ebO⟩ : ∃ bO : O7, (bO : C7) = b := ⟨oc b ib, rfl⟩
  obtain ⟨dO, edO⟩ : ∃ dO : O7, (dO : C7) = d := ⟨oc d id, rfl⟩
  obtain ⟨uO, euO⟩ : ∃ uO : O7, (uO : C7) = θ * B := ⟨oc (θ * B) iu, rfl⟩
  obtain ⟨vO, evO⟩ : ∃ vO : O7, (vO : C7) = θ * C := ⟨oc (θ * C) iv, rfl⟩
  obtain ⟨XO, eXO⟩ : ∃ XO : ι → O7, ∀ i, (XO i : C7) = Xc i :=
    ⟨fun i => oc (Xc i) (le_of_eq (hpt i).uX), fun i => rfl⟩
  obtain ⟨YO, eYO⟩ : ∃ YO : ι → O7, ∀ i, (YO i : C7) = Yc i :=
    ⟨fun i => oc (Yc i) (le_of_eq (hpt i).uY), fun i => rfl⟩
  have rb0 : res bO ≠ 0 := res_ne_zero.mpr (by rw [ebO]; exact ub)
  have hβ1 : ‖(β : C7)‖ = 1 := by
    rw [← hb, norm_mul, ub, C7.norm_natCast_eq_one hm, one_mul]
  -- the residue of `h = a + X`
  obtain ⟨hbar, ehb⟩ : ∃ hbar : ι → k7, ∀ i, hbar i = res aO + res (XO i) :=
    ⟨fun i => res aO + res (XO i), fun i => rfl⟩
  have iD : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≤ 1 := by
    intro i
    unfold hessDet
    exact Cubic22.i_sub (Cubic22.i_mul (Cubic22.i_add ia (le_of_eq (hpt i).uX))
      (Cubic22.i_add id (le_of_eq (hpt i).uY))) (Cubic22.i_pow ib 2)
  -- a place with a small determinant
  have keyD : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 →
      ‖hessDet a b d (Xc i) (Yc i)‖ < 1 ∧ hbar i * (res dO + res (YO i)) = res bO ^ 2 := by
    intro i hi
    have sD : ‖hessDet a b d (Xc i) (Yc i)‖ < 1 := lt_of_le_of_ne (iD i) hi
    refine ⟨sD, ?_⟩
    rw [ehb i]
    exact t_hess eaO ebO edO (eXO i) (eYO i) sD
  have softC : ∀ i, ∃ z : O7, (z : C7) = b * (θ * B) - (a + Xc i) * (θ * C) ∧
      res z = res bO * res uO - hbar i * res vO := by
    intro i
    obtain ⟨z, hz1, hz2⟩ := t_soft ebO euO evO eaO (eXO i)
    exact ⟨z, hz1, by rw [hz2, ehb i]⟩
  -- every place with a small determinant is soft
  have hall : ∀ i, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 →
      res bO * res uO = hbar i * res vO := by
    intro i hi
    by_contra hns
    obtain ⟨sD, -⟩ := keyD i hi
    obtain ⟨z, hz1, hz2⟩ := softC i
    have hS : ‖b * (θ * B) - (a + Xc i) * (θ * C)‖ = 1 := by
      rw [← hz1]
      apply res_ne_zero.mp
      rw [hz2]
      exact sub_ne_zero.mpr hns
    have uh : ‖a + Xc i‖ = 1 := unit_h ia ub id (le_of_eq (hpt i).uX) (le_of_eq (hpt i).uY) sD
    have hh : a + Xc i ≠ 0 := ne_of_unit uh
    have hreg : ‖qof a b d (Xc i) (Yc i)‖ < 1 →
        ‖dqW b (a + Xc i) (Xc i) (Y0of a b d (Xc i) (Yc i))‖ = 1 := by
      intro hq
      rw [qof_eq hh] at hq
      rw [dq_eq hh]
      exact dq_unit hc ca cb cd (hpt i).uX (hpt i).uX1 (hpt i).uY (hpt i).uY1 sD hq
    exact nonsoft_none ia ub id uh (hpt i).uX (hpt i).uX1 (le_of_eq (hpt i).uY) (hpt i).hD0 sD
      hβ hθ hB hC hS hreg (fun j hj => Psi_zero ((hpt i).hl j (mem234 hj)))
  -- the soft places have the same residues
  have vne : ∀ i, res bO * res uO = hbar i * res vO → res vO ≠ 0 := by
    intro i hi hv0
    rw [hv0, mul_zero] at hi
    have hu0 : res uO = 0 := by
      rcases mul_eq_zero.mp hi with h | h
      · exact absurd h rb0
      · exact h
    rcases hprim with h | h
    · have hu1 : ‖(uO : C7)‖ = 1 := by
        rw [euO]
        exact h
      exact res_ne_zero.mpr hu1 hu0
    · have hv1 : ‖(vO : C7)‖ = 1 := by
        rw [evO]
        exact h
      exact res_ne_zero.mpr hv1 hv0
  have softEq : ∀ i j, res bO * res uO = hbar i * res vO →
      res bO * res uO = hbar j * res vO → hbar i = hbar j := by
    intro i j hi hj
    have e : (hbar i - hbar j) * res vO = 0 := by linear_combination hj - hi
    rcases mul_eq_zero.mp e with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (vne i hi)
  have congX : ∀ i j, hbar i = hbar j → ‖Xc i - Xc j‖ < 1 := by
    intro i j e
    have e1 : res (XO i) = res (XO j) := by
      rw [ehb i, ehb j] at e
      exact add_left_cancel e
    have e2 := res_eq.mp e1
    rw [eXO i, eXO j] at e2
    exact e2
  -- at most three soft places
  have softCount : ∀ j, ‖hessDet a b d (Xc j) (Yc j)‖ ≠ 1 → ∀ S : Finset ι,
      (∀ i ∈ S, ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1) → j ∈ S → S.card ≤ 3 := by
    intro j hj S hS hjS
    obtain ⟨sDj, hessj⟩ := keyD j hj
    have hsj := hall j hj
    have hbj : hbar j ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hessj
      have e0 : res bO * res bO = 0 := by
        rw [← pow_two]
        exact hessj.symm
      rcases mul_eq_zero.mp e0 with h | h
      · exact rb0 h
      · exact rb0 h
    -- the points
    obtain ⟨P, hPdef⟩ : ∃ P : Finset (C7 × C7), P = S.image fun i => (xc i, yc i) := ⟨_, rfl⟩
    have cardP : P.card = S.card := by
      rw [hPdef]
      exact Finset.card_image_of_injOn fun i _ i' _ e =>
        hinj i i' (congrArg Prod.fst e) (congrArg Prod.snd e)
    have hp0 : (xc j, yc j) ∈ P := by
      rw [hPdef]
      exact Finset.mem_image.mpr ⟨j, hjS, rfl⟩
    have hP : ∀ p ∈ P, ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
        (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
        ‖p.1 - xc j‖ < 1 ∧ ‖p.2 - yc j‖ < 1 := by
      intro p hp
      rw [hPdef] at hp
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hp
      have hDi := hS i hiS
      obtain ⟨sDi, hessi⟩ := keyD i hDi
      have eh : hbar i = hbar j := softEq i j (hall i hDi) hsj
      have cX : ‖Xc i - Xc j‖ < 1 := congX i j eh
      have cY : ‖Yc i - Yc j‖ < 1 := by
        rw [eh] at hessi
        have e : hbar j * (res (YO i) - res (YO j)) = 0 := by linear_combination hessi - hessj
        have e1 : res (YO i) = res (YO j) := by
          rcases mul_eq_zero.mp e with h | h
          · exact absurd h hbj
          · exact sub_eq_zero.mp h
        have e2 := res_eq.mp e1
        rw [eYO i, eYO j] at e2
        exact e2
      exact ⟨(hpt i).ux, (hpt i).u1x, (hpt i).uy, (hpt i).u1y, (hpt i).E1, (hpt i).E2,
        x_cong (hpt i).hXx (hpt j).hXx (hpt i).uX1 (hpt j).uX1 cX,
        x_cong (hpt i).hYy (hpt j).hYy (hpt i).uY1 (hpt j).uY1 cY⟩
    have sc := Soft22.soft_core hm hβ1 ha hb hd P (xc j) (yc j) hp0 hP (hpt j).hXx (hpt j).hYy
      sDj
    have ihj : ‖a + Xc j‖ ≤ 1 := Cubic22.i_add ia (le_of_eq (hpt j).uX)
    have iq : ‖qcub a b d (a + Xc j)‖ ≤ 1 := (Cubic22.norm_qcub ia ib id ihj).1
    rw [← cardP]
    rcases lt_or_eq_of_le iq with hlt | heq
    · exact sc.2 (dq_unit hc ca cb cd (hpt j).uX (hpt j).uX1 (hpt j).uY (hpt j).uY1 sDj hlt) hlt
    · exact le_trans (sc.1 heq) (by norm_num)
  -- the count
  obtain ⟨U, hUdef⟩ : ∃ U : Finset ι, ∀ i, i ∈ U ↔ ‖hessDet a b d (Xc i) (Yc i)‖ = 1 :=
    ⟨Finset.univ.filter fun i => ‖hessDet a b d (Xc i) (Yc i)‖ = 1, fun i => by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ι, ∀ i, i ∈ S ↔ ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1 :=
    ⟨Finset.univ.filter fun i => ‖hessDet a b d (Xc i) (Yc i)‖ ≠ 1, fun i => by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩⟩
  have hU1 : U.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
    hunit i j ((hUdef i).mp hi) ((hUdef j).mp hj)
  have hS3 : S.card ≤ 3 := by
    rcases S.eq_empty_or_nonempty with h | ⟨j, hj⟩
    · rw [h, Finset.card_empty]
      norm_num
    · exact softCount j ((hSdef j).mp hj) S (fun i hi => (hSdef i).mp hi) hj
  have hcard : Fintype.card ι ≤ U.card + S.card := by
    have hsub : (Finset.univ : Finset ι) ⊆ U ∪ S := by
      intro i _
      by_cases h : ‖hessDet a b d (Xc i) (Yc i)‖ = 1
      · exact Finset.mem_union_left _ ((hUdef i).mpr h)
      · exact Finset.mem_union_right _ ((hSdef i).mpr h)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ] at h1
    exact le_trans h1 (Finset.card_union_le U S)
  omega

/-! ## Over `K = ℚ(x, y)` -/

/-- The check behind `simpleC_ne`. -/
def simpleCneOK : Bool :=
  (List.range 7).all fun b => (List.range 7).all fun d =>
    decide (simpleC b d = true → b ≠ 0 ∧ ¬(b = 6 ∧ d = 1))

theorem simpleCneOK_ok : simpleCneOK = true := by native_decide

/-- A simple residue is not `b ≡ 0` and not the zero-cubic residue `(b, d) ≡ (-1, 1)`. -/
theorem simpleC_ne : ∀ b < 7, ∀ d < 7, simpleC b d = true → b ≠ 0 ∧ ¬(b = 6 ∧ d = 1) := by
  intro b hb d hd
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp simpleCneOK_ok b
    (List.mem_range.mpr hb)) d (List.mem_range.mpr hd))

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 2000000 in
/-- **Theorem 11.8(ii) at the 39 simple residues, with a shift pole** (row `E1b.u.pole`, simple
part). `K = ℚ(x, y)`, `(x, y)` a point of the Nahm equations of the canonical matrix
`(1, b; b, d) = (m/m, β/m; β/m, δ/m)` (`m` prime to `7`), `b ≡ b₀`, `d ≡ d₀` with
`(b₀, d₀)` simple, the shifts with a pole at `7`, `D ≠ 0`, `λ₁ = r`, `λ₂ = … = λ₅ = 0`, the letters
`x, 1 - x, y, 1 - y` units at every embedding into `ℚ̄₇` (Proposition 11.1), and at a real
embedding `0 < x < 1`, `y < 1`; `b ≠ -1` (`h ≠ 1`) and `x + y = 1 → d - b² ≠ -1`. Then
`[K : ℚ] ≤ 4`. -/
theorem simple_finrank {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m) (bq dq Bq Cq rq : ℚ)
    (hea : (1 : ℚ) * m = ea) (heb : bq * m = eb) (hed : dq * m = ed) {b0 d0 : ℕ}
    (hb0 : b0 < 7) (hd0 : d0 < 7) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (hsimp : simpleC b0 d0 = true)
    (hpole : 7 ≤ max ‖(Bq : C7)‖ ‖(Cq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hDK : hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧
      ‖emb σ (1 - y)‖ = 1)
    (ρ : K →+* ℝ) (hρx : 0 < ρ x ∧ ρ x < 1) (hρy : ρ y < 1) (hbm1 : bq ≠ -1)
    (hprod : x + y = 1 → dq - bq ^ 2 ≠ -1) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  obtain ⟨hb0z, hR3⟩ := simpleC_ne b0 hb0 d0 hd0 hsimp
  obtain ⟨N, Ac, Bc, hc⟩ := cert_of_simple hsimp
  have haC : ((1 : ℚ) : C7) * m = ea := by
    have h := congrArg (fun q : ℚ => (q : C7)) hea
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hbC : (bq : C7) * m = eb := by
    have h := congrArg (fun q : ℚ => (q : C7)) heb
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hdC : (dq : C7) * m = ed := by
    have h := congrArg (fun q : ℚ => (q : C7)) hed
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have ca : ‖((1 : ℚ) : C7) - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Rat.cast_one, Nat.cast_one, sub_self, norm_zero]
    exact zero_lt_one
  have hcop : Nat.Coprime 7 b0 :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr fun hd =>
      hb0z (Nat.eq_zero_of_dvd_of_lt hd hb0)
  have ub : ‖(bq : C7)‖ = 1 := unit_of_cong (C7.norm_natCast_eq_one hcop) cb
  -- the scale of the shift
  obtain ⟨θ, βr, u0, v0, hβ, hθ, hB, hC, cu, cv, hprim⟩ :=
    Thm221.shift_scale (Lemma223.isRat_rat Bq) (Lemma223.isRat_rat Cq) hpole
  -- the places
  have hpt : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      PtFacts ((1 : ℚ) : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m ea eb ed
        (emb σ x) (emb σ y) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) :=
    fun σ => Thm221.pt_of 1 bq dq Bq Cq rq hx1 hy1 E1 E2 hDK hl1 hl σ (hU σ)
  have sD : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      emb σ (hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y))) =
        hessDet ((1 : ℚ) : C7) (bq : C7) (dq : C7) (emb σ (x / (1 - x)))
          (emb σ (y / (1 - y))) := by
    intro σ
    rw [map_hessDet (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ)]
  -- Proposition 11.4: at most one place with a unit determinant
  have hle := ucountC hm bq dq Bq Cq rq hea heb hed hb0 hd0 cb cd hb0z hR3 hpole hgen hx0 hy0
    hx1 hy1 E1 E2 hDK hl1 hl ρ hρx hρy hbm1 hprod
  rw [Finset.card_le_one] at hle
  have hunit : ∀ σ τ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖hessDet ((1 : ℚ) : C7) (bq : C7) (dq : C7) (emb σ (x / (1 - x)))
        (emb σ (y / (1 - y)))‖ = 1 →
      ‖hessDet ((1 : ℚ) : C7) (bq : C7) (dq : C7) (emb τ (x / (1 - x)))
        (emb τ (y / (1 - y)))‖ = 1 → σ = τ := by
    intro σ τ hσ hτ
    obtain ⟨a1, a2, a3, a4⟩ := hU σ
    obtain ⟨b1, b2, b3, b4⟩ := hU τ
    have dσ : ‖emb σ (hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ =
        1 := by
      rw [sD σ]
      exact hσ
    have dτ : ‖emb τ (hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)))‖ =
        1 := by
      rw [sD τ]
      exact hτ
    exact hle σ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, a1, a2, a3, a4, dσ⟩) τ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, b1, b2, b3, b4, dτ⟩)
  have hcard := card_embeddings (K := K)
  rw [← hcard]
  exact core_le_fourC hm haC hbC hdC hc ca cb cd ub cu cv hβ hθ hB hC hprim
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ x) (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ y)
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ (x / (1 - x)))
    (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => embedding_ext hgen hx hy) hunit

end NahmDR.CanU
