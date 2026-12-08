import NahmDR.Rep14Sem
import NahmDR.Rep14Move
import NahmDR.Rep14C1
import NahmDR.Rep14C2
import NahmDR.Rep14Chk
import NahmDR.Thm221
import NahmDR.UCapFacts
import NahmDR.Graph7

/-!
# Row U1.repeated.int (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Propositions 14.11,
14.12, 14.15 and 14.16 at the 22 uncovered residues of the repeated-root stratum.

* `rf_census`: at a fibre of a representative, `Rep14.rep_card` bounds the number of
  embeddings by four (the census `rep_ok1`, `rep_ok2`).
* `finrank_le_four_rep_int`: for an integral scalar `r`, the words of moves `words22`
  (`transOK22`) take the facts `RFacts` of the fibre to a fibre of a representative
  (`rf_word`).
* `finrank_le_four_rep_pole`: for a non-integral scalar, `Ψ₁ = D³ r` with `Ψ₁` integral forces a
  small determinant at every place, so every place lies over the centre: at most `capZ ≤ 5`
  places, and five are excluded by the norms (`poleOK22`).
* `finrank_le_four_repeated22`: **the row**.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NahmDR.Rep14

open FPoly BPoly Elim14 Kap14 DU14 NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Asm22

/-! ## Centre points only -/

/-- **Only centre points**: at most `capZ` of them, all at the critical point, with the four norms
`±1`, are at most four (the test `cenChk`). -/
theorem cen_count {ι : Type*} [Fintype ι] {a0 b0 d0 : ZMod 7}
    (hcc : cenChk (Cap23.capZ a0 b0 d0) (Cap23.critX a0 b0 d0) (Cap23.critY a0 b0 d0) = true)
    (Xb Yb : ι → κ7)
    (hcen : ∀ i, Xb i = φκ (Cap23.critX a0 b0 d0) ∧ Yb i = φκ (Cap23.critY a0 b0 d0))
    (hcap : Fintype.card ι ≤ Cap23.capZ a0 b0 d0)
    (nX : ∏ i, Xb i = 1 ∨ ∏ i, Xb i = -1) (nX1 : ∏ i, (1 + Xb i) = 1 ∨ ∏ i, (1 + Xb i) = -1)
    (nY : ∏ i, Yb i = 1 ∨ ∏ i, Yb i = -1) (nY1 : ∏ i, (1 + Yb i) = 1 ∨ ∏ i, (1 + Yb i) = -1) :
    Fintype.card ι ≤ 4 := by
  have pw : ∀ (f : ι → κ7) (u : ZMod 7), (∀ i, f i = φκ u) →
      (∏ i, f i = 1 ∨ ∏ i, f i = -1) → pm1 (u ^ Fintype.card ι) = true := by
    intro f u hf hn
    apply pm1_of
    have e : ∏ i, f i = φκ u ^ Fintype.card ι := by
      rw [Finset.prod_congr rfl fun i _ => hf i, Finset.prod_const, Finset.card_univ]
    rw [map_pow, ← e]
    exact hn
  have c1 : ∀ i, Xb i = φκ (Cap23.critX a0 b0 d0) := fun i => (hcen i).1
  have c2 : ∀ i, 1 + Xb i = φκ (1 + Cap23.critX a0 b0 d0) := fun i => by
    rw [(hcen i).1, map_add, map_one]
  have c3 : ∀ i, Yb i = φκ (Cap23.critY a0 b0 d0) := fun i => (hcen i).2
  have c4 : ∀ i, 1 + Yb i = φκ (1 + Cap23.critY a0 b0 d0) := fun i => by
    rw [(hcen i).2, map_add, map_one]
  have p1 := pw Xb _ c1 nX
  have p2 := pw (fun i => 1 + Xb i) _ c2 nX1
  have p3 := pw Yb _ c3 nY
  have p4 := pw (fun i => 1 + Yb i) _ c4 nY1
  unfold cenChk at hcc
  have h := List.all_eq_true.mp hcc _
    (List.mem_range.mpr (by omega : Fintype.card ι < Cap23.capZ a0 b0 d0 + 1))
  simp only [p1, p2, p3, p4, Bool.and_self, Bool.not_true, Bool.or_false,
    decide_eq_true_eq] at h
  exact h

/-- Residues of products of norm `±1`. -/
theorem norms_rk {ι : Type*} [Fintype ι] (f : ι → κ7) (F : ι → C7) (h : ∀ i, RK (f i) (F i))
    (n : ∏ i, F i = 1 ∨ ∏ i, F i = -1) : ∏ i, f i = 1 ∨ ∏ i, f i = -1 := by
  have hh := Finset.prod_induction (s := (Finset.univ : Finset ι)) (fun i => (f i, F i))
    (fun p : κ7 × C7 => RK p.1 p.2) (fun p q hp hq => RK.mul hp hq) RK.one (fun i _ => h i)
  have r : RK (∏ i, f i) (∏ i, F i) := by
    simpa only [Prod.fst_prod, Prod.snd_prod] using hh
  rcases n with e | e
  · rw [e] at r
    exact Or.inl (Sec16.T163.rk_unique r RK.one)
  · rw [e] at r
    exact Or.inr (Sec16.T163.rk_unique r RK.one.neg)

/-! ## The places of a datum -/

section Places

variable {K : Type*} [Field K] [CharZero K]

/-- The four letters are units at every embedding when `X, 1 + X, Y, 1 + Y` are global units. -/
theorem units_of_gu {x y : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (σ : K →ₐ[ℚ] PadicAlgCl 7) :
    ‖Ncap.emb σ x‖ = 1 ∧ ‖Ncap.emb σ (1 - x)‖ = 1 ∧ ‖Ncap.emb σ y‖ = 1 ∧
      ‖Ncap.emb σ (1 - y)‖ = 1 := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have aX : ‖Ncap.emb σ (x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX σ
  have aX1 : ‖Ncap.emb σ (1 + x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX1 σ
  have aY : ‖Ncap.emb σ (y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY σ
  have aY1 : ‖Ncap.emb σ (1 + y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY1 σ
  have n1x : ‖Ncap.emb σ (1 - x)‖ = 1 := by
    have e : Ncap.emb σ (1 + x / (1 - x)) * Ncap.emb σ (1 - x) = 1 := by
      rw [← RingHom.map_mul (Ncap.emb σ), h1X1, RingHom.map_one (Ncap.emb σ)]
    have e2 := congrArg norm e
    rw [norm_mul, aX1, one_mul, norm_one] at e2
    exact e2
  have nx : ‖Ncap.emb σ x‖ = 1 := by
    have e : Ncap.emb σ (x / (1 - x)) * Ncap.emb σ (1 - x) = Ncap.emb σ x := by
      rw [← RingHom.map_mul (Ncap.emb σ), hXx]
    have e2 := congrArg norm e
    rw [norm_mul, aX, n1x, mul_one] at e2
    exact e2.symm
  have n1y : ‖Ncap.emb σ (1 - y)‖ = 1 := by
    have e : Ncap.emb σ (1 + y / (1 - y)) * Ncap.emb σ (1 - y) = 1 := by
      rw [← RingHom.map_mul (Ncap.emb σ), h1Y1, RingHom.map_one (Ncap.emb σ)]
    have e2 := congrArg norm e
    rw [norm_mul, aY1, one_mul, norm_one] at e2
    exact e2
  have ny : ‖Ncap.emb σ y‖ = 1 := by
    have e : Ncap.emb σ (y / (1 - y)) * Ncap.emb σ (1 - y) = Ncap.emb σ y := by
      rw [← RingHom.map_mul (Ncap.emb σ), hYy]
    have e2 := congrArg norm e
    rw [norm_mul, aY, n1y, mul_one] at e2
    exact e2.symm
  exact ⟨nx, n1x, ny, n1y⟩

/-- The norm of `1 + z` for a global unit `1 + z`. -/
theorem prod_one_add [FiniteDimensional ℚ K] {z : K} (g : Thm221.IsGlobalUnit (1 + z)) :
    ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + Ncap.emb σ z) = 1 ∨
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + Ncap.emb σ z) = -1 := by
  have h := Thm221.unit_prod_emb g
  have ec : ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, Ncap.emb σ (1 + z) =
      ∏ σ : K →ₐ[ℚ] PadicAlgCl 7, (1 + Ncap.emb σ z) :=
    Finset.prod_congr rfl fun σ _ => by rw [map_add (Ncap.emb σ), map_one (Ncap.emb σ)]
  rw [ec] at h
  exact h

/-- The places of a datum: the parameters in `ℂ₇` and the facts `PtFacts` at every embedding. -/
theorem places_of [FiniteDimensional ℚ K] {m : ℕ} {α β δ : ℤ} (aq bq dq Bq Cq rq : ℚ)
    (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ) {x y : K} (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y))) :
    (aq : C7) * m = α ∧ (bq : C7) * m = β ∧ (dq : C7) * m = δ ∧
      ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7)
        (rq : C7) m α β δ (Ncap.emb σ x) (Ncap.emb σ y) (Ncap.emb σ (x / (1 - x)))
        (Ncap.emb σ (y / (1 - y))) := by
  refine ⟨?_, ?_, ?_, fun σ => Thm221.pt_of aq bq dq Bq Cq rq hx1 hy1 E1 E2 hDK hl1 hl σ
    (units_of_gu hx1 hy1 gX gX1 gY gY1 σ)⟩
  · have h := congrArg (fun q : ℚ => (q : C7)) haq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  · have h := congrArg (fun q : ℚ => (q : C7)) hbq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  · have h := congrArg (fun q : ℚ => (q : C7)) hdq
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h

/-- The places of `RFacts`. -/
theorem rfacts_places [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K}
    {va vb vd vB vC vr : ZMod 7} (F : RFacts a b d B C r x y va vb vd vB vC vr) :
    ∃ (m : ℕ) (α β δ : ℤ), Nat.Coprime 7 m ∧ (a : C7) * m = α ∧ (b : C7) * m = β ∧
      (d : C7) * m = δ ∧
      ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, Asm22.PtFacts (a : C7) (b : C7) (d : C7) (B : C7) (C : C7)
        (r : C7) m α β δ (Ncap.emb σ x) (Ncap.emb σ y) (Ncap.emb σ (x / (1 - x)))
        (Ncap.emb σ (y / (1 - y))) := by
  obtain ⟨m, α, β, δ, hm, ha, hb, hd, E1, E2⟩ := F.nahm
  obtain ⟨haC, hbC, hdC, hpt⟩ := places_of a b d B C r ha hb hd F.hx1 F.hy1 E1 E2 F.hD0 F.hl1
    F.hl F.gX F.gX1 F.gY F.gY1
  exact ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt⟩

/-! ## The representatives -/

/-- **The bound at a fibre of a representative** with digits `a₀, b₀, d₀`. -/
theorem rf_at [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K} {a0 b0 d0 : ℕ}
    {vB vC vr : ZMod 7}
    (F : RFacts a b d B C r x y (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) vB vC vr)
    (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (hrep : repOK (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hcap : Cap23.capChk a0 b0 d0 = true)
    (hcrit : Cap23.hasCritZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
    (hbz : (b0 : ZMod 7) ≠ 0) : Module.finrank ℚ K ≤ 4 := by
  classical
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt⟩ := rfacts_places F
  have e4 := ZMod.natCast_zmod_val vB
  have e5 := ZMod.natCast_zmod_val vC
  have e6 := ZMod.natCast_zmod_val vr
  have hcard := rep_card (ι := K →ₐ[ℚ] PadicAlgCl 7) hm haC hbC hdC ha0 hb0 hd0
    (ZMod.val_lt vB) (ZMod.val_lt vC) (ZMod.val_lt vr)
    (Sec16.T163.rk_close F.ra a0 rfl) (Sec16.T163.rk_close F.rb b0 rfl)
    (Sec16.T163.rk_close F.rd d0 rfl) (Sec16.T163.rk_close F.rB _ e4.symm)
    (Sec16.T163.rk_close F.rC _ e5.symm) (Sec16.T163.rk_close F.rr _ e6.symm)
    hrep hcap hcrit hbz (fun σ => Ncap.emb σ x) (fun σ => Ncap.emb σ y)
    (fun σ => Ncap.emb σ (x / (1 - x))) (fun σ => Ncap.emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => Branch7.embedding_ext F.hgen hx hy) (Thm221.unit_prod_emb F.gX)
    (prod_one_add F.gX1) (Thm221.unit_prod_emb F.gY) (prod_one_add F.gY1)
  rwa [Branch7.card_embeddings] at hcard

/-- **The census bound under `RFacts`** at a fibre of one of the two representatives. -/
theorem rf_census [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K} {v : Sec16.R6}
    (F : RF a b d B C r x y v) (hrep : (v.1, v.2.1, v.2.2.1) ∈ reps2) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨va, vb, vd, vB, vC, vr⟩ := v
  simp only [reps2, List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false,
    Prod.mk.injEq] at hrep
  rcases hrep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have F' : RFacts a b d B C r x y ((1 : ℕ) : ZMod 7) ((3 : ℕ) : ZMod 7) ((5 : ℕ) : ZMod 7)
        vB vC vr := by
      simp only [Nat.cast_ofNat, Nat.cast_one]
      exact F
    have hp : (Cap23.capChk 1 3 5 && Cap23.hasCritZ ((1 : ℕ) : ZMod 7) ((3 : ℕ) : ZMod 7)
        ((5 : ℕ) : ZMod 7) && cenChk (Cap23.capZ ((1 : ℕ) : ZMod 7) ((3 : ℕ) : ZMod 7)
          ((5 : ℕ) : ZMod 7)) (Cap23.critX ((1 : ℕ) : ZMod 7) ((3 : ℕ) : ZMod 7) ((5 : ℕ) : ZMod 7))
          (Cap23.critY ((1 : ℕ) : ZMod 7) ((3 : ℕ) : ZMod 7) ((5 : ℕ) : ZMod 7))) = true :=
      List.all_eq_true.mp poleOK22_ok (1, 3, 5) (by decide)
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨hcap, hcrit⟩, -⟩ := hp
    refine rf_at F' (by norm_num) (by norm_num) (by norm_num) ?_ hcap hcrit (by decide)
    simp only [Nat.cast_ofNat, Nat.cast_one]
    exact rep_ok1
  · have F' : RFacts a b d B C r x y ((4 : ℕ) : ZMod 7) ((6 : ℕ) : ZMod 7) ((4 : ℕ) : ZMod 7)
        vB vC vr := by
      simp only [Nat.cast_ofNat]
      exact F
    have hp : (Cap23.capChk 4 6 4 && Cap23.hasCritZ ((4 : ℕ) : ZMod 7) ((6 : ℕ) : ZMod 7)
        ((4 : ℕ) : ZMod 7) && cenChk (Cap23.capZ ((4 : ℕ) : ZMod 7) ((6 : ℕ) : ZMod 7)
          ((4 : ℕ) : ZMod 7)) (Cap23.critX ((4 : ℕ) : ZMod 7) ((6 : ℕ) : ZMod 7) ((4 : ℕ) : ZMod 7))
          (Cap23.critY ((4 : ℕ) : ZMod 7) ((6 : ℕ) : ZMod 7) ((4 : ℕ) : ZMod 7))) = true :=
      List.all_eq_true.mp poleOK22_ok (4, 6, 4) (by decide)
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨hcap, hcrit⟩, -⟩ := hp
    refine rf_at F' (by norm_num) (by norm_num) (by norm_num) ?_ hcap hcrit (by decide)
    simp only [Nat.cast_ofNat]
    exact rep_ok2

end Places

/-! ## The residues -/

theorem rep22_of {a0 b0 d0 : ℕ} (ha : a0 < 7) (hb : b0 < 7) (hd : d0 < 7)
    (hv : (a0, b0, d0) ∉ Graph7.coveredList ∧ Graph7.repeatedStratum (a0, b0, d0)) :
    (a0, b0, d0) ∈ rep22 := by
  have hmem : (a0, b0, d0) ∈ Graph7.allV.filter
      (fun v => decide (v ∉ Graph7.coveredList ∧ Graph7.repeatedStratum v)) :=
    List.mem_filter.mpr ⟨Graph7.mem_allV ⟨ha, hb, hd⟩, decide_eq_true hv⟩
  exact of_decide_eq_true (List.all_eq_true.mp rep22_cover _ hmem)

theorem rep22_b : ∀ t ∈ rep22, (t.2.1 : ZMod 7) ≠ 0 := by
  decide

/-! ## The row -/

section Row

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 2000000 in
/-- **Row U1.repeated.int, integral scalar.** -/
theorem finrank_le_four_rep_int {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (h22 : (a0, b0, d0) ∈ rep22)
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) (hr : ‖(rq : C7)‖ ≤ 1) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y))) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨B0, hB0, cB⟩ := UCap.exists_res hB
  obtain ⟨C0, hC0, cC⟩ := UCap.exists_res hC
  obtain ⟨r0, hr0, cr⟩ := UCap.exists_res hr
  have F : RFacts aq bq dq Bq Cq rq x y (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) (B0 : ZMod 7)
      (C0 : ZMod 7) (r0 : ZMod 7) :=
    { nahm := ⟨m, α, β, δ, hm, haq, hbq, hdq, E1, E2⟩
      hgen := hgen
      hx0 := fun h => gX.1 (by rw [h, zero_div])
      hy0 := fun h => gY.1 (by rw [h, zero_div])
      hx1 := hx1
      hy1 := hy1
      hD0 := hDK
      hl1 := hl1
      hl := hl
      gX := gX
      gX1 := gX1
      gY := gY
      gY1 := gY1
      ra := RK.digit ca
      rb := RK.digit cb
      rd := RK.digit cd
      rB := RK.digit cB
      rC := RK.digit cC
      rr := RK.digit cr }
  -- the transport to a representative
  have ht : transOK22 = true := transOK22_ok
  simp only [transOK22, List.all_eq_true, List.mem_range] at ht
  have h := ht (a0, b0, d0) h22 B0 hB0 C0 hC0 r0 hr0
  split at h
  · rename_i v' hw
    simp only [decide_eq_true_eq] at h
    obtain ⟨a', b', d', B', C', r', x', y', F'⟩ := rf_word _ _ _ hw aq bq dq Bq Cq rq x y F
    exact rf_census F' h
  · exact absurd h Bool.false_ne_true

set_option maxHeartbeats 2000000 in
/-- **Row U1.repeated.int, scalar pole** (Proposition 14.11(b)): every place lies over the
centre. -/
theorem finrank_le_four_rep_pole {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (h22 : (a0, b0, d0) ∈ rep22)
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) (hr : 1 < ‖(rq : C7)‖) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y))) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  obtain ⟨haC, hbC, hdC, hpt⟩ := places_of aq bq dq Bq Cq rq haq hbq hdq hx1 hy1 E1 E2 hDK hl1 hl
    gX gX1 gY gY1
  -- the centre of the residue
  have hp : (Cap23.capChk a0 b0 d0 && Cap23.hasCritZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) &&
      cenChk (Cap23.capZ (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))
        (Cap23.critX (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))
        (Cap23.critY (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7))) = true :=
    List.all_eq_true.mp poleOK22_ok _ h22
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨hcap, hcrit⟩, hcc⟩ := hp
  have hbz : (b0 : ZMod 7) ≠ 0 := rep22_b _ h22
  -- every place has a small determinant: `Ψ₁ = D³ r` with `Ψ₁` integral
  have ia := (RK.digit ca).norm_le
  have ib := (RK.digit cb).norm_le
  have id := (RK.digit cd).norm_le
  have hcenD : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖hessDet (aq : C7) (bq : C7) (dq : C7)
      (Ncap.emb σ (x / (1 - x))) (Ncap.emb σ (y / (1 - y)))‖ ≠ 1 := by
    intro σ hD1
    have P := hpt σ
    obtain ⟨iR, -, -⟩ := Int14.int_vals ia ib id hB hC P.uX.le P.uY.le
    have e := (Psi_one P.h1).symm.trans (Div14.psi_one _ _ _ _ _ _ _ P.hD0)
    have h := congrArg norm e
    rw [norm_mul, norm_pow, hD1, one_pow, one_mul] at h
    rw [← h] at iR
    linarith
  have hres := fun σ => cen_res ca cb cd hB hC hbz hcap (hpt σ) (hcenD σ)
  have hcard := cen_card hm haC hbC hdC ca cb cd hbz hcap hcrit (fun σ => Ncap.emb σ x)
    (fun σ => Ncap.emb σ y) (fun σ => Ncap.emb σ (x / (1 - x))) (fun σ => Ncap.emb σ (y / (1 - y)))
    hpt (fun σ τ hx hy => Branch7.embedding_ext hgen hx hy) Finset.univ (fun σ _ => hres σ)
  rw [Finset.card_univ] at hcard
  -- the norms
  have nXb := norms_rk (fun σ => res (Ncap.emb σ (x / (1 - x)))) _
    (fun σ => RK_res (hpt σ).uX.le) (Thm221.unit_prod_emb gX)
  have nX1b := norms_rk (fun σ => 1 + res (Ncap.emb σ (x / (1 - x))))
    (fun σ => 1 + Ncap.emb σ (x / (1 - x))) (fun σ => RK.one.add (RK_res (hpt σ).uX.le))
    (prod_one_add gX1)
  have nYb := norms_rk (fun σ => res (Ncap.emb σ (y / (1 - y)))) _
    (fun σ => RK_res (hpt σ).uY.le) (Thm221.unit_prod_emb gY)
  have nY1b := norms_rk (fun σ => 1 + res (Ncap.emb σ (y / (1 - y))))
    (fun σ => 1 + Ncap.emb σ (y / (1 - y))) (fun σ => RK.one.add (RK_res (hpt σ).uY.le))
    (prod_one_add gY1)
  have h4 := cen_count hcc (fun σ => res (Ncap.emb σ (x / (1 - x))))
    (fun σ => res (Ncap.emb σ (y / (1 - y))))
    (fun σ => ⟨Sec16.T163.rk_unique (RK_res (hpt σ).uX.le) (hres σ).1,
      Sec16.T163.rk_unique (RK_res (hpt σ).uY.le) (hres σ).2⟩) hcard nXb nX1b nYb nY1b
  rwa [Branch7.card_embeddings] at h4

/-- **Row U1.repeated.int.** Let `K = ℚ(x, y)`, where `(x, y)` satisfies the Nahm equations
`(1 - x)^m = x^α y^β`, `(1 - y)^m = x^β y^δ` of the matrix `(a b; b d) = (α/m, β/m; β/m, δ/m)`,
with `m` prime to `7`, whose residue `(a₀, b₀, d₀)` modulo `7` is one of the 22 uncovered
residues of the repeated-root stratum. Assume that the shifts `B, C` are `7`-integral, that
`X = x/(1 - x)`, `1 + X`, `Y = y/(1 - y)`, `1 + Y` are global units, that `D ≠ 0`, that
`λ₁ = r` is rational and that `λ₂ = λ₃ = λ₄ = λ₅ = 0`. Then `[K : ℚ] ≤ 4`. -/
theorem finrank_le_four_repeated22 (ρ : K →+* ℝ) {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hv : (a0, b0, d0) ∉ Graph7.coveredList ∧ Graph7.repeatedStratum (a0, b0, d0))
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ α * y ^ β) (E2 : (1 - y) ^ m = x ^ β * y ^ δ)
    (hDK : hessDet (aq : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam (aq : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y))) :
    Module.finrank ℚ K ≤ 4 := by
  have h22 := rep22_of ha0 hb0 hd0 hv
  rcases le_or_gt ‖(rq : C7)‖ 1 with h | h
  · exact finrank_le_four_rep_int hm aq bq dq Bq Cq rq haq hbq hdq ca cb cd h22 hB hC h hgen hx1
      hy1 E1 E2 hDK hl1 hl gX gX1 gY gY1
  · exact finrank_le_four_rep_pole hm aq bq dq Bq Cq rq haq hbq hdq ca cb cd h22 hB hC h hgen
      hx1 hy1 E1 E2 hDK hl1 hl gX gX1 gY gY1

end Row

end NahmDR.Rep14
