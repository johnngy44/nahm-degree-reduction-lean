import NahmDR.BZSem
import NahmDR.BZHalf
import NahmDR.BZC1
import NahmDR.BZC2
import NahmDR.BZC3
import NahmDR.BZC4
import NahmDR.BZChk
import NahmDR.Rep14
import NahmDR.NInt

/-!
# Row U1.bzero.int (Section 12)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 12 (finite
zero-coupling residue fibres): the matrix `(a b; b d)` has `b ≡ 0` modulo `7`, any residues
`(a₀, d₀)` of `(a, d)`, the shifts `B, C` are `7`-integral, `X, 1 + X, Y, 1 + Y` are global
units, `λ₁ = r` is rational and `λ₂ = … = λ₅ = 0`.

* A place with a small determinant lies over the rank-zero centre `(X, Y) ≡ (-a, -d)`
  (`BZ.small_det_centre`), and there are at most four such places (`BZ.cen_card4`).
* `finrank_le_four_bz_pole`: for a non-integral scalar, `Ψ₁ = D³ r` with `Ψ₁` integral forces a
  small determinant at every place, so every place lies over the centre: at most four places.
* `finrank_le_four_bz_int`: for an integral scalar, the words of moves `wordsB` (`transOKB`)
  take the facts `Rep14.RFacts` of the fibre to a fibre of one of eleven representatives
  (`Rep14.rf_word`). At `(1, 0, d)` there is no centre (`det_unit_of_one`), every place has a
  unit determinant and the census of row `E1b.n.int` applies (`bz_one`: Theorem 16.3, the cubic
  fibres, `NInt.matOKn`). At `(2, 0, 2)`, `(2, 0, 3)`, `(3, 0, 3)`, `(3, 0, 5)` the census
  `matOKb` bounds the places (`bz_at`, `BZ.bz_card`); at `(2, 0, 2)` it uses the parity of the
  number of centre places (Lemma 12.2: `BZ.half_norm`, `BZ.even_centre`).
* `finrank_le_four_bzero`: **the row**.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace NahmDR.BZ

open FPoly BPoly Elim14 Kap14 DU14 NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Asm22

/-! ## Small facts -/

/-- An integer with small norm is divisible by `7`. -/
theorem seven_dvd_of_small {β : ℤ} (h : ‖(β : C7)‖ < 1) : (7 : ℤ) ∣ β := by
  have hZ : ‖(β : ℤ_[7])‖ < 1 := by
    rw [Asm23.bz_normZ_int]
    exact h
  have h7 := (PadicInt.norm_int_lt_one_iff_dvd β).mp hZ
  first
    | exact_mod_cast h7
    | exact h7

/-- A unit determinant, with `b` small: `a + X` is a unit. -/
theorem unit_of_det_unit {a b d X Y : C7} (ia : ‖a‖ ≤ 1) (sb : ‖b‖ < 1) (id : ‖d‖ ≤ 1)
    (iX : ‖X‖ ≤ 1) (iY : ‖Y‖ ≤ 1) (hD : ‖hessDet a b d X Y‖ = 1) : ‖a + X‖ = 1 := by
  have ih : ‖a + X‖ ≤ 1 := Cubic22.i_add ia iX
  have ij : ‖d + Y‖ ≤ 1 := Cubic22.i_add id iY
  by_contra hne
  have hlt : ‖a + X‖ < 1 := lt_of_le_of_ne ih hne
  have hprod : ‖(a + X) * (d + Y)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ij) hlt
  have hb2 : ‖b ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) sb two_ne_zero
  have h : ‖hessDet a b d X Y‖ < 1 := by
    unfold hessDet
    exact Val14.nlt_sub hprod hb2
  rw [hD] at h
  exact lt_irrefl _ h

/-- With `a ≡ 1` there is no centre: the determinant is a unit at every place. -/
theorem det_unit_of_one {a b d B C r : C7} {m : ℕ} {α β δ : ℤ} {x y X Y : C7} (ia : ‖a‖ ≤ 1)
    (sb : ‖b‖ < 1) (id : ‖d‖ ≤ 1) (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1) (c1 : ‖a - 1‖ < 1)
    (P : PtFacts a b d B C r m α β δ x y X Y) : ‖hessDet a b d X Y‖ = 1 := by
  by_contra hD
  obtain ⟨hh, -⟩ := small_det_centre ia sb id iB iC P hD
  have e : (1 : C7) + X = (a + X) - (a - 1) := by ring
  have h1 : ‖(1 : C7) + X‖ < 1 := by
    rw [e]
    exact Val14.nlt_sub hh c1
  rw [P.uX1] at h1
  exact lt_irrefl _ h1

/-! ## The representatives -/

section Reps

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2000000 in
/-- **The bound at a fibre of a representative with a centre**, with digits `a₀, 0, d₀`. The
parity of the number of centre places (`par`) is available when `a₀ = 2`. -/
theorem bz_at [FiniteDimensional ℚ K] {a b d B C r : ℚ} {x y : K} {par : Bool} {a0 d0 : ℕ}
    {vB vC vr : ZMod 7}
    (F : Rep14.RFacts a b d B C r x y (a0 : ZMod 7) ((0 : ℕ) : ZMod 7) (d0 : ZMod 7) vB vC vr)
    (hrep : matOKb par (a0 : ZMod 7) ((0 : ℕ) : ZMod 7) (d0 : ZMod 7) = true)
    (hpar : par = true → a0 = 2) : Module.finrank ℚ K ≤ 4 := by
  classical
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt⟩ := Rep14.rfacts_places F
  have e4 := ZMod.natCast_zmod_val vB
  have e5 := ZMod.natCast_zmod_val vC
  have e6 := ZMod.natCast_zmod_val vr
  have ca : ‖(a : C7) - (a0 : C7)‖ < 1 := Sec16.T163.rk_close F.ra a0 rfl
  have cb : ‖(b : C7) - ((0 : ℕ) : C7)‖ < 1 := Sec16.T163.rk_close F.rb 0 rfl
  have cd : ‖(d : C7) - (d0 : C7)‖ < 1 := Sec16.T163.rk_close F.rd d0 rfl
  have sb : ‖(b : C7)‖ < 1 := by
    have h := cb
    rw [Nat.cast_zero, sub_zero] at h
    exact h
  have ia : ‖(a : C7)‖ ≤ 1 := F.ra.norm_le
  have id : ‖(d : C7)‖ ≤ 1 := F.rd.norm_le
  have iB : ‖(B : C7)‖ ≤ 1 := F.rB.norm_le
  have iC : ‖(C : C7)‖ ≤ 1 := F.rC.norm_le
  -- the parity of the number of centre places (Lemma 12.2)
  have hparC : par = true → ∀ Cs : Finset (K →ₐ[ℚ] PadicAlgCl 7),
      (∀ σ, σ ∈ Cs ↔ ‖hessDet (a : C7) (b : C7) (d : C7) (Ncap.emb σ (x / (1 - x)))
        (Ncap.emb σ (y / (1 - y)))‖ ≠ 1) → Even Cs.card := by
    intro hp Cs hCs
    have h2 : a0 = 2 := hpar hp
    have ca2 : ‖(a : C7) - 2‖ < 1 := by
      have h := ca
      rw [h2, Nat.cast_ofNat] at h
      exact h
    have hW := Wp_unit_two ca2
    have hβ7 : (7 : ℤ) ∣ β := by
      apply seven_dvd_of_small
      rw [← hbC, norm_mul, Branch7.C7.norm_natCast_eq_one hm, mul_one]
      exact sb
    refine even_centre a (x / (1 - x)) Cs (fun σ hσ => ?_) (fun σ hσ => ?_)
    · have P := hpt σ
      obtain ⟨hh, hj⟩ := small_det_centre ia sb id iB iC P ((hCs σ).mp hσ)
      exact half_norm hm haC hdC hβ7 P.hXx P.hYy P.ux P.u1x P.uy P.u1y P.uX P.uX1 P.uY P.uY1
        P.E1 P.E2 hh hj hW
    · have P := hpt σ
      have hD : ‖hessDet (a : C7) (b : C7) (d : C7) (Ncap.emb σ (x / (1 - x)))
          (Ncap.emb σ (y / (1 - y)))‖ = 1 := by
        by_contra h
        exact hσ ((hCs σ).mpr h)
      exact unit_of_det_unit ia sb id P.uX.le P.uY.le hD
  have hcard := bz_card (ι := K →ₐ[ℚ] PadicAlgCl 7) hm haC hbC hdC (ZMod.val_lt vB)
    (ZMod.val_lt vC) (ZMod.val_lt vr) ca cb cd (Sec16.T163.rk_close F.rB _ e4.symm)
    (Sec16.T163.rk_close F.rC _ e5.symm) (Sec16.T163.rk_close F.rr _ e6.symm) rfl hrep
    (fun σ => Ncap.emb σ x) (fun σ => Ncap.emb σ y) (fun σ => Ncap.emb σ (x / (1 - x)))
    (fun σ => Ncap.emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => Branch7.embedding_ext F.hgen hx hy) hparC (Thm221.unit_prod_emb F.gX)
    (Rep14.prod_one_add F.gX1) (Thm221.unit_prod_emb F.gY) (Rep14.prod_one_add F.gY1)
  rwa [Branch7.card_embeddings] at hcard

set_option maxHeartbeats 2000000 in
/-- **The bound at a fibre of `(1, 0, d)`**: no centre, every place has a unit determinant, and
the census of row `E1b.n.int` applies (Theorem 16.3 on the curve fibres, Lemma 12.4 on the two
cubic fibres, `NInt.matOKn` on the rest). -/
theorem bz_one [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {vd vB vC vr : ZMod 7}
    (F : Rep14.RFacts a b d B C r x y ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) vd vB vC vr) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  obtain ⟨m, α, β, δ, hm, haC, hbC, hdC, hpt⟩ := Rep14.rfacts_places F
  have ca : ‖(a : C7) - ((1 : ℕ) : C7)‖ < 1 := Sec16.T163.rk_close F.ra 1 rfl
  have cb : ‖(b : C7) - ((0 : ℕ) : C7)‖ < 1 := Sec16.T163.rk_close F.rb 0 rfl
  have c1 : ‖(a : C7) - 1‖ < 1 := by
    have h := ca
    rw [Nat.cast_one] at h
    exact h
  have sb : ‖(b : C7)‖ < 1 := by
    have h := cb
    rw [Nat.cast_zero, sub_zero] at h
    exact h
  have ia : ‖(a : C7)‖ ≤ 1 := F.ra.norm_le
  have id : ‖(d : C7)‖ ≤ 1 := F.rd.norm_le
  have iB : ‖(B : C7)‖ ≤ 1 := F.rB.norm_le
  have iC : ‖(C : C7)‖ ≤ 1 := F.rC.norm_le
  -- every place has a unit determinant
  have hDuK : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖Ncap.emb σ (hessDet (a : K) (b : K) (d : K)
      (x / (1 - x)) (y / (1 - y)))‖ = 1 := by
    intro σ
    rw [Ncap.map_hessDet (Ncap.emb σ), map_ratCast (Ncap.emb σ), map_ratCast (Ncap.emb σ),
      map_ratCast (Ncap.emb σ)]
    exact det_unit_of_one ia sb id iB iC c1 (hpt σ)
  -- the digits of the residues
  obtain ⟨τ0, hτ0, rfl⟩ : ∃ n : ℕ, n < 7 ∧ (n : ZMod 7) = vd :=
    ⟨vd.val, ZMod.val_lt vd, ZMod.natCast_zmod_val vd⟩
  obtain ⟨J0, hJ0, rfl⟩ : ∃ n : ℕ, n < 7 ∧ (n : ZMod 7) = vB :=
    ⟨vB.val, ZMod.val_lt vB, ZMod.natCast_zmod_val vB⟩
  obtain ⟨Q0, hQ0, rfl⟩ : ∃ n : ℕ, n < 7 ∧ (n : ZMod 7) = vC :=
    ⟨vC.val, ZMod.val_lt vC, ZMod.natCast_zmod_val vC⟩
  obtain ⟨R0, hR0, rfl⟩ : ∃ n : ℕ, n < 7 ∧ (n : ZMod 7) = vr :=
    ⟨vr.val, ZMod.val_lt vr, ZMod.natCast_zmod_val vr⟩
  have Fk : Sec16.T163.KFacts a b d B C r x y ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)
      (τ0 : ZMod 7) (J0 : ZMod 7) (Q0 : ZMod 7) (R0 : ZMod 7) :=
    { nahm := F.nahm
      hgen := F.hgen
      hx0 := F.hx0
      hy0 := F.hy0
      hx1 := F.hx1
      hy1 := F.hy1
      hD0 := F.hD0
      hl1 := F.hl1
      hl := F.hl
      hU := fun σ => Rep14.units_of_gu F.hx1 F.hy1 F.gX F.gX1 F.gY F.gY1 σ
      hDu := hDuK
      ra := F.ra
      rb := F.rb
      rd := F.rd
      rB := F.rB
      rC := F.rC
      rr := F.rr }
  -- the census at `(1, 0, d̄, B̄, C̄, r̄)`
  by_cases h428 : (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (τ0 : ZMod 7), (J0 : ZMod 7),
      (Q0 : ZMod 7), (R0 : ZMod 7)) ∈ Sec16.fibs428
  · exact Sec16.T163.thm163 ρ h428 Fk
  by_cases hcub : (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (τ0 : ZMod 7), (J0 : ZMod 7),
      (Q0 : ZMod 7), (R0 : ZMod 7)) ∈ NInt.cubFibs
  · exact (NInt.cub_census ρ hcub Fk).trans (by norm_num)
  have hex : NInt.exFibN (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (τ0 : ZMod 7), (J0 : ZMod 7),
      (Q0 : ZMod 7), (R0 : ZMod 7)) = false := by
    simp only [NInt.exFibN, U1S.exFib, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨h428, NInt.no5n hτ0 hJ0 hQ0 hR0⟩, hcub⟩
  exact NInt.kf_censusN (v := (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (τ0 : ZMod 7),
    (J0 : ZMod 7), (Q0 : ZMod 7), (R0 : ZMod 7))) Fk (NInt.matn_all hτ0) hex

/-- `bz_one` at the residues of a tuple. -/
theorem bz_one' [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {vd vB vC vr : ZMod 7} (F : Rep14.RF a b d B C r x y (1, 0, vd, vB, vC, vr)) :
    Module.finrank ℚ K ≤ 4 := by
  have F' : Rep14.RFacts a b d B C r x y ((1 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7) vd vB vC vr := by
    simp only [Nat.cast_one, Nat.cast_zero]
    exact F
  exact bz_one ρ F'

/-- **The census bound under `RFacts`** at a fibre of one of the eleven representatives. -/
theorem bz_census [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {a b d B C r : ℚ} {x y : K}
    {v : Sec16.R6} (F : Rep14.RF a b d B C r x y v) (hrep : (v.1, v.2.1, v.2.2.1) ∈ repsB) :
    Module.finrank ℚ K ≤ 4 := by
  obtain ⟨va, vb, vd, vB, vC, vr⟩ := v
  simp only [repsB, List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false,
    Prod.mk.injEq] at hrep
  rcases hrep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- `(2, 0, 2)`
    have F' : Rep14.RFacts a b d B C r x y ((2 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)
        ((2 : ℕ) : ZMod 7) vB vC vr := by
      simp only [Nat.cast_ofNat, Nat.cast_zero]
      exact F
    exact bz_at F' bz_ok1 fun _ => rfl
  · -- `(2, 0, 3)`
    have F' : Rep14.RFacts a b d B C r x y ((2 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)
        ((3 : ℕ) : ZMod 7) vB vC vr := by
      simp only [Nat.cast_ofNat, Nat.cast_zero]
      exact F
    exact bz_at F' bz_ok2 fun h => absurd h Bool.false_ne_true
  · -- `(3, 0, 3)`
    have F' : Rep14.RFacts a b d B C r x y ((3 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)
        ((3 : ℕ) : ZMod 7) vB vC vr := by
      simp only [Nat.cast_ofNat, Nat.cast_zero]
      exact F
    exact bz_at F' bz_ok3 fun h => absurd h Bool.false_ne_true
  · -- `(3, 0, 5)`
    have F' : Rep14.RFacts a b d B C r x y ((3 : ℕ) : ZMod 7) ((0 : ℕ) : ZMod 7)
        ((5 : ℕ) : ZMod 7) vB vC vr := by
      simp only [Nat.cast_ofNat, Nat.cast_zero]
      exact F
    exact bz_at F' bz_ok4 fun h => absurd h Bool.false_ne_true
  · exact bz_one' ρ F
  · exact bz_one' ρ F
  · exact bz_one' ρ F
  · exact bz_one' ρ F
  · exact bz_one' ρ F
  · exact bz_one' ρ F
  · exact bz_one' ρ F

end Reps

/-! ## The row -/

section Row

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 2000000 in
/-- **Row U1.bzero.int, scalar pole**: every place lies over the rank-zero centre. -/
theorem finrank_le_four_bz_pole {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 d0 : ℕ} (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (sb : ‖(bq : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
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
  obtain ⟨haC, hbC, hdC, hpt⟩ := Rep14.places_of aq bq dq Bq Cq rq haq hbq hdq hx1 hy1 E1 E2 hDK
    hl1 hl gX gX1 gY gY1
  have ia := (RK.digit ca).norm_le
  have id := (RK.digit cd).norm_le
  -- every place has a small determinant: `Ψ₁ = D³ r` with `Ψ₁` integral
  have hcenD : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖hessDet (aq : C7) (bq : C7) (dq : C7)
      (Ncap.emb σ (x / (1 - x))) (Ncap.emb σ (y / (1 - y)))‖ ≠ 1 := by
    intro σ hD1
    have P := hpt σ
    obtain ⟨iR, -, -⟩ := Int14.int_vals ia sb.le id hB hC P.uX.le P.uY.le
    have e := (Psi_one P.h1).symm.trans (Div14.psi_one _ _ _ _ _ _ _ P.hD0)
    have h := congrArg norm e
    rw [norm_mul, norm_pow, hD1, one_pow, one_mul] at h
    rw [← h] at iR
    linarith
  have hcard := cen_card4 hm haC hbC hdC ca sb cd (fun σ => Ncap.emb σ x)
    (fun σ => Ncap.emb σ y) (fun σ => Ncap.emb σ (x / (1 - x)))
    (fun σ => Ncap.emb σ (y / (1 - y))) hpt
    (fun σ τ hx hy => Branch7.embedding_ext hgen hx hy) Finset.univ
    (fun σ _ => small_det_centre ia sb id hB hC (hpt σ) (hcenD σ))
  rw [Finset.card_univ, Branch7.card_embeddings] at hcard
  exact hcard

set_option maxHeartbeats 2000000 in
/-- **Row U1.bzero.int, integral scalar.** -/
theorem finrank_le_four_bz_int (ρ : K →+* ℝ) {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 d0 : ℕ} (ha0 : a0 < 7) (hd0 : d0 < 7) (ca : ‖(aq : C7) - (a0 : C7)‖ < 1)
    (sb : ‖(bq : C7)‖ < 1) (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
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
  have rb : RK (φκ (0 : ZMod 7)) (bq : C7) := by
    rw [map_zero]
    exact RK.zero.congr (by rw [sub_zero]; exact sb)
  have F : Rep14.RFacts aq bq dq Bq Cq rq x y (a0 : ZMod 7) (0 : ZMod 7) (d0 : ZMod 7)
      (B0 : ZMod 7) (C0 : ZMod 7) (r0 : ZMod 7) :=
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
      rb := rb
      rd := RK.digit cd
      rB := RK.digit cB
      rC := RK.digit cC
      rr := RK.digit cr }
  -- the transport to a representative
  have ht : transOKB = true := transOKB_ok
  simp only [transOKB, List.all_eq_true, List.mem_range] at ht
  have h := ht a0 ha0 d0 hd0 B0 hB0 C0 hC0 r0 hr0
  split at h
  · rename_i v' hw
    simp only [decide_eq_true_eq] at h
    obtain ⟨a', b', d', B', C', r', x', y', F'⟩ :=
      Rep14.rf_word _ _ _ hw aq bq dq Bq Cq rq x y F
    exact bz_census ρ F' h
  · exact absurd h Bool.false_ne_true

/-- **Row U1.bzero.int.** Let `K = ℚ(x, y)` be a number field with a real embedding, where
`(x, y)` satisfies the Nahm equations `(1 - x)^m = x^α y^β`, `(1 - y)^m = x^β y^δ` of the matrix
`(a b; b d) = (α/m, β/m; β/m, δ/m)`, with `m` prime to `7`, `a` and `d` `7`-integral and
`b ≡ 0` modulo `7`. Assume that the shifts `B, C` are `7`-integral, that `X = x/(1 - x)`,
`1 + X`, `Y = y/(1 - y)`, `1 + Y` are global units, that `D ≠ 0`, that `λ₁ = r` is rational and
that `λ₂ = λ₃ = λ₄ = λ₅ = 0`. Then `[K : ℚ] ≤ 4`. -/
theorem finrank_le_four_bzero (ρ : K →+* ℝ) {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 d0 : ℕ} (ha0 : a0 < 7) (hd0 : d0 < 7) (ca : ‖(aq : C7) - (a0 : C7)‖ < 1)
    (sb : ‖(bq : C7)‖ < 1) (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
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
  rcases le_or_gt ‖(rq : C7)‖ 1 with h | h
  · exact finrank_le_four_bz_int ρ hm aq bq dq Bq Cq rq haq hbq hdq ha0 hd0 ca sb cd hB hC h
      hgen hx1 hy1 E1 E2 hDK hl1 hl gX gX1 gY gY1
  · exact finrank_le_four_bz_pole hm aq bq dq Bq Cq rq haq hbq hdq ca sb cd hB hC h hgen hx1
      hy1 E1 E2 hDK hl1 hl gX gX1 gY gY1

end Row

end NahmDR.BZ
