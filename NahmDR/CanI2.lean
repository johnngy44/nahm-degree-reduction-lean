import NahmDR.CanI1
import NahmDR.Q4Fib

/-!
# Row E1b.u.int at the uncovered simple canonical residues (Sections 11.4, 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 11.3(i) at
the 17 canonical residues `(1, b, d)` that are uncovered with simple admissible roots. The proof
of `U1S.finrank_le_four_int76` uses the four global units for the local units of the letters,
for `x, y ≠ 0`, and for the norms of `X` and `1 + X` at the 32 five-point fibres. In the
canonical setting (`a = 1`) the five-point fibres are the four fibres `(1, 6, d₀, 4, C₀; 1)` of
Section 11.4 (`canon5`), and the six-fibre refinement `Q4.five_canon` gives at most one place
there, with no norm.

* `finrank_le_four_int76C`: integral scalar;
* `finrank_le_four_simple76C`: any rational scalar (with `finrank_le_four_pole76L`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace NahmDR.U1S

open FPoly BPoly Elim14 Kap14 NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Asm22

/-! ## The canonical five-point fibres -/

/-- The five-point fibres with `a ≡ 1` are the four fibres of Section 11.4. -/
def canon5OK : Bool :=
  (List.range 7).all fun b => (List.range 7).all fun d => (List.range 7).all fun B =>
    (List.range 7).all fun C => (List.range 7).all fun r =>
      !decide ((((1 : ℕ) : ZMod 7), (b : ZMod 7), (d : ZMod 7), (B : ZMod 7), (C : ZMod 7),
        (r : ZMod 7)) ∈ five32) ||
        (b == 6 && B == 4 && r == 1 && (d == 4 || d == 5) && (C == 3 || C == 4))

theorem canon5OK_ok : canon5OK = true := by native_decide

theorem canon5 : ∀ b : ℕ, b < 7 → ∀ d : ℕ, d < 7 → ∀ B : ℕ, B < 7 → ∀ C : ℕ, C < 7 →
    ∀ r : ℕ, r < 7 →
    (((1 : ℕ) : ZMod 7), (b : ZMod 7), (d : ZMod 7), (B : ZMod 7), (C : ZMod 7),
      (r : ZMod 7)) ∈ five32 →
    b = 6 ∧ B = 4 ∧ r = 1 ∧ (d = 4 ∨ d = 5) ∧ (C = 3 ∨ C = 4) := by
  intro b hb d hd B hB C hC r hr h
  have h1 := List.all_eq_true.mp canon5OK_ok b (List.mem_range.mpr hb)
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr hd)
  have h3 := List.all_eq_true.mp h2 B (List.mem_range.mpr hB)
  have h4 := List.all_eq_true.mp h3 C (List.mem_range.mpr hC)
  have h5 := List.all_eq_true.mp h4 r (List.mem_range.mpr hr)
  rw [Bool.or_eq_true] at h5
  rcases h5 with h5 | h5
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h5
    exact absurd h h5
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h5
    obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := h5
    exact ⟨e1, e2, e3, e4, e5⟩

/-! ## The row at the 17 residues -/

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2000000 in
/-- **Row `E1b.u.int` at the 17 uncovered simple canonical residues, integral scalar.** The
hypotheses of `finrank_le_four_int76` for the canonical matrix (`a = 1`, residue `a₀ = 1`), with
the four letters local units (`hU`) and `x, y ≠ 0` in place of the four global units. The
five-point fibres with `a₀ = 1` are the four fibres of Section 11.4, where the six-fibre
refinement (`Q4.five_canon`) leaves at most one place. -/
theorem finrank_le_four_int76C [FiniteDimensional ℚ K] (ρ : K →+* ℝ) {m : ℕ} {α β δ : ℤ}
    (hm : Nat.Coprime 7 m) (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β)
    (hdq : dq * m = δ) {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (ha1 : aq = 1) (ha01 : a0 = 1)
    (hv : (a0, b0, d0) ∉ Graph7.coveredList ∧ Graph7.simpleStratum (a0, b0, d0))
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) (hr : ‖(rq : C7)‖ ≤ 1) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1)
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
  -- Proposition 14.7: every place has a unit determinant
  obtain ⟨M, hM, hMa, hMb, hMd⟩ := mat76_of ha0 hb0 hd0 hv
  have hb0z : (b0 : ZMod 7) ≠ 0 := by
    intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hb0] at h1
    exact hv.2.1 h1
  have hDu : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖hessDet (aq : C7) (bq : C7) (dq : C7)
      (Ncap.emb σ (x / (1 - x))) (Ncap.emb σ (y / (1 - y)))‖ = 1 :=
    fun σ => Int14.no_small_int' hm haC hbC hdC ha0 hb0 hd0 ca cb cd hb0z hMa hMb hMd
      (fun E hE => mats76_ent hM hE) (mats76_locOK hM) hB0 hC0 cB cC hr (hpt σ)
  -- the facts at the fibre
  have F : Sec16.T163.KFacts aq bq dq Bq Cq rq x y (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7)
      (B0 : ZMod 7) (C0 : ZMod 7) (r0 : ZMod 7) :=
    { nahm := ⟨m, α, β, δ, hm, haq, hbq, hdq, E1, E2⟩
      hgen := hgen
      hx0 := hx0
      hy0 := hy0
      hx1 := hx1
      hy1 := hy1
      hD0 := hDK
      hl1 := hl1
      hl := hl
      hU := hU
      hDu := fun σ => by
        rw [Ncap.map_hessDet (Ncap.emb σ), map_ratCast (Ncap.emb σ), map_ratCast (Ncap.emb σ),
          map_ratCast (Ncap.emb σ)]
        exact hDu σ
      ra := RK.digit ca
      rb := RK.digit cb
      rd := RK.digit cd
      rB := RK.digit cB
      rC := RK.digit cC
      rr := RK.digit cr }
  -- the curve fibres: Theorem 16.3
  by_cases hc : ((a0 : ZMod 7), (b0 : ZMod 7), (d0 : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7),
      (r0 : ZMod 7)) ∈ Sec16.fibs428
  · exact Sec16.T163.thm163 ρ hc F
  -- the five-point fibres: the four canonical fibres of Section 11.4
  by_cases h5 : ((a0 : ZMod 7), (b0 : ZMod 7), (d0 : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7),
      (r0 : ZMod 7)) ∈ five32
  · subst ha1 ha01
    obtain ⟨eb, eB, er, hd45, hC34⟩ := canon5 b0 hb0 d0 hd0 B0 hB0 C0 hC0 r0 hr0 h5
    subst eb eB er
    have hcard : Fintype.card (K →ₐ[ℚ] PadicAlgCl 7) ≤ 1 := by
      rcases hd45 with rfl | rfl <;> rcases hC34 with rfl | rfl
      · exact Q4.five_canon (ι := K →ₐ[ℚ] PadicAlgCl 7) Q4.qE1 Q4.q4_ok1 (by decide) (by decide)
          hm haC hbC hdC cb cd cB cC
          cr (fun σ => Ncap.emb σ x) (fun σ => Ncap.emb σ y) (fun σ => Ncap.emb σ (x / (1 - x)))
          (fun σ => Ncap.emb σ (y / (1 - y))) hpt
          (fun σ τ hx hy => Branch7.embedding_ext hgen hx hy) hDu
      · exact Q4.five_canon (ι := K →ₐ[ℚ] PadicAlgCl 7) Q4.qE2 Q4.q4_ok2 (by decide) (by decide)
          hm haC hbC hdC cb cd cB cC
          cr (fun σ => Ncap.emb σ x) (fun σ => Ncap.emb σ y) (fun σ => Ncap.emb σ (x / (1 - x)))
          (fun σ => Ncap.emb σ (y / (1 - y))) hpt
          (fun σ τ hx hy => Branch7.embedding_ext hgen hx hy) hDu
      · exact Q4.five_canon (ι := K →ₐ[ℚ] PadicAlgCl 7) Q4.qE3 Q4.q4_ok3 (by decide) (by decide)
          hm haC hbC hdC cb cd cB cC
          cr (fun σ => Ncap.emb σ x) (fun σ => Ncap.emb σ y) (fun σ => Ncap.emb σ (x / (1 - x)))
          (fun σ => Ncap.emb σ (y / (1 - y))) hpt
          (fun σ τ hx hy => Branch7.embedding_ext hgen hx hy) hDu
      · exact Q4.five_canon (ι := K →ₐ[ℚ] PadicAlgCl 7) Q4.qE4 Q4.q4_ok4 (by decide) (by decide)
          hm haC hbC hdC cb cd cB cC
          cr (fun σ => Ncap.emb σ x) (fun σ => Ncap.emb σ y) (fun σ => Ncap.emb σ (x / (1 - x)))
          (fun σ => Ncap.emb σ (y / (1 - y))) hpt
          (fun σ τ hx hy => Branch7.embedding_ext hgen hx hy) hDu
    rw [Branch7.card_embeddings] at hcard
    omega
  -- every other fibre: transport to a representative and the census there
  have hex : exFib ((a0 : ZMod 7), (b0 : ZMod 7), (d0 : ZMod 7), (B0 : ZMod 7), (C0 : ZMod 7),
      (r0 : ZMod 7)) = false := by
    simp only [exFib, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨hc, h5⟩
  have hexM : exFib ((M.a : ZMod 7), (M.b : ZMod 7), (M.d : ZMod 7), (B0 : ZMod 7),
      (C0 : ZMod 7), (r0 : ZMod 7)) = false := by
    rw [hMa, hMb, hMd]
    exact hex
  obtain ⟨v', hw, hrep, hex'⟩ := trans_of hM hB0 hC0 hr0 hexM
  have FM : Sec16.T163.KF aq bq dq Bq Cq rq x y ((M.a : ZMod 7), (M.b : ZMod 7), (M.d : ZMod 7),
      (B0 : ZMod 7), (C0 : ZMod 7), (r0 : ZMod 7)) := by
    rw [hMa, hMb, hMd]
    exact F
  obtain ⟨a', b', d', B', C', r', x', y', F'⟩ :=
    Sec16.T163.kf_word _ _ _ hw aq bq dq Bq Cq rq x y FM
  have hmat := List.all_eq_true.mp reps5_ok _ hrep
  exact kf_census F' hmat hex'

variable [FiniteDimensional ℚ K]

/-- **Row `E1b.u.int` at the 17 uncovered simple canonical residues**, integral shifts, any
rational scalar. -/
theorem finrank_le_four_simple76C (ρ : K →+* ℝ) {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (ha1 : aq = 1) (ha01 : a0 = 1)
    (hv : (a0, b0, d0) ∉ Graph7.coveredList ∧ Graph7.simpleStratum (a0, b0, d0))
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1)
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
  · exact finrank_le_four_int76C ρ hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0 hd0 ca cb cd ha1 ha01
      hv hB hC h hgen hx0 hy0 hx1 hy1 E1 E2 hDK hl1 hl hU
  · exact finrank_le_four_pole76L hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0 hd0 ca cb cd hv hB hC
      h hgen hx1 hy1 E1 E2 hDK hl1 hl hU

end NahmDR.U1S
