import NahmDR.CanI2
import NahmDR.CanI3
import NahmDR.CanU5
import NahmDR.Rep2Sem

/-!
# Row E1b.u.int: canonical integral shifts (Theorem 11.3(i))

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Theorem 11.3(i):
for the canonical matrix `(1, b; b, d)` (`b = -h`, `d = τ`) with `b ≢ 0`, `(b, d) ≢ (-1, 1)` at
`7`, integral shifts `B, C` and any rational scalar `r = λ₁`, with the four letters local units
and `X`, `y` global units (Proposition 11.1), `[K : ℚ] ≤ 4`. The 41 residues split as follows
(`int3`):

* the two repeated residues `(1, 3, 5)`, `(1, 5, 6)` (`repeated_int_finrank`): for an integral
  scalar the census with the two norms (`Rep2.rep_card2`), for a scalar pole the cap four
  (`Rep2.rep_pole2`);
* 22 residues reach a regular residue by `J` or `T₁` (`finrank_J`, `finrank_T`);
* the 17 others are uncovered with simple admissible roots (`U1S.finrank_le_four_simple76C`,
  with the six-fibre refinement of Section 11.4 at the four five-point fibres).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Ncap NahmDR.Asm22

namespace NahmDR.CanU

/-! ## The split of the 41 residues -/

/-- The check behind `int3`. -/
def int3OK : Bool :=
  (List.range 7).all fun b0 => (List.range 7).all fun d0 =>
    decide (b0 = 0) || (decide (b0 = 6) && decide (d0 = 1)) || repC b0 d0 ||
      Cen22.regular ((0 : ℕ) : ZMod 7) (((7 - b0) % 7 : ℕ) : ZMod 7)
        (((8 - d0) % 7 : ℕ) : ZMod 7) ||
      Cen22.regular ((0 : ℕ) : ZMod 7) (((7 - b0) % 7 : ℕ) : ZMod 7)
        (((d0 + 6 * (b0 * b0)) % 7 : ℕ) : ZMod 7) ||
      decide ((1, b0, d0) ∉ Graph7.coveredList ∧ Graph7.simpleStratum (1, b0, d0))

theorem int3OK_ok : int3OK = true := by native_decide

/-- The canonical residues `b ≢ 0`, `(b, d) ≢ (-1, 1)`: repeated, or `J`/`T₁` to a regular
residue, or uncovered with simple admissible roots. -/
theorem int3 : ∀ b0 : ℕ, b0 < 7 → ∀ d0 : ℕ, d0 < 7 → b0 ≠ 0 → ¬(b0 = 6 ∧ d0 = 1) →
    ((b0 = 3 ∧ d0 = 5) ∨ (b0 = 5 ∧ d0 = 6)) ∨
      Cen22.regular ((0 : ℕ) : ZMod 7) (((7 - b0) % 7 : ℕ) : ZMod 7)
        (((8 - d0) % 7 : ℕ) : ZMod 7) = true ∨
      Cen22.regular ((0 : ℕ) : ZMod 7) (((7 - b0) % 7 : ℕ) : ZMod 7)
        (((d0 + 6 * (b0 * b0)) % 7 : ℕ) : ZMod 7) = true ∨
      ((1, b0, d0) ∉ Graph7.coveredList ∧ Graph7.simpleStratum (1, b0, d0)) := by
  intro b0 hb d0 hd hb0 hR3
  have h := List.all_eq_true.mp (List.all_eq_true.mp int3OK_ok b0 (List.mem_range.mpr hb)) d0
    (List.mem_range.mpr hd)
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact absurd h hb0
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact absurd h hR3
  · left
    simpa only [repC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (of_decide_eq_true h)))

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-! ## The repeated residues -/

set_option maxHeartbeats 1000000 in
/-- **The two repeated residues** `(1, 3, 5)`, `(1, 5, 6)`, integral shifts, any rational scalar:
the census with the norms of `X` and `y` for an integral scalar, the cap four for a pole. -/
theorem repeated_int_finrank {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m) (bq dq Bq Cq rq : ℚ)
    (hea : (1 : ℚ) * m = ea) (heb : bq * m = eb) (hed : dq * m = ed) {b0 d0 : ℕ}
    (cb : ‖(bq : C7) - (b0 : C7)‖ < 1) (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hrep : (b0 = 3 ∧ d0 = 5) ∨ (b0 = 5 ∧ d0 = 6))
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hDK : hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧
      ‖emb σ (1 - y)‖ = 1)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gy : Thm221.IsGlobalUnit y) :
    Module.finrank ℚ K ≤ 4 := by
  classical
  obtain ⟨hcap, hcrit, hc4⟩ := Rep2.cap_facts2 hrep
  have hbz : (b0 : ZMod 7) ≠ 0 := by
    rcases hrep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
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
  have hpt : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      PtFacts ((1 : ℚ) : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m ea eb ed
        (emb σ x) (emb σ y) (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) :=
    fun σ => Thm221.pt_of 1 bq dq Bq Cq rq hx1 hy1 E1 E2 hDK hl1 hl σ (hU σ)
  have hinj : ∀ σ τ : K →ₐ[ℚ] PadicAlgCl 7, emb σ x = emb τ x → emb σ y = emb τ y → σ = τ :=
    fun σ τ hx hy => embedding_ext hgen hx hy
  rw [← card_embeddings]
  rcases le_or_gt ‖(rq : C7)‖ 1 with hr | hr
  · obtain ⟨B0, hB0, cB⟩ := UCap.exists_res hB
    obtain ⟨C0, hC0, cC⟩ := UCap.exists_res hC
    obtain ⟨r0, hr0, cr⟩ := UCap.exists_res hr
    exact Rep2.rep_card2 hm haC hbC hdC hB0 hC0 hr0 ca cb cd cB cC cr (Rep2.rep2_of hrep) hcap
      hcrit hbz (fun σ => emb σ x) (fun σ => emb σ y) (fun σ => emb σ (x / (1 - x)))
      (fun σ => emb σ (y / (1 - y))) hpt hinj (Thm221.unit_prod_emb gX) (Thm221.unit_prod_emb gy)
  · exact Rep2.rep_pole2 hm haC hbC hdC ca cb cd hB hC hr hbz hcap hcrit hc4
      (fun σ => emb σ x) (fun σ => emb σ y) (fun σ => emb σ (x / (1 - x)))
      (fun σ => emb σ (y / (1 - y))) hpt hinj

/-! ## The row -/

set_option maxHeartbeats 1000000 in
/-- **Row `E1b.u.int`** (Theorem 11.3(i)). `K = ℚ(x, y)`, `(x, y)` a point of the Nahm equations
of the canonical matrix `(1, b; b, d)` (`b = -h`, `d = τ`) with `b ≢ 0`, `(b, d) ≢ (-1, 1)` at
`7`, integral shifts `B, C`, `D ≠ 0`, `λ₁ = r` rational, `λ₂ = … = λ₅ = 0`; the four letters
local units at every embedding into `ℚ̄₇` and `X`, `y` global units (Proposition 11.1); `K` has a
real embedding. Then `[K : ℚ] ≤ 4`. -/
theorem canon_int_finrank {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m) (bq dq Bq Cq rq : ℚ)
    (hea : (1 : ℚ) * m = ea) (heb : bq * m = eb) (hed : dq * m = ed) {b0 d0 : ℕ}
    (hb0 : b0 < 7) (hd0 : d0 < 7) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) (hb0z : b0 ≠ 0) (hR3 : ¬(b0 = 6 ∧ d0 = 1))
    (hB : ‖(Bq : C7)‖ ≤ 1) (hC : ‖(Cq : C7)‖ ≤ 1) {x y : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (hDK : hessDet ((1 : ℚ) : K) (bq : K) (dq : K) (x / (1 - x)) (y / (1 - y)) ≠ 0)
    (hl1 : lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 =
      (rq : K))
    (hl : ∀ j ∈ [2, 3, 4, 5],
      lam ((1 : ℚ) : K) (bq : K) (dq : K) (Bq : K) (Cq : K) (x / (1 - x)) (y / (1 - y)) j = 0)
    (hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧
      ‖emb σ (1 - y)‖ = 1)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gy : Thm221.IsGlobalUnit y)
    (ρ : K →+* ℝ) :
    Module.finrank ℚ K ≤ 4 := by
  have hb' : (b0 + (7 - b0) % 7) % 7 = 0 % 7 := by omega
  have hdJ : (d0 + (8 - d0) % 7) % 7 = 1 % 7 := by omega
  have hdT : ((d0 + 6 * (b0 * b0)) % 7 + b0 * b0) % 7 = d0 % 7 := by
    generalize b0 * b0 = t
    omega
  have ca : ‖((1 : ℚ) : C7) - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Rat.cast_one, Nat.cast_one, sub_self, norm_zero]
    exact zero_lt_one
  rcases int3 b0 hb0 d0 hd0 hb0z hR3 with hrep | hJ | hT | hS
  · exact repeated_int_finrank hm bq dq Bq Cq rq hea heb hed cb cd hrep hB hC hgen hx1 hy1 E1 E2
      hDK hl1 hl hU gX gy
  · exact finrank_J hm bq dq Bq Cq rq hea heb hed cb cd hJ hb' hdJ hB hC hgen hx0 hy0 hx1 hy1 E1
      E2 hDK hl1 hl hU
  · exact finrank_T hm bq dq Bq Cq rq hea heb hed cb cd hT hb' hdT hB hC hgen hx0 hy0 hx1 hy1 E1
      E2 hDK hl1 hl hU
  · exact U1S.finrank_le_four_simple76C ρ hm 1 bq dq Bq Cq rq hea heb hed (a0 := 1) (by norm_num)
      hb0 hd0 ca cb cd rfl rfl hS hB hC hgen hx0 hy0 hx1 hy1 E1 E2 hDK hl1 hl hU

end NahmDR.CanU
