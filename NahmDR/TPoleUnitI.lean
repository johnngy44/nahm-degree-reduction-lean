import NahmDR.TPoleCen
import NahmDR.TPoleCenC
import NahmDR.TPoleCenN
import NahmDR.TPoleCenNC
import NahmDR.TPoleCurve
import NahmDR.TPoleCurI3
import NahmDR.TPoleCurI4
import NahmDR.TPoleGam
import NahmDR.TPoleGamC1
import NahmDR.TPoleGamC2
import NahmDR.TPoleGamC3
import NahmDR.TPoleGamC4
import NahmDR.TPoleGamC5
import NahmDR.TPoleGamC6

/-!
# The unit places of the τ-pole rows with integral `J, K_sh, R` (Section 11.24 (U), Theorem 11.16)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 11.24 to
11.26. In the inverse chart of the canonical matrix `(1, -h; -h, τ)` with `v₇(h) > 0 > v₇(τ)`
the matrix is `(1 + h² d, h d; h d, d)` with `d = 1/(τ - h²)` small, so its residue is
`(1, 0, 0)`; the shifts are `J, K_sh` and the scalar is `R`, all `7`-integral here.

`unit_card_int`: **at most one determinant-unit place.** By the residues `(J̄, K̄, R̄)`:

* 320 fibres: the census with bound one (`TPoleCen.du_cardu`, `matu100`);
* the eight fibres `J̄ ∈ {3, 4}`, `K̄ ∈ {0, 1}`, `R̄ ∈ {2, 4}`: no place, by the norm of `X`
  (`TPoleCen.no_place_53`, `no_place_45`);
* the fifteen curve fibres (Theorem 11.16; `cls_spec` lists them):
  - the line family `K̄ = J̄ + 4`, `R̄ = 3` (`TPoleCur.card_TL`) and the two isolated fibres
    `(3, 1, 3)`, `(4, 0, 3)` (`TPoleCur.card_TI`), on the curve `X + Y + 1 = 0`; they use
    `‖X + Y + 1‖ < ‖d‖`, which comes from Lemma 11.15 (b) (hypothesis `hZ`);
  - the six gamma fibres `(0, 4, R̄)`, `R̄ ≠ 3` (`Sec16.card_Gam`), with the norms of `X` and
    of `1 + Y`.

The products of `X` and of `1 + Y` over the places are congruent to `±1` (hypotheses `hprodX`,
`hprodY`): these are the norms of two global units, the other places contributing `±1`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7

namespace NahmDR.TPoleUnit

/-! ## Numerical congruences -/

theorem seven_nat_lt (t : ℕ) : ‖(7 : C7) * (t : C7)‖ < 1 := by
  have ht := TPoint.norm_nat_le_one t
  have h1 : (7⁻¹ : ℝ) * ‖(t : C7)‖ ≤ 7⁻¹ * 1 := mul_le_mul_of_nonneg_left ht (by norm_num)
  have h2 : (7⁻¹ : ℝ) * 1 < 1 := by norm_num
  rw [norm_mul, C7.norm_seven]
  exact lt_of_le_of_lt h1 h2

theorem seven_half : ‖(7 : C7) * 2⁻¹‖ < 1 := by
  rw [norm_mul, norm_inv, C7.norm_seven, C7.norm_two, inv_one, mul_one]
  norm_num

/-- `r ≡ (2 - α)/24` when `24 r + α = 2 + 7k`. -/
theorem hrn_of {rn αn k : ℕ} (h : 24 * rn + αn = 2 + 7 * k) :
    ‖(rn : C7) - (2 - (αn : C7)) / 24‖ < 1 := by
  have hc : (24 : C7) * (rn : C7) + (αn : C7) = 2 + 7 * (k : C7) := by exact_mod_cast h
  have h24 : (24 : C7) ≠ 0 := by
    intro h0
    have h1 := C7.norm_24
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have e : ((rn : C7) - (2 - (αn : C7)) / 24) * 24 = 7 * (k : C7) := by
    rw [sub_mul, div_mul_cancel₀ _ h24]
    linear_combination hc
  have hn := congrArg norm e
  rw [norm_mul, C7.norm_24, mul_one] at hn
  rw [hn]
  exact seven_nat_lt k

/-- On the line family `K̄ = J̄ + 4`: `C ≡ B + 1/2`. -/
theorem line_cC {J0 K0 : ℕ} (hK : K0 = (J0 + 4) % 7) {B C : C7}
    (cB : ‖B - (J0 : C7)‖ < 1) (cC : ‖C - (K0 : C7)‖ < 1) : ‖C - B - 1 / 2‖ < 1 := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, K0 + 7 * t = J0 + 4 :=
    ⟨(J0 + 4) / 7, by rw [hK]; exact Nat.mod_add_div (J0 + 4) 7⟩
  have hc : (K0 : C7) + 7 * (t : C7) = (J0 : C7) + 4 := by exact_mod_cast ht
  have e : C - B - 1 / 2 = (C - (K0 : C7)) + (-(B - (J0 : C7)) +
      (7 * 2⁻¹ + -(7 * (t : C7)))) := by
    linear_combination hc
  rw [e]
  refine FlatExtra.nlt_add cC (FlatExtra.nlt_add ?_ (FlatExtra.nlt_add seven_half ?_))
  · rw [norm_neg]
    exact cB
  · rw [norm_neg]
    exact seven_nat_lt t

/-- `R̄ = 3`: `12 r ≡ 1`. -/
theorem cr12 {r : C7} (cr : ‖r - ((3 : ℕ) : C7)‖ < 1) : ‖12 * r - 1‖ < 1 := by
  have e : 12 * r - 1 = 12 * (r - ((3 : ℕ) : C7)) + 7 * ((5 : ℕ) : C7) := by
    push_cast
    ring
  rw [e]
  refine FlatExtra.nlt_add ?_ (seven_nat_lt 5)
  rw [norm_mul, C7.norm_twelve, one_mul]
  exact cr

theorem cB_neg_half {B : C7} (cB : ‖B - ((3 : ℕ) : C7)‖ < 1) :
    ‖B - algebraMap ℚ C7 (-1 / 2)‖ < 1 := by
  have e : B - algebraMap ℚ C7 (-1 / 2) = (B - ((3 : ℕ) : C7)) + 7 * 2⁻¹ := by
    rw [eq_ratCast (algebraMap ℚ C7) (-1 / 2)]
    push_cast
    ring
  rw [e]
  exact FlatExtra.nlt_add cB seven_half

theorem cB_half {B : C7} (cB : ‖B - ((4 : ℕ) : C7)‖ < 1) :
    ‖B - algebraMap ℚ C7 (1 / 2)‖ < 1 := by
  have e : B - algebraMap ℚ C7 (1 / 2) = (B - ((4 : ℕ) : C7)) + 7 * 2⁻¹ := by
    rw [eq_ratCast (algebraMap ℚ C7) (1 / 2)]
    push_cast
    ring
  rw [e]
  exact FlatExtra.nlt_add cB seven_half

theorem cC_one {C : C7} (cC : ‖C - ((1 : ℕ) : C7)‖ < 1) : ‖C - algebraMap ℚ C7 1‖ < 1 := by
  have h := cC
  rw [Nat.cast_one] at h
  rw [map_one (algebraMap ℚ C7)]
  exact h

theorem cC_zero {C : C7} (cC : ‖C - ((0 : ℕ) : C7)‖ < 1) : ‖C - algebraMap ℚ C7 0‖ < 1 := by
  have h := cC
  rw [Nat.cast_zero] at h
  rw [map_zero (algebraMap ℚ C7)]
  exact h

/-! ## The fibres at the inverse residue `(1, 0, 0)` -/

/-- A fibre `(J̄, K̄, R̄)` at `(1, 0, 0)` is not a curve fibre, or it is one of the fifteen fibres
of Theorem 11.16. -/
def clsFib (J0 K0 R0 : ℕ) : Bool :=
  (!U1S.exFib (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (J0 : ZMod 7),
      (K0 : ZMod 7), (R0 : ZMod 7))) ||
    (decide (R0 = 3 ∧ K0 = (J0 + 4) % 7) || (decide (J0 = 3 ∧ K0 = 1 ∧ R0 = 3) ||
      (decide (J0 = 4 ∧ K0 = 0 ∧ R0 = 3) || decide (J0 = 0 ∧ K0 = 4 ∧ R0 ≠ 3))))

def clsAll : Bool :=
  (List.range 7).all fun J0 => (List.range 7).all fun K0 => (List.range 7).all fun R0 =>
    clsFib J0 K0 R0

theorem clsAll_ok : clsAll = true := by native_decide

/-- **The curve fibres at `(1, 0, 0)`**: the line family, the two isolated fibres, and the six
gamma fibres. -/
theorem cls_spec {J0 K0 R0 : ℕ} (hJ : J0 < 7) (hK : K0 < 7) (hR : R0 < 7) :
    U1S.exFib (((1 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), ((0 : ℕ) : ZMod 7), (J0 : ZMod 7),
      (K0 : ZMod 7), (R0 : ZMod 7)) = false ∨ (R0 = 3 ∧ K0 = (J0 + 4) % 7) ∨
      (J0 = 3 ∧ K0 = 1 ∧ R0 = 3) ∨ (J0 = 4 ∧ K0 = 0 ∧ R0 = 3) ∨
      (J0 = 0 ∧ K0 = 4 ∧ R0 ≠ 3) := by
  have h := clsAll_ok
  simp only [clsAll, List.all_eq_true, List.mem_range] at h
  have h' := h J0 hJ K0 hK R0 hR
  unfold clsFib at h'
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h'
  exact h'

/-- The fibres of the line family are in the list `TPoleCur.fibs9`. -/
theorem fibs9_line {J0 K0 : ℕ} (hJ : J0 < 7) (hK : K0 = (J0 + 4) % 7) :
    ∃ cn : ℕ, (J0, K0, cn) ∈ TPoleCur.fibs9 := by
  subst hK
  interval_cases J0
  · exact ⟨2, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨6, by decide⟩

/-! ## The gamma fibres -/

/-- **At most one determinant-unit place on the gamma fibres** `(0, 4, R̄)`, `R̄ ≠ 3`. -/
theorem gam_all {R0 : ℕ} (hR0 : R0 < 7) (hR3 : R0 ≠ 3) {ι : Type*} [Fintype ι] {m : ℕ}
    {α β δ : ℤ} (hm : Nat.Coprime 7 m) {a b d B C r : C7} (qd : Lemma223.IsRat d)
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (ca : ‖a - 1‖ < ‖((7 : ℕ) : C7)‖) (cb : ‖b‖ < ‖((7 : ℕ) : C7)‖) (cd : ‖d‖ < 1)
    (cB : ‖B‖ < 1) (cC : ‖C - 1 / 2‖ < 1) (cr : ‖r - (R0 : C7)‖ < 1) (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1)
    (hprodX : ‖∏ i, X i - 1‖ < 1 ∨ ‖∏ i, X i + 1‖ < 1)
    (hprodY : ‖∏ i, (1 + Y i) - 1‖ < 1 ∨ ‖∏ i, (1 + Y i) + 1‖ < 1) :
    Fintype.card ι ≤ 1 := by
  have hon : ∀ {rn αn : ℕ}, (rn, αn) ∈ TPoleCur.fibsG →
      TPoleCur.onCurveG rn αn ((5 : ℕ) : ZMod 7) = true := by
    intro rn αn hmem
    exact List.all_eq_true.mp TPoleCur.onG_all (rn, αn) hmem
  interval_cases R0
  · exact Sec16.card_Gam (αn := 2) (rn := 0) (by norm_num) Sec16.famAllG_2 (hon (by decide))
      (hrn_of (k := 0) (by norm_num)) hm qd qB qC qr ha hb hd ca cb cd cB cC cr x y X Y hpt
      hinj hDu hprodX hprodY
  · exact Sec16.card_Gam (αn := 6) (rn := 1) (by norm_num) Sec16.famAllG_6 (hon (by decide))
      (hrn_of (k := 4) (by norm_num)) hm qd qB qC qr ha hb hd ca cb cd cB cC cr x y X Y hpt
      hinj hDu hprodX hprodY
  · exact Sec16.card_Gam (αn := 3) (rn := 2) (by norm_num) Sec16.famAllG_3 (hon (by decide))
      (hrn_of (k := 7) (by norm_num)) hm qd qB qC qr ha hb hd ca cb cd cB cC cr x y X Y hpt
      hinj hDu hprodX hprodY
  · exact absurd rfl hR3
  · exact Sec16.card_Gam (αn := 4) (rn := 4) (by norm_num) Sec16.famAllG_4 (hon (by decide))
      (hrn_of (k := 14) (by norm_num)) hm qd qB qC qr ha hb hd ca cb cd cB cC cr x y X Y hpt
      hinj hDu hprodX hprodY
  · exact Sec16.card_Gam (αn := 1) (rn := 5) (by norm_num) Sec16.famAllG_1 (hon (by decide))
      (hrn_of (k := 17) (by norm_num)) hm qd qB qC qr ha hb hd ca cb cd cB cC cr x y X Y hpt
      hinj hDu hprodX hprodY
  · exact Sec16.card_Gam (αn := 5) (rn := 6) (by norm_num) Sec16.famAllG_5 (hon (by decide))
      (hrn_of (k := 21) (by norm_num)) hm qd qB qC qr ha hb hd ca cb cd cB cC cr x y X Y hpt
      hinj hDu hprodX hprodY

/-! ## The count -/

/-- **At most one determinant-unit place** in the inverse chart of the τ-pole rows, for integral
`J, K_sh, R` (Lemma 11.2 (iii), Theorem 11.16). The matrix is `a = 1 + h² d`, `b = h d` with
`‖h‖ ≤ 1/7` and `0 < ‖d‖ < 1`; `hZ` is the congruence of Lemma 11.15 (b) on the curve
`X + Y + 1 = 0`. -/
theorem unit_card_int {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {a b d B C r h : C7} (qb : Lemma223.IsRat b) (qd : Lemma223.IsRat d)
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (hab : a = 1 + h * h * d) (hbd : b = h * d) (hh : ‖h‖ ≤ 7⁻¹) (cd : ‖d‖ < 1) (hd0 : d ≠ 0)
    (iB : ‖B‖ ≤ 1) (iC : ‖C‖ ≤ 1) (ir : ‖r‖ ≤ 1) (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1)
    (hprodX : ‖∏ i, X i - 1‖ < 1 ∨ ‖∏ i, X i + 1‖ < 1)
    (hprodY : ‖∏ i, (1 + Y i) - 1‖ < 1 ∨ ‖∏ i, (1 + Y i) + 1‖ < 1)
    (hZ : ∀ i, ‖X i + Y i + 1‖ < 1 → ‖X i + Y i + 1‖ < ‖d‖) :
    Fintype.card ι ≤ 1 := by
  -- the matrix is close to `(1, 0, 0)`
  have hh1 : ‖h‖ < 1 := lt_of_le_of_lt hh (by norm_num)
  have h7 : ‖((7 : ℕ) : C7)‖ = 7⁻¹ := by rw [Nat.cast_ofNat, C7.norm_seven]
  have nb : ‖b‖ = ‖h‖ * ‖d‖ := by rw [hbd, norm_mul]
  have na : ‖a - 1‖ = ‖h‖ * ‖h‖ * ‖d‖ := by
    have e : a - 1 = h * h * d := by
      rw [hab]
      ring
    rw [e, norm_mul, norm_mul]
  have cb7 : ‖b‖ < ‖((7 : ℕ) : C7)‖ := by
    rw [nb, h7]
    have h1 : ‖h‖ * ‖d‖ ≤ 7⁻¹ * ‖d‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    have h2 : (7⁻¹ : ℝ) * ‖d‖ < 7⁻¹ * 1 := mul_lt_mul_of_pos_left cd (by norm_num)
    linarith
  have ca7 : ‖a - 1‖ < ‖((7 : ℕ) : C7)‖ := by
    rw [na, h7]
    have h0 : ‖h‖ * ‖h‖ ≤ 7⁻¹ * 1 := mul_le_mul hh hh1.le (norm_nonneg _) (by norm_num)
    have h1 : ‖h‖ * ‖h‖ * ‖d‖ ≤ 7⁻¹ * 1 * ‖d‖ := mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
    have h2 : (7⁻¹ : ℝ) * 1 * ‖d‖ < 7⁻¹ * 1 * 1 := mul_lt_mul_of_pos_left cd (by norm_num)
    linarith
  have cb1 : ‖b‖ < 1 := lt_trans cb7 Sec16.seven_lt
  have ca1 : ‖a - 1‖ < 1 := lt_trans ca7 Sec16.seven_lt
  have ca' : ‖a - ((1 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_one]
    exact ca1
  have cb' : ‖b - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact cb1
  have cd' : ‖d - ((0 : ℕ) : C7)‖ < 1 := by
    rw [Nat.cast_zero, sub_zero]
    exact cd
  -- the residues of the shifts and of the scalar
  obtain ⟨J0, hJ0, cJ⟩ := Lemma223.res_rat qB iB
  obtain ⟨K0, hK0, cK⟩ := Lemma223.res_rat qC iC
  obtain ⟨R0, hR0, cR⟩ := Lemma223.res_rat qr ir
  rcases cls_spec hJ0 hK0 hR0 with hex | ⟨rfl, hKJ⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, hR3⟩
  · -- not a curve fibre
    by_cases hnf : TPoleCen.normFib J0 K0 R0 = true
    · -- the eight fibres with a quadratic point: the norm of `X`
      have hnf' := hnf
      simp only [TPoleCen.normFib, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hnf'
      obtain ⟨⟨hJ34, hK01⟩, hR24⟩ := hnf'
      rcases hR24 with rfl | rfl
      · have h0 := TPoleCen.no_place_53 (a0 := 1) (b0 := 0) (d0 := 0) hm ha hb hd hJ34 hK01
          ca' cb' cd' cJ cK cR TPoleCen.matn100_2 x y X Y hpt hinj hDu hprodX
        exact le_trans h0.le (Nat.zero_le 1)
      · have h0 := TPoleCen.no_place_45 (a0 := 1) (b0 := 0) (d0 := 0) hm ha hb hd hJ34 hK01
          ca' cb' cd' cJ cK cR TPoleCen.matn100_4 x y X Y hpt hinj hDu hprodX
        exact le_trans h0.le (Nat.zero_le 1)
    · -- the census with the bound one
      exact TPoleCen.du_cardu (a0 := 1) (b0 := 0) (d0 := 0) hm ha hb hd hJ0 hK0 hR0 ca' cb'
        cd' cJ cK cR TPoleCen.matu100 hex (Bool.eq_false_iff.mpr hnf) x y X Y hpt hinj hDu
  · -- the line family
    obtain ⟨cn, hmem⟩ := fibs9_line hJ0 hKJ
    obtain ⟨hc0, hchk⟩ := TPoleCur.fibs9_spec hmem
    have cR3 : ‖r - 3‖ < 1 := by
      have hc3 := cR
      rw [Nat.cast_ofNat] at hc3
      exact hc3
    have hZ' : ∀ i, ‖X i + Y i + 1‖ < ‖d‖ := fun i =>
      hZ i (TPoleCur.on_curveT hc0 hchk ca1 cb1 cd cJ cK cR3 (hpt i).uX (hpt i).uX1 (hpt i).uY
        (hpt i).uY1 (hDu i) (hpt i).h1 (hpt i).hl)
    have hab' : a = 1 + h * b := by
      rw [hab, hbd]
      ring
    exact TPoleCur.card_TL hm qb qd qB qC qr ha hb hd hab' hh1 cb1 cd hd0 hJ0 cJ
      (line_cC hKJ cJ cK) (cr12 cR) x y X Y hpt hinj hDu hZ'
  · -- the isolated fibre `(3, 1, 3)`
    have hmem : (3, 1, 3) ∈ TPoleCur.fibs9 := by decide
    obtain ⟨hc0, hchk⟩ := TPoleCur.fibs9_spec hmem
    have cR3 : ‖r - 3‖ < 1 := by
      have hc3 := cR
      rw [Nat.cast_ofNat] at hc3
      exact hc3
    have hZ' : ∀ i, ‖X i + Y i + 1‖ < ‖d‖ := fun i =>
      hZ i (TPoleCur.on_curveT hc0 hchk ca1 cb1 cd cJ cK cR3 (hpt i).uX (hpt i).uX1 (hpt i).uY
        (hpt i).uY1 (hDu i) (hpt i).h1 (hpt i).hl)
    exact TPoleCur.card_TI TPoleCur.famAllZ_TI3 hm qd qB qC qr ha hb hd hab hbd hh1 cd hd0
      (cB_neg_half cJ) (cC_one cK) (cr12 cR) x y X Y hpt hinj hDu hZ'
  · -- the isolated fibre `(4, 0, 3)`
    have hmem : (4, 0, 3) ∈ TPoleCur.fibs9 := by decide
    obtain ⟨hc0, hchk⟩ := TPoleCur.fibs9_spec hmem
    have cR3 : ‖r - 3‖ < 1 := by
      have hc3 := cR
      rw [Nat.cast_ofNat] at hc3
      exact hc3
    have hZ' : ∀ i, ‖X i + Y i + 1‖ < ‖d‖ := fun i =>
      hZ i (TPoleCur.on_curveT hc0 hchk ca1 cb1 cd cJ cK cR3 (hpt i).uX (hpt i).uX1 (hpt i).uY
        (hpt i).uY1 (hDu i) (hpt i).h1 (hpt i).hl)
    exact TPoleCur.card_TI TPoleCur.famAllZ_TI4 hm qd qB qC qr ha hb hd hab hbd hh1 cd hd0
      (cB_half cJ) (cC_zero cK) (cr12 cR) x y X Y hpt hinj hDu hZ'
  · -- the gamma fibres `(0, 4, R̄)`, `R̄ ≠ 3`
    have cB0 : ‖B‖ < 1 := by
      have hcj := cJ
      rw [Nat.cast_zero, sub_zero] at hcj
      exact hcj
    have cCh : ‖C - 1 / 2‖ < 1 := Sec16.lt_of_two cK Sec16.four_half
    exact gam_all hR0 hR3 hm qd qB qC qr ha hb hd ca7 cb7 cd cB0 cCh cR x y X Y hpt hinj hDu
      hprodX hprodY

end NahmDR.TPoleUnit
