import NahmDR.Sec16HRep
import NahmDR.Sec16HS0
import NahmDR.Sec16HS4
import NahmDR.Sec16HS3
import NahmDR.Sec16HS3d

/-!
# Lemma 16.1 at the half-shift representatives

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 16.1 and
16.3. The representatives `(0, 0, 0, 4, 4, r̄)` with `r̄ = 0, 4` (no zero image) and `r̄ = 3`
(the curve `X + Y = 0`, one flat direction, resolved at the second normal order).

* `card_HS`: at `(0, 0, 0, 4, 4, r̄)` with the base point `r₀` and `α = 24 r₀ - 2` a unit, at most
  four determinant-unit places.
* `card_HS3`: at `(0, 0, 0, 4, 4, 3)`, at most four determinant-unit places: at the first normal
  order outside the flat direction; on the flat direction no place at all.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Univ5 NahmDR.Top5 NahmDR.Deriv7 NahmDR.Chart1 NahmDR.Cen22 NahmDR.Trunc22
  NahmDR.FlatExtra NahmDR.FPoly

namespace NahmDR.Sec16

/-! ## Small facts -/

theorem normOneAddSmall {s : C7} (h : ‖s‖ < 1) : ‖1 + s‖ = 1 := by
  have h1 : ‖1 + s‖ ≤ 1 := by
    have := C7.isNonarchimedean 1 s
    rw [norm_one] at this
    exact this.trans (max_le le_rfl h.le)
  have h2 : 1 ≤ ‖1 + s‖ := by
    by_contra hlt
    push_neg at hlt
    have := C7.isNonarchimedean (1 + s) (-s)
    rw [add_neg_cancel_right, norm_one, norm_neg] at this
    have h3 : (1 : ℝ) < 1 := lt_of_le_of_lt this (max_lt hlt h)
    exact lt_irrefl _ h3
  exact le_antisymm h1 h2

/-- On `α XY + X + Y ≡ 0` (`α` a unit, `X, Y` integral), `T = 1 + αX` is a unit. -/
theorem unit_T {α X Y : C7} (hα : ‖α‖ = 1) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (hG : ‖α * X * Y + X + Y‖ < 1) : ‖1 + α * X‖ = 1 := by
  have e : (1 + α * X) * (1 + α * Y) = 1 + α * (α * X * Y + X + Y) := by ring
  have hs : ‖α * (α * X * Y + X + Y)‖ < 1 := by
    rw [norm_mul, hα, one_mul]
    exact hG
  have hp : ‖1 + α * X‖ * ‖1 + α * Y‖ = 1 := by
    rw [← norm_mul, e]
    exact normOneAddSmall hs
  have le1 : ∀ Z : C7, ‖Z‖ ≤ 1 → ‖1 + α * Z‖ ≤ 1 := by
    intro Z hZ
    have := C7.isNonarchimedean 1 (α * Z)
    rw [norm_one, norm_mul, hα, one_mul] at this
    exact this.trans (max_le le_rfl hZ)
  have h1 := le1 X hX
  have h2 := le1 Y hY
  nlinarith [norm_nonneg (1 + α * X), norm_nonneg (1 + α * Y)]

/-- The transverse coordinate on `α XY + X + Y = 0`. -/
theorem om_A {α X Y : C7} (hα0 : α ≠ 0) (h0 : 1 + α * X ≠ 0) (h1 : ‖1 + α * X‖ = 1) :
    ‖Y - ((1 + α * X)⁻¹ - 1) / α‖ = ‖α * X * Y + X + Y‖ := by
  have e : (1 + α * X)⁻¹ * (α * X * Y + X + Y) = Y - ((1 + α * X)⁻¹ - 1) / α := by
    field_simp
    ring
  rw [← e, norm_mul, norm_inv, h1, inv_one, one_mul]

theorem four_half : ‖((4 : ℕ) : C7) - 1 / 2‖ < 1 := by
  have e : ((4 : ℕ) : C7) - 1 / 2 = 7 * 2⁻¹ := by
    push_cast
    ring
  rw [e, norm_mul, norm_inv, C7.norm_seven, C7.norm_two, inv_one, mul_one]
  norm_num

theorem three_twelfth : ‖((3 : ℕ) : C7) - 1 / 12‖ < 1 := by
  have e : ((3 : ℕ) : C7) - 1 / 12 = 7 * 5 * 12⁻¹ := by
    push_cast
    ring
  have h5 : ‖(5 : C7)‖ ≤ 1 := by
    have h := TPoint.norm_nat_le_one 5
    simpa using h
  rw [e, norm_mul, norm_mul, norm_inv, C7.norm_seven, C7.norm_twelve, inv_one, mul_one]
  calc (7 : ℝ)⁻¹ * ‖(5 : C7)‖ ≤ 7⁻¹ * 1 := mul_le_mul_of_nonneg_left h5 (by norm_num)
    _ < 1 := by norm_num

/-- `‖z‖ < 1` from `‖z - n‖ < 1` and `‖n - m‖ < 1`, and similar. -/
theorem lt_of_two {z p q : C7} (h1 : ‖z - p‖ < 1) (h2 : ‖p - q‖ < 1) : ‖z - q‖ < 1 := by
  have e : z - q = (z - p) + (p - q) := by ring
  rw [e]
  exact nlt_add h1 h2

/-- **The second normal order**: from the residue `c` of `z / 7`, `‖z - 7c‖ ≤ ‖49‖`. -/
theorem depth2_bound {z : C7} (hq : Lemma223.IsRat z) {c : ℕ}
    (k : ‖z / ((7 : ℕ) : C7) - (c : C7)‖ < 1) : ‖z - 7 * (c : C7)‖ ≤ ‖((49 : ℕ) : C7)‖ := by
  have h7 : ((7 : ℕ) : C7) ≠ 0 := seven_ne
  have q' : Lemma223.IsRat (z / ((7 : ℕ) : C7) - (c : C7)) := by
    have h := (hq.mul (isRat_nat 7).inv).sub (isRat_nat c)
    rwa [← div_eq_mul_inv] at h
  have hb := rat_small_le q' k
  have e : z - 7 * (c : C7) = ((7 : ℕ) : C7) * (z / ((7 : ℕ) : C7) - (c : C7)) := by
    rw [mul_sub, Norm22.sc_div h7, Nat.cast_ofNat]
  have e49 : ((49 : ℕ) : C7) = ((7 : ℕ) : C7) * ((7 : ℕ) : C7) := by norm_num
  rw [e, e49, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

theorem sevenSq_lt : ‖((49 : ℕ) : C7)‖ < 1 := by
  have e49 : ((49 : ℕ) : C7) = ((7 : ℕ) : C7) * ((7 : ℕ) : C7) := by norm_num
  rw [e49, norm_mul]
  have h := seven_lt
  have h0 := norm_nonneg ((7 : ℕ) : C7)
  nlinarith

/-! ## No zero image: `α` a unit -/

/-- **At most four places at `(0, 0, 0, 4, 4, r̄)`** with the base point `r₀ ≡ r̄` and
`α = 24 r₀ - 2 ≡ ᾱ ≠ 0`: the census of the rows `1, 2, 3` at the first normal order, every
direction checked (`famAllH 7 true (famHS r₀) [] 4`). -/
theorem card_HS {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {r0 : ℚ} {r0c αc : C7} (hr0 : algebraMap ℚ C7 r0 = r0c) (hα : 24 * r0c - 2 = αc)
    (hall : famAllH 7 true (famHS r0) [] 4 = true)
    {αn rn : ℕ} (hαn : (αn : ZMod 7) ≠ 0) (hαc : ‖αc - (αn : C7)‖ < 1)
    (hrn : ‖(rn : C7) - r0c‖ < 1)
    {c : ZMod 7} (hc : c ≠ 0) (hon : onCurveH 4 4 rn c (gA (αn : ZMod 7)) = true)
    {a b d B C r : C7} (qa : Lemma223.IsRat a) (qb : Lemma223.IsRat b) (qd : Lemma223.IsRat d)
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (ca : ‖a‖ < 1) (cb : ‖b‖ < 1) (cd : ‖d‖ < 1) (cB : ‖B - ((4 : ℕ) : C7)‖ < 1)
    (cC : ‖C - ((4 : ℕ) : C7)‖ < 1) (cr : ‖r - (rn : C7)‖ < 1) (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) :
    Fintype.card ι ≤ 4 := by
  classical
  have hchk := famChkU_of_allH hall
  have hfib := fibChkH_of_allH hall
  -- `α` is a unit
  have rα : Kap14.RK (Kap14.φκ (αn : ZMod 7)) αc := Kap14.RK.digit hαc
  have hα1 : ‖αc‖ = 1 := by
    have hn : Kap14.φκ (αn : ZMod 7) ≠ 0 := fun h =>
      hαn ((ZMod.castHom_injective Kap14.κ7) (h.trans (map_zero Kap14.φκ).symm))
    have hle := rα.norm_le
    by_contra hne
    exact hn (rα.eq_zero_iff.mpr (lt_of_le_of_ne hle hne))
  have hα0 : αc ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα1
    exact zero_ne_one hα1
  -- the residue point lies on the curve
  have hG : ∀ i, ‖αc * X i * Y i + X i + Y i‖ < 1 := fun i =>
    on_curveA hc hon hαc ca cb cd cB cC cr (hpt i).uX (hpt i).uX1 (hpt i).uY (hpt i).uY1
      (hDu i) (hpt i).h1 (hpt i).hl
  -- the normal coordinates, their bounds and residues
  have qh : Lemma223.IsRat (1 / 2 : C7) := ⟨1 / 2, by norm_num⟩
  have qr0 : Lemma223.IsRat r0c := ⟨r0, by rw [← hr0]; exact (eq_ratCast (algebraMap ℚ C7) r0).symm⟩
  have sB : ‖B - 1 / 2‖ < 1 := lt_of_two cB four_half
  have sC : ‖C - 1 / 2‖ < 1 := lt_of_two cC four_half
  have sr : ‖r - r0c‖ < 1 := lt_of_two cr hrn
  obtain ⟨b1, c1, hc1, k1⟩ := scaled_res qb cb
  obtain ⟨b2, c2, hc2, k2⟩ := scaled_res qd cd
  obtain ⟨b3, c3, hc3, k3⟩ := scaled_res (qB.sub qh) sB
  obtain ⟨b4, -⟩ := scaled_res (qr.sub qr0) sr
  obtain ⟨b5, c5, hc5, k5⟩ := scaled_res (qC.sub qh) sC
  obtain ⟨b6, c6, hc6, k6⟩ := scaled_res qa ca
  have hc7 : ∀ x ∈ [c1, c2, c3, c5, c6], x < 7 := by
    intro x hx
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc5
    · exact hc6
  have hfl : [c1, c2, c3, c5, c6] ∉ ([] : List (List ℕ)) := by simp
  -- the census at each place
  have hpl : ∀ i, ∃ rad : FPoly.FP, finH true 7 (famHS r0) [c1, c2, c3, c5, c6] = some rad ∧
      rad.length ≤ 4 + 1 ∧ fzero rad = false ∧ ‖hornerC (1 + αc * X i) rad‖ < 1 := by
    intro i
    have P := hpt i
    have hT : ‖1 + αc * X i‖ = 1 := unit_T hα1 P.uX.le P.uY.le (hG i)
    have hT0 : 1 + αc * X i ≠ 0 := by
      intro h
      rw [h, norm_zero] at hT
      exact zero_ne_one hT
    have hTW : (1 + αc * X i) * (1 + αc * X i)⁻¹ = 1 := mul_inv_cancel₀ hT0
    have hOm : ‖Y i - ((1 + αc * X i)⁻¹ - 1) / αc‖ < 1 := by
      rw [om_A hα0 hT0 hT]
      exact hG i
    have hU : ∀ v : ℕ → C7, v 0 = 1 + αc * X i → ‖eval v (Norm22.unit1 true)‖ = 1 := by
      intro v hv
      rw [Norm22.eval_unit1_true, hv, add_sub_cancel_left, norm_mul, hα1, one_mul]
      exact P.uX
    obtain ⟨hP1, hPj⟩ := psi_eqsX P
    exact place_rootH (dual := true) (uv := 7) (by norm_num) seven_lt hchk hfib
      (fun s v1 v2 v3 v4 v5 v6 v7 =>
        rep_HS hr0 hα hα0 (X i) (Y i) (1 + αc * X i)⁻¹ s v1 v2 v3 v4 v5 v6 v7 ((7 : ℕ) : C7)
          a b d B C r)
      hTW hT hU hOm b1 b2 b3 b4 b5 b6 k1 k2 k3 k5 k6 hc7 hfl (hDu i) hP1 hPj
  -- the count
  by_cases hι : Nonempty ι
  · obtain ⟨i0⟩ := hι
    obtain ⟨rad, hrad, hlen, hz, -⟩ := hpl i0
    have hroot : ∀ i, BPoly.ev1 Kap14.φκ (Kap14.res (1 + αc * X i)) rad = 0 := by
      intro i
      obtain ⟨rad', hrad', -, -, hsm'⟩ := hpl i
      have e : rad' = rad := Option.some.inj (hrad'.symm.trans hrad)
      rw [e] at hsm'
      exact root_of_small (unit_T hα1 (hpt i).uX.le (hpt i).uY.le (hG i)).le hsm'
    have hres : Function.Injective fun i => Kap14.res (1 + αc * X i) := by
      intro i j hij
      have P := hpt i
      have Q := hpt j
      obtain ⟨nXX, nYY⟩ := pair_A hα1 (unit_T hα1 Q.uX.le Q.uY.le (hG j))
        (unit_T hα1 P.uX.le P.uY.le (hG i)) (hG j) (hG i) hij.symm
      have dx : x j - x i = (X j - X i) * (1 - x i) * (1 - x j) := by
        linear_combination (-(1 - x i)) * Q.hXx + (1 - x j) * P.hXx
      have dy : y j - y i = (Y j - Y i) * (1 - y i) * (1 - y j) := by
        linear_combination (-(1 - y i)) * Q.hYy + (1 - y j) * P.hYy
      have ndx : ‖x j - x i‖ < 1 := by
        rw [dx, norm_mul, norm_mul, P.u1x, Q.u1x, mul_one, mul_one]
        exact nXX
      have ndy : ‖y j - y i‖ < 1 := by
        rw [dy, norm_mul, norm_mul, P.u1y, Q.u1y, mul_one, mul_one]
        exact nYY
      obtain ⟨ex, ey⟩ := Unit22.unit_unique hm ha hb hd P.ux P.u1x P.uy P.u1y P.hXx P.hYy
        P.E1 P.E2 Q.E1 Q.E2 (hDu i) ndx ndy
      exact (hinj j i ex ey).symm
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hres]
    calc (Finset.univ.image fun i => Kap14.res (1 + αc * X i)).card ≤ rad.length - 1 :=
          card_le_roots hz _ fun t ht => by
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
            exact hroot i
      _ ≤ 4 := by omega
  · rw [not_nonempty_iff] at hι
    have h0 : Fintype.card ι = 0 := Fintype.card_eq_zero
    omega

/-! ## The curve `X + Y = 0` -/

/-- **No place on the flat direction** of `(0, 0, 0, 4, 4, 3)`: at the second normal order the
third row is a unit. -/
theorem none_HS3 {m : ℕ} {α β δ : ℤ} {a b d B C r x y X Y : C7} {er : ℕ} (her : er < 7)
    (qa : Lemma223.IsRat a) (qb : Lemma223.IsRat b) (qd : Lemma223.IsRat d)
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (P : Asm22.PtFacts a b d B C r m α β δ x y X Y) (hD : ‖hessDet a b d X Y‖ = 1)
    (hG : ‖X + Y‖ < 1)
    (k1 : ‖b / ((7 : ℕ) : C7) - ((6 : ℕ) : C7)‖ < 1)
    (k2 : ‖d / ((7 : ℕ) : C7) - ((1 : ℕ) : C7)‖ < 1)
    (k3 : ‖(B - 1 / 2) / ((7 : ℕ) : C7) - ((2 : ℕ) : C7)‖ < 1)
    (k4 : ‖(r - 1 / 12) / ((7 : ℕ) : C7) - (er : C7)‖ < 1)
    (k5 : ‖(C - 1 / 2) / ((7 : ℕ) : C7) - ((2 : ℕ) : C7)‖ < 1)
    (k6 : ‖a / ((7 : ℕ) : C7) - ((1 : ℕ) : C7)‖ < 1) : False := by
  have hall := List.all_eq_true.mp famAll3_HS3d er (List.mem_range.mpr her)
  have hchk := famChkU_of_all3 hall
  have h3 := unit3Chk_of_all3 hall
  have qh : Lemma223.IsRat (1 / 2 : C7) := ⟨1 / 2, by norm_num⟩
  have q12 : Lemma223.IsRat (1 / 12 : C7) := ⟨1 / 12, by norm_num⟩
  -- the normal coordinates at the second order
  have b1 := depth2_bound qb k1
  have b2 := depth2_bound qd k2
  have b3 := depth2_bound (qB.sub qh) k3
  have b4 := depth2_bound (qr.sub q12) k4
  have b5 := depth2_bound (qC.sub qh) k5
  have b6 := depth2_bound qa k6
  have eB : B - algebraMap ℚ C7 (1 / 2 + 7 * ((2 : ℕ) : ℚ)) = B - 1 / 2 - 7 * ((2 : ℕ) : C7) := by
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, map_natCast]
    ring
  have eC : C - algebraMap ℚ C7 (1 / 2 + 7 * ((2 : ℕ) : ℚ)) = C - 1 / 2 - 7 * ((2 : ℕ) : C7) := by
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, map_natCast]
    ring
  have er' : r - algebraMap ℚ C7 (1 / 12 + 7 * (er : ℚ)) = r - 1 / 12 - 7 * (er : C7) := by
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, map_natCast]
    ring
  -- the chart: `T = X`, `W = 1/X`
  have hX0 : X ≠ 0 := by
    intro e
    have h := P.uX
    rw [e, norm_zero] at h
    exact zero_ne_one h
  have hTW : X * X⁻¹ = 1 := mul_inv_cancel₀ hX0
  have hU : ∀ v : ℕ → C7, v 0 = X → ‖eval v (Norm22.unit1 false)‖ = 1 := by
    intro v hv
    rw [Norm22.eval_unit1_false, hv, add_comm]
    exact P.uX1
  have hOm : ‖Y - (-X + 7 * ((3 * er % 7 : ℕ) : C7) * X ^ 2)‖ < 1 := by
    have e : Y - (-X + 7 * ((3 * er % 7 : ℕ) : C7) * X ^ 2) =
        (X + Y) + -(((7 : ℕ) : C7) * (((3 * er % 7 : ℕ) : C7) * X ^ 2)) := by
      push_cast
      ring
    rw [e]
    refine nlt_add hG ?_
    rw [norm_neg, norm_mul]
    have h1 : ‖((3 * er % 7 : ℕ) : C7) * X ^ 2‖ ≤ 1 := by
      rw [norm_mul, norm_pow, P.uX, one_pow, mul_one]
      exact TPoint.norm_nat_le_one _
    calc ‖((7 : ℕ) : C7)‖ * ‖((3 * er % 7 : ℕ) : C7) * X ^ 2‖ ≤ ‖((7 : ℕ) : C7)‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact seven_lt
  obtain ⟨hP1, hPj⟩ := psi_eqsX P
  refine place_noneH (dual := false) (uv := 49) (by norm_num) sevenSq_lt hchk h3
    (fun s v1 v2 v3 v4 v5 v6 v7 =>
      rep_HS3 1 6 1 2 2 er (3 * er % 7) X Y X⁻¹ s v1 v2 v3 v4 v5 v6 v7 ((49 : ℕ) : C7) a b d B C r)
    hTW P.uX hU hOm b1 b2 (by rw [eB]; exact b3) (by rw [er']; exact b4)
    (by rw [eC]; exact b5) b6 hD hP1 hPj

/-- **At most four places at `(0, 0, 0, 4, 4, 3)`** (the curve `X + Y = 0`): outside the flat
direction the census of the first normal order; on it, no place (`none_HS3`). -/
theorem card_HS3 {ι : Type*} [Fintype ι] {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {c : ZMod 7} (hc : c ≠ 0) (hon : onCurveH 4 4 3 c (gA ((0 : ℕ) : ZMod 7)) = true)
    {a b d B C r : C7} (qa : Lemma223.IsRat a) (qb : Lemma223.IsRat b) (qd : Lemma223.IsRat d)
    (qB : Lemma223.IsRat B) (qC : Lemma223.IsRat C) (qr : Lemma223.IsRat r)
    (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (ca : ‖a‖ < 1) (cb : ‖b‖ < 1) (cd : ‖d‖ < 1) (cB : ‖B - ((4 : ℕ) : C7)‖ < 1)
    (cC : ‖C - ((4 : ℕ) : C7)‖ < 1) (cr : ‖r - ((3 : ℕ) : C7)‖ < 1) (x y X Y : ι → C7)
    (hpt : ∀ i, Asm22.PtFacts a b d B C r m α β δ (x i) (y i) (X i) (Y i))
    (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (hDu : ∀ i, ‖hessDet a b d (X i) (Y i)‖ = 1) :
    Fintype.card ι ≤ 4 := by
  classical
  have hall := famAllH_HS3
  have hchk := famChkU_of_allH hall
  have hfib := fibChkH_of_allH hall
  have z0 : ‖((0 : ℕ) : C7) - ((0 : ℕ) : C7)‖ < 1 := by
    rw [sub_self, norm_zero]
    exact zero_lt_one
  have hG : ∀ i, ‖X i + Y i‖ < 1 := by
    intro i
    have h := on_curveA hc hon z0 ca cb cd cB cC cr (hpt i).uX (hpt i).uX1 (hpt i).uY
      (hpt i).uY1 (hDu i) (hpt i).h1 (hpt i).hl
    rw [Nat.cast_zero, zero_mul, zero_mul, zero_add] at h
    exact h
  -- the normal coordinates at the first order
  have qh : Lemma223.IsRat (1 / 2 : C7) := ⟨1 / 2, by norm_num⟩
  have q12 : Lemma223.IsRat (1 / 12 : C7) := ⟨1 / 12, by norm_num⟩
  have sB : ‖B - 1 / 2‖ < 1 := lt_of_two cB four_half
  have sC : ‖C - 1 / 2‖ < 1 := lt_of_two cC four_half
  have sr : ‖r - 1 / 12‖ < 1 := lt_of_two cr three_twelfth
  obtain ⟨b1, c1, hc1, k1⟩ := scaled_res qb cb
  obtain ⟨b2, c2, hc2, k2⟩ := scaled_res qd cd
  obtain ⟨b3, c3, hc3, k3⟩ := scaled_res (qB.sub qh) sB
  obtain ⟨b4, c4, hc4, k4⟩ := scaled_res (qr.sub q12) sr
  obtain ⟨b5, c5, hc5, k5⟩ := scaled_res (qC.sub qh) sC
  obtain ⟨b6, c6, hc6, k6⟩ := scaled_res qa ca
  by_cases hfl : [c1, c2, c3, c5, c6] ∈ flat3
  · -- the flat direction: no place
    have e : [c1, c2, c3, c5, c6] = [6, 1, 2, 2, 1] := by
      simpa [flat3] using hfl
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    by_cases hι : Nonempty ι
    · obtain ⟨i⟩ := hι
      exact (none_HS3 hc4 qa qb qd qB qC qr (hpt i) (hDu i) (hG i) k1 k2 k3 k4 k5 k6).elim
    · rw [not_nonempty_iff] at hι
      have h0 : Fintype.card ι = 0 := Fintype.card_eq_zero
      omega
  · have hc7 : ∀ x ∈ [c1, c2, c3, c5, c6], x < 7 := by
      intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hc1
      · exact hc2
      · exact hc3
      · exact hc5
      · exact hc6
    have e0 : ∀ z : C7, z - 7 * ((0 : ℕ) : C7) = z := by
      intro z
      rw [Nat.cast_zero, mul_zero, sub_zero]
    have eB : ∀ z : C7, z - algebraMap ℚ C7 (1 / 2 + 7 * ((0 : ℕ) : ℚ)) = z - 1 / 2 := by
      intro z
      simp only [Nat.cast_zero, mul_zero, add_zero, map_div₀, map_one, map_ofNat]
    have er' : r - algebraMap ℚ C7 (1 / 12 + 7 * ((0 : ℕ) : ℚ)) = r - 1 / 12 := by
      simp only [Nat.cast_zero, mul_zero, add_zero, map_div₀, map_one, map_ofNat]
    have hpl : ∀ i, ∃ rad : FPoly.FP,
        finH false 7 (famHS3 0 0 0 0 0 0 0) [c1, c2, c3, c5, c6] = some rad ∧
          rad.length ≤ 4 + 1 ∧ fzero rad = false ∧ ‖hornerC (X i) rad‖ < 1 := by
      intro i
      have P := hpt i
      have hX0 : X i ≠ 0 := by
        intro e
        have h := P.uX
        rw [e, norm_zero] at h
        exact zero_ne_one h
      have hTW : X i * (X i)⁻¹ = 1 := mul_inv_cancel₀ hX0
      have hU : ∀ v : ℕ → C7, v 0 = X i → ‖eval v (Norm22.unit1 false)‖ = 1 := by
        intro v hv
        rw [Norm22.eval_unit1_false, hv, add_comm]
        exact P.uX1
      have hOm : ‖Y i - (-X i + 7 * ((0 : ℕ) : C7) * X i ^ 2)‖ < 1 := by
        rw [Nat.cast_zero, mul_zero, zero_mul, add_zero, sub_neg_eq_add, add_comm]
        exact hG i
      obtain ⟨hP1, hPj⟩ := psi_eqsX P
      exact place_rootH (dual := false) (uv := 7) (by norm_num) seven_lt hchk hfib
        (fun s v1 v2 v3 v4 v5 v6 v7 =>
          rep_HS3 0 0 0 0 0 0 0 (X i) (Y i) (X i)⁻¹ s v1 v2 v3 v4 v5 v6 v7 ((7 : ℕ) : C7)
            a b d B C r)
        hTW P.uX hU hOm (by rw [e0]; exact b1) (by rw [e0]; exact b2)
        (by rw [eB]; exact b3) (by rw [er']; exact b4) (by rw [eB]; exact b5)
        (by rw [e0]; exact b6) (by rw [e0]; exact k1) (by rw [e0]; exact k2)
        (by rw [eB]; exact k3) (by rw [eB]; exact k5) (by rw [e0]; exact k6) hc7 hfl (hDu i)
        hP1 hPj
    by_cases hι : Nonempty ι
    · obtain ⟨i0⟩ := hι
      obtain ⟨rad, hrad, hlen, hz, -⟩ := hpl i0
      have hroot : ∀ i, BPoly.ev1 Kap14.φκ (Kap14.res (X i)) rad = 0 := by
        intro i
        obtain ⟨rad', hrad', -, -, hsm'⟩ := hpl i
        have e : rad' = rad := Option.some.inj (hrad'.symm.trans hrad)
        rw [e] at hsm'
        exact root_of_small (hpt i).uX.le hsm'
      have hres : Function.Injective fun i => Kap14.res (X i) := by
        intro i j hij
        have P := hpt i
        have Q := hpt j
        have nXX : ‖X j - X i‖ < 1 := Kap14.close_of_res Q.uX.le P.uX.le hij.symm
        have nYY : ‖Y j - Y i‖ < 1 := by
          have e : Y j - Y i = (X j + Y j) + -(X i + Y i) + -(X j - X i) := by ring
          rw [e]
          exact nlt_add (nlt_add (hG j) (by rw [norm_neg]; exact hG i))
            (by rw [norm_neg]; exact nXX)
        have dx : x j - x i = (X j - X i) * (1 - x i) * (1 - x j) := by
          linear_combination (-(1 - x i)) * Q.hXx + (1 - x j) * P.hXx
        have dy : y j - y i = (Y j - Y i) * (1 - y i) * (1 - y j) := by
          linear_combination (-(1 - y i)) * Q.hYy + (1 - y j) * P.hYy
        have ndx : ‖x j - x i‖ < 1 := by
          rw [dx, norm_mul, norm_mul, P.u1x, Q.u1x, mul_one, mul_one]
          exact nXX
        have ndy : ‖y j - y i‖ < 1 := by
          rw [dy, norm_mul, norm_mul, P.u1y, Q.u1y, mul_one, mul_one]
          exact nYY
        obtain ⟨ex, ey⟩ := Unit22.unit_unique hm ha hb hd P.ux P.u1x P.uy P.u1y P.hXx P.hYy
          P.E1 P.E2 Q.E1 Q.E2 (hDu i) ndx ndy
        exact (hinj j i ex ey).symm
      rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hres]
      calc (Finset.univ.image fun i => Kap14.res (X i)).card ≤ rad.length - 1 :=
            card_le_roots hz _ fun t ht => by
              obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
              exact hroot i
        _ ≤ 4 := by omega
    · rw [not_nonempty_iff] at hι
      have h0 : Fintype.card ι = 0 := Fintype.card_eq_zero
      omega

end NahmDR.Sec16
