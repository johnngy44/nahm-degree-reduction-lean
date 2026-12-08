import NahmDR.Cen14JDefs
import NahmDR.Val14

/-!
# The jet census at one configuration: from the checks to statements (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
Generic in the residue ring `S` and the hom `ψ : S → Rk 1`. Given the residue relations
(`Res14.Rg`) between the eighteen census values `J : JV S` and the jets `JC : Val14.Jets` at an
exact centre `H`:

* `cfg_spec`: `cfgOK` gives the facts (F1)–(F6) (`Val14.Facts`), the negation of the conclusion
  of Proposition 14.7 (`Val14.integral`) and the dichotomy `‖H₂‖ < 1 → ‖H₂‖ ≤ 1/7`;
* `mask_spec`: a set bit of `cfgMask` excludes a common root `ζ` of `Q` and
  `P = M₃r'D₂² + ζc(ζ)` modulo the maximal ideal (`res_identity`: the resultant is
  `s₁²Q + (P - AQ)(q₂(s₀ - s₁ζ) - q₁s₁)`).

The census quantities are named (`sD2`, …, `sres`), and `cfgOK_eq`, `cfgMask_eq` unfold the
census to them (`rfl`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Res14 NahmDR.Cen14J NahmDR.Val14

namespace NahmDR.Cfg14

/-! ## The census quantities -/

section Names

variable {S : Type*} [CommRing S] (κ : F7 →+* S) (inv : S → S) (θ : S) (J : JV S)

def sD2 : S := -J.r20 * inv J.r01
def sD3 : S := -(J.r30 + J.r11 * sD2 inv J) * inv J.r01
def sH2 : S := J.j20 + J.j01 * sD2 inv J
def sH3 : S := J.j30 + J.j01 * sD3 inv J + J.j11 * sD2 inv J
def sK2 : S := J.k20 + J.k01 * sD2 inv J
def sT3 : S := J.k30 + J.k01 * sD3 inv J + J.k11 * sD2 inv J
def sV2 : S := J.v20 + J.v01 * sD2 inv J
def sX : S := J.m2 * sT3 inv J - J.m3 * sH3 inv J
def sq1 : S := θ ^ 2 * J.a10
def sq2 : S := κ (qmod 1 (36 / 5)) * θ ^ 4
def sc1 : S := J.k01 * θ ^ 3 * sD2 inv J * inv J.r01 + θ ^ 2 * sV2 inv J
def sc2 : S := κ (qmod 1 (138 / 5)) * θ ^ 4 * J.a10
def sc3 : S := κ (qmod 1 (2652 / 25)) * θ ^ 6
def sA2 : S := sc3 κ θ * inv (sq2 κ θ)
def sA1 : S := (sc2 κ θ J - sA2 κ inv θ * sq1 θ J) * inv (sq2 κ θ)
def sA0 : S := (sc1 inv θ J - sA2 κ inv θ * sH2 inv J - sA1 κ inv θ J * sq1 θ J) * inv (sq2 κ θ)
def ss1 : S := sT3 inv J - sA1 κ inv θ J * sH2 inv J - sA0 κ inv θ J * sq1 θ J
def ss0 (k : ℕ) : S := J.m3 * κ ((k + 1 : ℕ) : F7) * sD2 inv J ^ 2 - sA0 κ inv θ J * sH2 inv J
def sres (k : ℕ) : S :=
  sH2 inv J * ss1 κ inv θ J * ss1 κ inv θ J - sq1 θ J * ss0 κ inv θ J k * ss1 κ inv θ J +
    sq2 κ θ * ss0 κ inv θ J k * ss0 κ inv θ J k

end Names

theorem cfgOK_eq {S : Type*} [CommRing S] [DecidableEq S] (inv : S → S) (J : JV S) :
    cfgOK inv J =
      (decide (J.r20 * inv J.r20 = 1) && decide (J.r01 * inv J.r01 = 1) &&
        decide (J.m2 * inv J.m2 = 1) && decide (J.m3 * inv J.m3 = 1) && decide (J.g3 = 0) &&
        decide (sK2 inv J = 0) &&
        (decide (sH2 inv J * inv (sH2 inv J) = 1) || decide (sH3 inv J = 0) ||
          decide (sT3 inv J = 0) || decide (sX inv J * inv (sX inv J) = 1)) &&
        (decide (sH2 inv J = 0) || decide (sH2 inv J * inv (sH2 inv J) = 1))) := rfl

theorem cfgMask_eq {S : Type*} [CommRing S] [DecidableEq S] (κ : F7 →+* S) (inv : S → S)
    (θ : S) (J : JV S) :
    cfgMask κ inv θ J = (List.range 6).map fun k =>
      decide (sres κ inv θ J k * inv (sres κ inv θ J k) = 1) := rfl

theorem getD_map_range {α : Type*} (f : ℕ → α) {n i : ℕ} (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-! ## The resultant identity -/

/-- `P - AQ = s₀ + s₁ζ` and the resultant `q₀s₁² - q₁s₀s₁ + q₂s₀²` is
`s₁²Q + (P - AQ)(q₂(s₀ - s₁ζ) - q₁s₁)`. -/
theorem res_identity {R : Type*} [CommRing R] {q0 q1 q2 i2 p0 c0 c1 c2 c3 A0 A1 A2 s0 s1 : R}
    (z : R) (h : q2 * i2 = 1) (hA2 : A2 = c3 * i2) (hA1 : A1 = (c2 - A2 * q1) * i2)
    (hA0 : A0 = (c1 - A2 * q0 - A1 * q1) * i2) (hs1 : s1 = c0 - A1 * q0 - A0 * q1)
    (hs0 : s0 = p0 - A0 * q0) :
    q0 * s1 * s1 - q1 * s0 * s1 + q2 * s0 * s0 =
      s1 * s1 * (q0 + q1 * z + q2 * z ^ 2) +
        (p0 + z * (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3) -
            (A0 + A1 * z + A2 * z ^ 2) * (q0 + q1 * z + q2 * z ^ 2)) *
          (q2 * (s0 - s1 * z) - q1 * s1) := by
  have e2 : A2 * q2 = c3 := by rw [hA2, mul_assoc, mul_comm i2, h, mul_one]
  have e1 : A1 * q2 = c2 - A2 * q1 := by rw [hA1, mul_assoc, mul_comm i2, h, mul_one]
  have e0 : A0 * q2 = c1 - A2 * q0 - A1 * q1 := by rw [hA0, mul_assoc, mul_comm i2, h, mul_one]
  have hd : p0 + z * (c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3) -
      (A0 + A1 * z + A2 * z ^ 2) * (q0 + q1 * z + q2 * z ^ 2) = s0 + s1 * z := by
    rw [hs0, hs1]
    linear_combination (-z ^ 2) * e0 + (-z ^ 3) * e1 + (-z ^ 4) * e2
  rw [hd]
  ring

/-! ## The relations at one configuration -/

/-- The residue relations of the eighteen census values. -/
structure JRg {S : Type*} [CommRing S] (ψ : S →+* Rk 1) (J : JV S) (JC : Jets)
    (M2 M3 G3 : C7) : Prop where
  r20 : Rg ψ J.r20 JC.ρ20
  r30 : Rg ψ J.r30 JC.ρ30
  r01 : Rg ψ J.r01 JC.ρ01
  r11 : Rg ψ J.r11 JC.ρ11
  j20 : Rg ψ J.j20 JC.j20
  j30 : Rg ψ J.j30 JC.j30
  j01 : Rg ψ J.j01 JC.j01
  j11 : Rg ψ J.j11 JC.j11
  m2 : Rg ψ J.m2 M2
  a10 : Rg ψ J.a10 JC.α10
  k20 : Rg ψ J.k20 JC.k20
  k30 : Rg ψ J.k30 JC.k30
  k01 : Rg ψ J.k01 JC.k01
  k11 : Rg ψ J.k11 JC.k11
  m3 : Rg ψ J.m3 M3
  g3 : Rg ψ J.g3 G3
  v20 : Rg ψ J.v20 JC.v20
  v01 : Rg ψ J.v01 JC.v01

/-- The semantic side conditions of the jets (Lemma 14.3 and the definitions of `D₂, D₃`). -/
structure JSide (JC : Jets) (M2 M3 G3 : C7) : Prop where
  eD2 : JC.D2 = -JC.ρ20 / JC.ρ01
  eD3 : JC.D3 = -(JC.ρ30 + JC.ρ11 * (-JC.ρ20 / JC.ρ01)) / JC.ρ01
  j00 : JC.j00 = 7 * M2
  j10 : ‖JC.j10‖ ≤ 7⁻¹
  α00 : ‖JC.α00‖ ≤ 7⁻¹
  k00 : JC.k00 = 7 * M3
  k10 : ∃ dq M31 : C7, ‖dq‖ ≤ 1 ∧ ‖M31‖ ≤ 1 ∧ JC.k10 = dq * G3 + 7 * M31
  v00 : ‖JC.v00‖ ≤ 7⁻¹
  v10 : ‖JC.v10‖ ≤ 7⁻¹

section Spec

variable {S : Type*} [CommRing S] {ψ : S →+* Rk 1} {inv : S → S} {J : JV S} {JC : Jets}
  {M2 M3 G3 : C7}

theorem eD2' (hs : JSide JC M2 M3 G3) : JC.D2 = -JC.ρ20 * JC.ρ01⁻¹ := by
  rw [hs.eD2, div_eq_mul_inv]

theorem eD3' (hs : JSide JC M2 M3 G3) :
    JC.D3 = -(JC.ρ30 + JC.ρ11 * JC.D2) * JC.ρ01⁻¹ := by
  rw [hs.eD3, ← hs.eD2, div_eq_mul_inv]

theorem rD2 (hr : JRg ψ J JC M2 M3 G3) (hs : JSide JC M2 M3 G3) (h01 : J.r01 * inv J.r01 = 1) :
    Rg ψ (sD2 inv J) JC.D2 :=
  (hr.r20.neg.mul (hr.r01.inv h01)).congr_val (eD2' hs).symm

theorem rD3 (hr : JRg ψ J JC M2 M3 G3) (hs : JSide JC M2 M3 G3) (h01 : J.r01 * inv J.r01 = 1) :
    Rg ψ (sD3 inv J) JC.D3 :=
  ((hr.r30.add (hr.r11.mul (rD2 hr hs h01))).neg.mul (hr.r01.inv h01)).congr_val (eD3' hs).symm

theorem rH2 (hr : JRg ψ J JC M2 M3 G3) (hs : JSide JC M2 M3 G3) (h01 : J.r01 * inv J.r01 = 1) :
    Rg ψ (sH2 inv J) JC.H2 :=
  hr.j20.add (hr.j01.mul (rD2 hr hs h01))

theorem rH3 (hr : JRg ψ J JC M2 M3 G3) (hs : JSide JC M2 M3 G3) (h01 : J.r01 * inv J.r01 = 1) :
    Rg ψ (sH3 inv J) JC.H3 :=
  (hr.j30.add (hr.j01.mul (rD3 hr hs h01))).add (hr.j11.mul (rD2 hr hs h01))

theorem rK2 (hr : JRg ψ J JC M2 M3 G3) (hs : JSide JC M2 M3 G3) (h01 : J.r01 * inv J.r01 = 1) :
    Rg ψ (sK2 inv J) JC.K2 :=
  hr.k20.add (hr.k01.mul (rD2 hr hs h01))

theorem rT3 (hr : JRg ψ J JC M2 M3 G3) (hs : JSide JC M2 M3 G3) (h01 : J.r01 * inv J.r01 = 1) :
    Rg ψ (sT3 inv J) JC.T3 :=
  (hr.k30.add (hr.k01.mul (rD3 hr hs h01))).add (hr.k11.mul (rD2 hr hs h01))

theorem rV2 (hr : JRg ψ J JC M2 M3 G3) (hs : JSide JC M2 M3 G3) (h01 : J.r01 * inv J.r01 = 1) :
    Rg ψ (sV2 inv J) JC.V2 :=
  hr.v20.add (hr.v01.mul (rD2 hr hs h01))

theorem rX (hr : JRg ψ J JC M2 M3 G3) (hs : JSide JC M2 M3 G3) (h01 : J.r01 * inv J.r01 = 1) :
    Rg ψ (sX inv J) (M2 * JC.T3 - M3 * JC.H3) :=
  (hr.m2.mul (rT3 hr hs h01)).sub (hr.m3.mul (rH3 hr hs h01))

/-- `ρ₀₁` is a unit at a configuration that passes. -/
theorem cfgOK_r01 [DecidableEq S] (h : cfgOK inv J = true) : J.r01 * inv J.r01 = 1 := by
  rw [cfgOK_eq] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.2

/-- **The checks at one configuration.** -/
theorem cfg_spec [DecidableEq S] (hr : JRg ψ J JC M2 M3 G3) (hs : JSide JC M2 M3 G3)
    (h : cfgOK inv J = true) :
    Facts JC ∧
      ¬(‖JC.H2‖ ≤ 7⁻¹ ∧ ‖JC.H3‖ = 1 ∧ ‖JC.T3‖ = 1 ∧ ‖JC.j00 * JC.T3 - JC.k00 * JC.H3‖ < 7⁻¹) ∧
      (‖JC.H2‖ < 1 → ‖JC.H2‖ ≤ 7⁻¹) := by
  rw [cfgOK_eq] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h20, h01⟩, hM2⟩, hM3⟩, hG3⟩, hK2⟩, hP⟩, hH⟩ := h
  have n01 : ‖JC.ρ01‖ = 1 := hr.r01.norm_eq_one h01
  have h01ne : JC.ρ01 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at n01
    exact zero_ne_one n01
  have nM2 : ‖M2‖ = 1 := hr.m2.norm_eq_one hM2
  have nM3 : ‖M3‖ = 1 := hr.m3.norm_eq_one hM3
  have n7 : ‖(7 : C7)‖ = 7⁻¹ := NahmDR.Gauss7.C7.norm_seven
  obtain ⟨dq, M31, ndq, nM31, ek10⟩ := hs.k10
  have F : Facts JC := {
    hD2 := by rw [hs.eD2, mul_comm JC.ρ01, div_mul_cancel₀ _ h01ne]
    hD3 := by rw [hs.eD3, ← hs.eD2, mul_comm JC.ρ01, div_mul_cancel₀ _ h01ne]
    ρ20 := hr.r20.norm_eq_one h20
    ρ01 := n01
    ρ30 := hr.r30.norm_le
    ρ11 := hr.r11.norm_le
    j00 := by rw [hs.j00, norm_mul, n7, nM2, mul_one]
    j10 := hs.j10
    j20 := hr.j20.norm_le
    j30 := hr.j30.norm_le
    j01 := hr.j01.norm_le
    j11 := hr.j11.norm_le
    α00 := hs.α00
    α10 := hr.a10.norm_le
    k00 := by rw [hs.k00, norm_mul, n7, nM3, mul_one]
    k10 := by
      rw [ek10]
      refine nle_add ?_ (norm_seven_mul_le M31 nM31)
      rw [norm_mul]
      calc ‖dq‖ * ‖G3‖ ≤ 1 * 7⁻¹ :=
            mul_le_mul ndq (hr.g3.norm_le_seventh hG3) (norm_nonneg _) zero_le_one
        _ = 7⁻¹ := one_mul _
    K2 := (rK2 hr hs h01).norm_le_seventh hK2
    k20 := hr.k20.norm_le
    k30 := hr.k30.norm_le
    k01 := hr.k01.norm_le
    k11 := hr.k11.norm_le
    v00 := hs.v00
    v10 := hs.v10
    v20 := hr.v20.norm_le
    v01 := hr.v01.norm_le }
  refine ⟨F, ?_, ?_⟩
  · rintro ⟨hH2', hH3', hT3', hX'⟩
    rcases hP with ((hu | h3) | h3') | hx
    · have e := (rH2 hr hs h01).norm_eq_one hu
      rw [e] at hH2'
      norm_num at hH2'
    · have e := (rH3 hr hs h01).norm_le_seventh h3
      rw [hH3'] at e
      norm_num at e
    · have e := (rT3 hr hs h01).norm_le_seventh h3'
      rw [hT3'] at e
      norm_num at e
    · have hXn := (rX hr hs h01).norm_eq_one hx
      have e : JC.j00 * JC.T3 - JC.k00 * JC.H3 = 7 * (M2 * JC.T3 - M3 * JC.H3) := by
        rw [hs.j00, hs.k00]
        ring
      rw [e, norm_mul, n7, hXn, mul_one] at hX'
      exact lt_irrefl _ hX'
  · intro hlt
    rcases hH with h0 | hu
    · exact (rH2 hr hs h01).norm_le_seventh h0
    · exact absurd ((rH2 hr hs h01).norm_eq_one hu) (ne_of_lt hlt)

/-- `36/5`, `138/5`, `2652/25` as values of rationals. -/
theorem cast_36 : algebraMap ℚ C7 (36 / 5) = 36 / 5 := by
  rw [map_div₀, map_ofNat, map_ofNat]

theorem cast_138 : algebraMap ℚ C7 (138 / 5) = 138 / 5 := by
  rw [map_div₀, map_ofNat, map_ofNat]

theorem cast_2652 : algebraMap ℚ C7 (2652 / 25) = 2652 / 25 := by
  rw [map_div₀, map_ofNat, map_ofNat]

theorem rat36 (κ : F7 →+* S) (hκ : ∀ x, ψ (κ x) = ιk 1 x) :
    Rg ψ (κ (qmod 1 (36 / 5))) (36 / 5) :=
  (Rg.map κ hκ (Rg_rat (c := 36 / 5) (by native_decide))).congr_val cast_36

theorem rat138 (κ : F7 →+* S) (hκ : ∀ x, ψ (κ x) = ιk 1 x) :
    Rg ψ (κ (qmod 1 (138 / 5))) (138 / 5) :=
  (Rg.map κ hκ (Rg_rat (c := 138 / 5) (by native_decide))).congr_val cast_138

theorem rat2652 (κ : F7 →+* S) (hκ : ∀ x, ψ (κ x) = ιk 1 x) :
    Rg ψ (κ (qmod 1 (2652 / 25))) (2652 / 25) :=
  (Rg.map κ hκ (Rg_rat (c := 2652 / 25) (by native_decide))).congr_val cast_2652

/-- **A set bit of the mask** excludes a common root of `Q` and `P` at the centre. -/
theorem mask_spec [DecidableEq S] (κ : F7 →+* S) (hκ : ∀ x, ψ (κ x) = ιk 1 x) {θ : S} {H : C7}
    (hθ : Rg ψ θ H) (hH : ‖H‖ = 1) (hr : JRg ψ J JC M2 M3 G3) (hs : JSide JC M2 M3 G3)
    (h01 : J.r01 * inv J.r01 = 1) (hfield : sq2 κ θ = 0 ∨ sq2 κ θ * inv (sq2 κ θ) = 1)
    {k : ℕ} (hk : k < 6) (hbit : (cfgMask κ inv θ J).getD k false = true)
    {r' : C7} (hr' : Rg (ιk 1) ((k + 1 : ℕ) : F7) r') {ζ : C7} (hζ : ‖ζ‖ ≤ 1) :
    ¬(‖Qv JC H ζ‖ < 1 ∧ ‖M3 * r' * JC.D2 ^ 2 + ζ * cv JC H ζ‖ < 1) := by
  rintro ⟨hQ, hP⟩
  rw [cfgMask_eq, getD_map_range _ _ hk] at hbit
  simp only [decide_eq_true_eq] at hbit
  -- the C7 side
  have D2r := rD2 hr hs h01
  have H2r := rH2 hr hs h01
  have T3r := rT3 hr hs h01
  have V2r := rV2 hr hs h01
  have q1r : Rg ψ (sq1 θ J) (H ^ 2 * JC.α10) := (hθ.pow 2).mul hr.a10
  have q2r : Rg ψ (sq2 κ θ) (36 / 5 * H ^ 4) := (rat36 κ hκ).mul (hθ.pow 4)
  have hq2 : sq2 κ θ * inv (sq2 κ θ) = 1 := by
    rcases hfield with h0 | h1
    · exfalso
      have e := q2r.norm_le_seventh h0
      rw [norm_mul, norm_pow, hH, one_pow, mul_one, norm_div] at e
      have n36 : ‖(36 : C7)‖ = 1 := by
        have := NahmDR.Branch7.C7.norm_natCast_eq_one (N := 36) (by norm_num)
        simpa using this
      have n5 : ‖(5 : C7)‖ = 1 := by
        have := NahmDR.Branch7.C7.norm_natCast_eq_one (N := 5) (by norm_num)
        simpa using this
      rw [n36, n5] at e
      norm_num at e
    · exact h1
  have i2r : Rg ψ (inv (sq2 κ θ)) (36 / 5 * H ^ 4)⁻¹ := q2r.inv hq2
  have c1r : Rg ψ (sc1 inv θ J) (JC.k01 * H ^ 3 * JC.D2 * JC.ρ01⁻¹ + H ^ 2 * JC.V2) :=
    (((hr.k01.mul (hθ.pow 3)).mul D2r).mul (hr.r01.inv h01)).add ((hθ.pow 2).mul V2r)
  have c2r : Rg ψ (sc2 κ θ J) (138 / 5 * H ^ 4 * JC.α10) :=
    ((rat138 κ hκ).mul (hθ.pow 4)).mul hr.a10
  have c3r : Rg ψ (sc3 κ θ) (2652 / 25 * H ^ 6) := (rat2652 κ hκ).mul (hθ.pow 6)
  have A2r : Rg ψ (sA2 κ inv θ) (2652 / 25 * H ^ 6 * (36 / 5 * H ^ 4)⁻¹) := c3r.mul i2r
  obtain ⟨A2, eA2⟩ : ∃ x : C7, x = 2652 / 25 * H ^ 6 * (36 / 5 * H ^ 4)⁻¹ := ⟨_, rfl⟩
  obtain ⟨A1, eA1⟩ : ∃ x : C7, x = (138 / 5 * H ^ 4 * JC.α10 - A2 * (H ^ 2 * JC.α10)) *
      (36 / 5 * H ^ 4)⁻¹ := ⟨_, rfl⟩
  have A2r' : Rg ψ (sA2 κ inv θ) A2 := A2r.congr_val eA2.symm
  have A1r' : Rg ψ (sA1 κ inv θ J) A1 := ((c2r.sub (A2r'.mul q1r)).mul i2r).congr_val eA1.symm
  obtain ⟨A0, eA0⟩ : ∃ x : C7, x = (JC.k01 * H ^ 3 * JC.D2 * JC.ρ01⁻¹ + H ^ 2 * JC.V2 -
      A2 * JC.H2 - A1 * (H ^ 2 * JC.α10)) * (36 / 5 * H ^ 4)⁻¹ := ⟨_, rfl⟩
  have A0r : Rg ψ (sA0 κ inv θ J) A0 :=
    (((c1r.sub (A2r'.mul H2r)).sub (A1r'.mul q1r)).mul i2r).congr_val eA0.symm
  obtain ⟨s1, es1⟩ : ∃ x : C7, x = JC.T3 - A1 * JC.H2 - A0 * (H ^ 2 * JC.α10) := ⟨_, rfl⟩
  have s1r : Rg ψ (ss1 κ inv θ J) s1 :=
    ((T3r.sub (A1r'.mul H2r)).sub (A0r.mul q1r)).congr_val es1.symm
  obtain ⟨s0, es0⟩ : ∃ x : C7, x = M3 * r' * JC.D2 ^ 2 - A0 * JC.H2 := ⟨_, rfl⟩
  have s0r : Rg ψ (ss0 κ inv θ J k) s0 :=
    (((hr.m3.mul (Rg.map κ hκ hr')).mul (D2r.pow 2)).sub (A0r.mul H2r)).congr_val es0.symm
  have resr : Rg ψ (sres κ inv θ J k) (JC.H2 * s1 * s1 - H ^ 2 * JC.α10 * s0 * s1 +
      36 / 5 * H ^ 4 * s0 * s0) :=
    (((H2r.mul s1r).mul s1r).sub ((q1r.mul s0r).mul s1r)).add ((q2r.mul s0r).mul s0r)
  have hres1 := resr.norm_eq_one hbit
  -- the identity
  have hq2C : 36 / 5 * H ^ 4 * (36 / 5 * H ^ 4)⁻¹ = 1 := by
    have hne : (36 / 5 * H ^ 4 : C7) ≠ 0 := by
      intro h0
      have e3 := q2r.norm_eq_one hq2
      rw [h0, norm_zero] at e3
      exact zero_ne_one e3
    exact mul_inv_cancel₀ hne
  have key := res_identity (q0 := JC.H2) (q1 := H ^ 2 * JC.α10) (q2 := 36 / 5 * H ^ 4)
    (i2 := (36 / 5 * H ^ 4)⁻¹) (p0 := M3 * r' * JC.D2 ^ 2) (c0 := JC.T3)
    (c1 := JC.k01 * H ^ 3 * JC.D2 * JC.ρ01⁻¹ + H ^ 2 * JC.V2) (c2 := 138 / 5 * H ^ 4 * JC.α10)
    (c3 := 2652 / 25 * H ^ 6) ζ hq2C eA2 eA1 eA0 es1 es0
  have eQ : Qv JC H ζ = JC.H2 + H ^ 2 * JC.α10 * ζ + 36 / 5 * H ^ 4 * ζ ^ 2 := rfl
  have eP : M3 * r' * JC.D2 ^ 2 + ζ * cv JC H ζ = M3 * r' * JC.D2 ^ 2 + ζ * (JC.T3 +
      (JC.k01 * H ^ 3 * JC.D2 * JC.ρ01⁻¹ + H ^ 2 * JC.V2) * ζ + 138 / 5 * H ^ 4 * JC.α10 * ζ ^ 2 +
      2652 / 25 * H ^ 6 * ζ ^ 3) := rfl
  -- norm bounds
  have nA : ‖A0 + A1 * ζ + A2 * ζ ^ 2‖ ≤ 1 := by
    refine nle_add (nle_add A0r.norm_le ?_) ?_
    · rw [norm_mul]
      exact mul_le_one₀ A1r'.norm_le (norm_nonneg _) hζ
    · rw [norm_mul, norm_pow]
      exact mul_le_one₀ A2r'.norm_le (pow_nonneg (norm_nonneg _) 2) (pow_le_one₀ (norm_nonneg _) hζ)
  have nW : ‖36 / 5 * H ^ 4 * (s0 - s1 * ζ) - H ^ 2 * JC.α10 * s1‖ ≤ 1 := by
    have e1 : ‖36 / 5 * H ^ 4 * (s0 - s1 * ζ)‖ ≤ 1 := by
      rw [norm_mul]
      refine mul_le_one₀ q2r.norm_le (norm_nonneg _) ?_
      refine Val14.nle_sub s0r.norm_le ?_
      rw [norm_mul]
      exact mul_le_one₀ s1r.norm_le (norm_nonneg _) hζ
    have e2 : ‖H ^ 2 * JC.α10 * s1‖ ≤ 1 := by
      rw [norm_mul]
      exact mul_le_one₀ q1r.norm_le (norm_nonneg _) s1r.norm_le
    exact Val14.nle_sub e1 e2
  have hPQ : ‖M3 * r' * JC.D2 ^ 2 + ζ * (JC.T3 +
      (JC.k01 * H ^ 3 * JC.D2 * JC.ρ01⁻¹ + H ^ 2 * JC.V2) * ζ + 138 / 5 * H ^ 4 * JC.α10 * ζ ^ 2 +
      2652 / 25 * H ^ 6 * ζ ^ 3) - (A0 + A1 * ζ + A2 * ζ ^ 2) *
        (JC.H2 + H ^ 2 * JC.α10 * ζ + 36 / 5 * H ^ 4 * ζ ^ 2)‖ < 1 := by
    rw [← eQ, ← eP]
    refine Val14.nlt_sub hP ?_
    rw [norm_mul]
    calc ‖A0 + A1 * ζ + A2 * ζ ^ 2‖ * ‖Qv JC H ζ‖ ≤ 1 * ‖Qv JC H ζ‖ :=
          mul_le_mul_of_nonneg_right nA (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hQ
  have hlt : ‖JC.H2 * s1 * s1 - H ^ 2 * JC.α10 * s0 * s1 + 36 / 5 * H ^ 4 * s0 * s0‖ < 1 := by
    rw [key]
    refine nlt_add ?_ ?_
    · rw [← eQ, norm_mul, norm_mul]
      calc ‖s1‖ * ‖s1‖ * ‖Qv JC H ζ‖ ≤ 1 * ‖Qv JC H ζ‖ :=
            mul_le_mul_of_nonneg_right (mul_le_one₀ s1r.norm_le (norm_nonneg _) s1r.norm_le)
              (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hQ
    · rw [norm_mul]
      calc _ ≤ ‖M3 * r' * JC.D2 ^ 2 + ζ * (JC.T3 +
            (JC.k01 * H ^ 3 * JC.D2 * JC.ρ01⁻¹ + H ^ 2 * JC.V2) * ζ +
              138 / 5 * H ^ 4 * JC.α10 * ζ ^ 2 + 2652 / 25 * H ^ 6 * ζ ^ 3) -
            (A0 + A1 * ζ + A2 * ζ ^ 2) * (JC.H2 + H ^ 2 * JC.α10 * ζ + 36 / 5 * H ^ 4 * ζ ^ 2)‖ * 1 :=
            mul_le_mul_of_nonneg_left nW (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hPQ
  rw [hres1] at hlt
  exact lt_irrefl _ hlt

end Spec

end NahmDR.Cfg14
