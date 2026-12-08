import NahmDR.Int14
import NahmDR.Eis14N

/-!
# Regular residues, integral shifts, a scalar pole (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14,
Proposition 14.8 and the end of the proof of row `U0.int`. For a regular matrix residue, integral
shifts `B, C` and a scalar `r = λ₁` with a pole at `7`, the determinant is small at every
embedding (`‖r D³‖ = ‖Ψ₁‖ ≤ 1`), so `h = a + X` lies in the disc of a centre of the census
(`Loc14.locate`). Proposition 14.8 (`Val14.pole`) gives `‖t‖³ = 1/7`, `‖r‖ = 7`, and the two
congruences `Q(ζ) ≡ 0`, `k₀₀rD₂² + ζc(ζ) ≡ 0`, which the mask of the jet census excludes
(`Ent14.cfg_generic`). A non-Eisenstein centre is excluded by `Cen14N` (`‖ε‖ ≤ 1/49` gives
`‖t‖² ≤ 1/7`), a killed shift residue by `T₂`/`Tr` (`Eis14N.kill_rat`, `Eis14N.kill_q`). The
census allows at most one open centre at each configuration, and it is rational: all embeddings
lie in its disc, it is Eisenstein, and `Ctr14.tau_cases` gives at most three of them.

* `pole_core`: the facts at one point, in the residue ring of a centre.
* `pole_place`: the facts at one embedding (an open centre).
* `finrank_le_four_pole`: the row bound for a scalar pole (`[K : ℚ] ≤ 3`).
* `finrank_le_four_reg`: **row `U0.int`**, any rational scalar.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

open Polynomial NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Mod14 NahmDR.Res14 NahmDR.Cen14J
  NahmDR.Cfg14 NahmDR.Ent14

namespace NahmDR.Pole14

/-! ## Norms -/

/-- A rational pole at `7` has norm `7^m`, `m ≥ 1`. -/
theorem pole_exp {rq : ℚ} (hr : 1 < ‖(rq : C7)‖) : ∃ mr : ℕ, 1 ≤ mr ∧ ‖(rq : C7)‖ = 7 ^ mr := by
  have hr0 : rq ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, norm_zero] at hr
    linarith
  obtain ⟨k, hk⟩ := rat_norm_zpow hr0
  rcases k with n | n
  · simp only [Int.ofNat_eq_coe, zpow_natCast] at hk
    refine ⟨n, ?_, hk⟩
    by_contra h0
    have hn : n = 0 := by omega
    rw [hn, pow_zero] at hk
    linarith
  · rw [zpow_negSucc] at hk
    have h1 : ((7 : ℝ) ^ (n + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith

/-- **No unit determinant at a scalar pole**: `‖D‖³‖r‖ = ‖Ψ₁‖ ≤ 1`. -/
theorem pole_small {aq bq dq Bq Cq rq : ℚ} {m : ℕ} {α β δ : ℤ} {x y X Y : C7}
    (P : Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ x y
      X Y)
    (ia : ‖(aq : C7)‖ ≤ 1) (ib : ‖(bq : C7)‖ ≤ 1) (id : ‖(dq : C7)‖ ≤ 1)
    (iB : ‖(Bq : C7)‖ ≤ 1) (iC : ‖(Cq : C7)‖ ≤ 1) (hr : 1 < ‖(rq : C7)‖) :
    ‖hessDet (aq : C7) bq dq X Y‖ < 1 := by
  have iX : ‖X‖ ≤ 1 := P.uX.le
  have iY : ‖Y‖ ≤ 1 := P.uY.le
  have hle : ‖hessDet (aq : C7) bq dq X Y‖ ≤ 1 := by
    unfold hessDet
    refine Val14.nle_sub ?_ ?_
    · rw [norm_mul]
      exact mul_le_one₀ (nle_add ia iX) (norm_nonneg _) (nle_add id iY)
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) ib
  refine lt_of_le_of_ne hle fun h1 => ?_
  obtain ⟨iR, -, -⟩ := Int14.int_vals ia ib id iB iC iX iY
  have e := Div14.psi_one (aq : C7) bq dq Bq Cq X Y P.hD0
  rw [Asm22.Psi_one P.h1] at e
  have n := congrArg norm e
  rw [norm_mul, norm_pow, h1, one_pow, one_mul] at n
  rw [n] at hr
  linarith

/-- `‖h - θ‖² ≤ 1/7` passes to a point `H` within `1/7` of `θ`. -/
theorem sq_shift {h θ H : C7} (hθH : ‖θ - H‖ ≤ 7⁻¹) (h2 : ‖h - θ‖ ^ 2 ≤ 7⁻¹) :
    ‖h - H‖ ^ 2 ≤ 7⁻¹ := by
  have e : h - H = (h - θ) + (θ - H) := by ring
  have hle : ‖h - H‖ ≤ max ‖h - θ‖ ‖θ - H‖ := by
    rw [e]
    exact nle_add (le_max_left _ _) (le_max_right _ _)
  rcases le_total ‖h - θ‖ ‖θ - H‖ with hab | hab
  · rw [max_eq_right hab] at hle
    calc ‖h - H‖ ^ 2 ≤ ‖θ - H‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ ≤ (7⁻¹ : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hθH 2
      _ ≤ 7⁻¹ := by norm_num
  · rw [max_eq_left hab] at hle
    calc ‖h - H‖ ^ 2 ≤ ‖h - θ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ ≤ 7⁻¹ := h2

/-- The dichotomy `τ = 1/3` or `τ ≥ 1/2` passes to a point within `1/7` of `θ`. -/
theorem tau_shift {h θ H : C7} (hθH : ‖θ - H‖ ≤ 7⁻¹)
    (hu : ‖h - θ‖ ^ 3 = 7⁻¹ ∨ ‖h - θ‖ ^ 2 ≤ 7⁻¹) :
    ‖h - H‖ ^ 3 = 7⁻¹ ∨ ‖h - H‖ ^ 2 ≤ 7⁻¹ := by
  rcases hu with h3 | h2
  · left
    have hA : 7⁻¹ < ‖h - θ‖ := by
      by_contra hle
      push_neg at hle
      have hc : ‖h - θ‖ ^ 3 ≤ (7⁻¹ : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hle 3
      rw [h3] at hc
      norm_num at hc
    have e : h - H = (h - θ) + (θ - H) := by ring
    rw [e, nadd_of_lt (lt_of_le_of_lt hθH hA), h3]
  · exact Or.inr (sq_shift hθH h2)

theorem cube_sq_false {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (h3 : t ^ 3 = 7⁻¹)
    (h2 : t ^ 2 ≤ 7⁻¹) : False := by
  have hlt : t ^ 3 < 7⁻¹ := by
    calc t ^ 3 = t * t ^ 2 := by ring
      _ ≤ t * 7⁻¹ := mul_le_mul_of_nonneg_left h2 h0
      _ < 1 * 7⁻¹ := mul_lt_mul_of_pos_right h1 (by norm_num)
      _ = 7⁻¹ := one_mul _
  linarith

theorem le1_mul {a b : C7} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ ha (norm_nonneg _) hb

theorem lt1_mul {a b : C7} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ha) hb

theorem pow_close {u w : C7} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : ‖u - w‖ < 1) :
    ∀ n : ℕ, ‖u ^ n - w ^ n‖ < 1
  | 0 => by
    rw [pow_zero, pow_zero, sub_self, norm_zero]
    exact zero_lt_one
  | n + 1 => by
    have e : u ^ (n + 1) - w ^ (n + 1) = u * (u ^ n - w ^ n) + w ^ n * (u - w) := by ring
    rw [e]
    exact nlt_add (lt1_mul hu (pow_close hu hw h n))
      (lt1_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw) h)

/-- `Q(ζ)` and `ζc(ζ)` at `h` and at a point `H` of the same residue disc agree modulo `7`. -/
theorem qv_close {J : Val14.Jets} (F : Val14.Facts J) {h H z : C7} (hh : ‖h‖ ≤ 1)
    (hH : ‖H‖ ≤ 1) (hc : ‖h - H‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖Val14.Qv J h z - Val14.Qv J H z‖ < 1 ∧
      ‖z * Val14.cv J h z - z * Val14.cv J H z‖ < 1 := by
  have p2 := pow_close hh hH hc 2
  have p3 := pow_close hh hH hc 3
  have p4 := pow_close hh hH hc 4
  have p6 := pow_close hh hH hc 6
  have nD2 : ‖J.D2‖ = 1 := Val14.nD2 F
  have nρ : ‖J.ρ01⁻¹‖ ≤ 1 := le_of_eq (by rw [norm_inv, F.ρ01, inv_one])
  have nV2 : ‖J.V2‖ ≤ 1 := by
    unfold Val14.Jets.V2
    exact nle_add F.v20 (le1_mul F.v01 nD2.le)
  have nz2 : ‖z ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz
  have nz3 : ‖z ^ 3‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz
  constructor
  · have e : Val14.Qv J h z - Val14.Qv J H z =
        (J.α10 * z) * (h ^ 2 - H ^ 2) + (36 / 5 * z ^ 2) * (h ^ 4 - H ^ 4) := by
      unfold Val14.Qv
      ring
    rw [e]
    exact nlt_add (lt1_mul (le1_mul F.α10 hz) p2) (lt1_mul (le1_mul Val14.n36.le nz2) p4)
  · have e : z * Val14.cv J h z - z * Val14.cv J H z =
        (z * (J.k01 * J.D2 * J.ρ01⁻¹ * z)) * (h ^ 3 - H ^ 3) +
          (z * (J.V2 * z)) * (h ^ 2 - H ^ 2) +
          (z * (138 / 5 * J.α10 * z ^ 2)) * (h ^ 4 - H ^ 4) +
          (z * (2652 / 25 * z ^ 3)) * (h ^ 6 - H ^ 6) := by
      unfold Val14.cv
      ring
    rw [e]
    refine nlt_add (nlt_add (nlt_add ?_ ?_) ?_) ?_
    · exact lt1_mul (le1_mul hz (le1_mul (le1_mul (le1_mul F.k01 nD2.le) nρ) hz)) p3
    · exact lt1_mul (le1_mul hz (le1_mul nV2 hz)) p2
    · exact lt1_mul (le1_mul hz (le1_mul (le1_mul Val14.n138.le F.α10) nz2)) p4
    · exact lt1_mul (le1_mul hz (le1_mul Val14.n2652.le nz3)) p6

theorem lt_of_close {u v : C7} (hu : ‖u‖ < 1) (huv : ‖u - v‖ < 1) : ‖v‖ < 1 := by
  have e : v = u - (u - v) := by ring
  rw [e]
  exact Val14.nlt_sub hu huv

/-- `k₀₀rD₂² + ζc` with `k₀₀ = 7M₃`, moved to `M₃(7r)D₂² + ζc'` with `ζc ≡ ζc'`. -/
theorem mask_close {k M3 r D2 z c1 c2 : C7} (hk : k = 7 * M3)
    (h1 : ‖k * r * D2 ^ 2 + z * c1‖ < 1) (h2 : ‖z * c1 - z * c2‖ < 1) :
    ‖M3 * (7 * r) * D2 ^ 2 + z * c2‖ < 1 := by
  have e : M3 * (7 * r) * D2 ^ 2 + z * c2 = (k * r * D2 ^ 2 + z * c1) - (z * c1 - z * c2) := by
    rw [hk]
    ring
  rw [e]
  exact Val14.nlt_sub h1 h2

/-! ## Rational centres -/

/-- `ℚ⟮q⟯ = ℚ` is discrete. -/
theorem disc_rat (q : ℚ) : Ctr14.Disc (q : C7) := by
  intro z hz
  have hb : IntermediateField.adjoin ℚ ({(q : C7)} : Set C7) = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot]
    exact ⟨q, eq_ratCast _ q⟩
  rw [hb, IntermediateField.mem_bot] at hz
  obtain ⟨c, rfl⟩ := hz
  rw [eq_ratCast]
  by_cases hc : c = 0
  · left
    rw [hc, Rat.cast_zero]
  · exact Or.inr (rat_norm_zpow hc)

theorem disc_nat (n : ℕ) : Ctr14.Disc (n : C7) := by
  have h := disc_rat (n : ℚ)
  rwa [Rat.cast_natCast] at h

/-- A point in the disc of a unit `θ` is close to the base point `(x₀, y₀)` at `θ`. -/
theorem near_base {aq bq dq : ℚ} {θ : C7} (nb : ‖(bq : C7)‖ ≤ 1) (nθ : ‖θ‖ = 1)
    {x y X Y : C7} (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y) (n1x : ‖1 - x‖ = 1)
    (n1y : ‖1 - y‖ = 1) (nX : ‖X‖ = 1) (nX1 : ‖1 + X‖ = 1) (nY : ‖Y‖ = 1) (nY1 : ‖1 + Y‖ = 1)
    (hD : ‖hessDet (aq : C7) bq dq X Y‖ < 1) (hc : ‖(aq : C7) + X - θ‖ < 1) :
    ‖x - Ctr14.bx aq θ‖ < 1 ∧ ‖y - Ctr14.byy bq dq θ‖ < 1 := by
  obtain ⟨c1, c2⟩ := Ctr14.close_point nb nθ hD hc
  have nX0 : ‖Ctr14.bX aq θ‖ = 1 := Ctr14.unit_of_close nX c1
  have n1X0 : ‖1 + Ctr14.bX aq θ‖ = 1 := by
    refine Ctr14.unit_of_close nX1 ?_
    rw [show (1 + X) - (1 + Ctr14.bX aq θ) = X - Ctr14.bX aq θ by ring]
    exact c1
  have nY0 : ‖Ctr14.bY bq dq θ‖ = 1 := Ctr14.unit_of_close nY c2
  have n1Y0 : ‖1 + Ctr14.bY bq dq θ‖ = 1 := by
    refine Ctr14.unit_of_close nY1 ?_
    rw [show (1 + Y) - (1 + Ctr14.bY bq dq θ) = Y - Ctr14.bY bq dq θ by ring]
    exact c2
  have hXx0 : Ctr14.bX aq θ * (1 - Ctr14.bx aq θ) = Ctr14.bx aq θ :=
    (Ctr14.base_facts nX0 n1X0).1
  have n1x0 : ‖1 - Ctr14.bx aq θ‖ = 1 := (Ctr14.base_facts nX0 n1X0).2.2
  have hYy0 : Ctr14.bY bq dq θ * (1 - Ctr14.byy bq dq θ) = Ctr14.byy bq dq θ :=
    (Ctr14.base_facts nY0 n1Y0).1
  have n1y0 : ‖1 - Ctr14.byy bq dq θ‖ = 1 := (Ctr14.base_facts nY0 n1Y0).2.2
  have h1x : (1 : C7) - x ≠ 0 := fun h => by rw [h, norm_zero] at n1x; exact zero_ne_one n1x
  have h1y : (1 : C7) - y ≠ 0 := fun h => by rw [h, norm_zero] at n1y; exact zero_ne_one n1y
  have hXd : x / (1 - x) = X := (eq_div_of_mul_eq h1x hXx).symm
  have hYd : y / (1 - y) = Y := (eq_div_of_mul_eq h1y hYy).symm
  have ex := Ctr14.abs_close n1x (div_mul_cancel₀ x h1x) hXx0 n1x0
  have ey := Ctr14.abs_close n1y (div_mul_cancel₀ y h1y) hYy0 n1y0
  rw [hXd] at ex
  rw [hYd] at ey
  rw [ex, ey]
  exact ⟨c1, c2⟩

/-- The census lift `H = (7 - m₀) % 7` of a rational centre `θO = -m₀`. -/
theorem lift_facts {m0 : ℕ} (hm7 : m0 < 7) {θO : C7} (hθm : θO = -(m0 : C7)) (nθ : ‖θO‖ = 1)
    {aq bq dq : ℚ} (nb : ‖(bq : C7)‖ ≤ 1) {x y X Y : C7}
    (hXx : X * (1 - x) = x) (hYy : Y * (1 - y) = y) (n1x : ‖1 - x‖ = 1) (n1y : ‖1 - y‖ = 1)
    (nX : ‖X‖ = 1) (nX1 : ‖1 + X‖ = 1) (nY : ‖Y‖ = 1) (nY1 : ‖1 + Y‖ = 1)
    (hD : ‖hessDet (aq : C7) bq dq X Y‖ < 1) (hc : ‖(aq : C7) + X - θO‖ < 1) :
    ‖(((7 - m0) % 7 : ℕ) : C7) - θO‖ ≤ 7⁻¹ ∧ ‖(((7 - m0) % 7 : ℕ) : C7)‖ = 1 ∧
      ‖(aq : C7) + X - (((7 - m0) % 7 : ℕ) : C7)‖ < 1 ∧
      ‖x - Brg14.xc ((7 - m0) % 7) (aq : C7)‖ < 1 ∧
      ‖y - Brg14.yc ((7 - m0) % 7) (bq : C7) (dq : C7)‖ < 1 := by
  have hθ' : ‖(((7 - m0) % 7 : ℕ) : C7) - θO‖ ≤ 7⁻¹ := by
    rw [hθm, sub_neg_eq_add, ← Nat.cast_add]
    exact norm_nat_dvd7 (Nat.dvd_of_mod_eq_zero (by omega))
  have nθ' : ‖(((7 - m0) % 7 : ℕ) : C7)‖ = 1 :=
    Ctr14.unit_of_close nθ (by rw [norm_sub_rev]; exact lt_of_le_of_lt hθ' (by norm_num))
  have hc' : ‖(aq : C7) + X - (((7 - m0) % 7 : ℕ) : C7)‖ < 1 := by
    have e : (aq : C7) + X - (((7 - m0) % 7 : ℕ) : C7) =
        ((aq : C7) + X - θO) + (θO - (((7 - m0) % 7 : ℕ) : C7)) := by ring
    rw [e]
    exact nlt_add hc (by rw [norm_sub_rev]; exact lt_of_le_of_lt hθ' (by norm_num))
  obtain ⟨cx, cy⟩ := near_base nb nθ' hXx hYy n1x n1y nX nX1 nY nY1 hD hc'
  rw [Eis14N.bx_eq] at cx
  rw [Eis14N.byy_eq] at cy
  exact ⟨hθ', nθ', hc', cx, cy⟩

/-! ## A point at a centre -/

/-- **Proposition 14.8 at a centre.** In the residue ring `S` of a centre `θO` (with the census
facts at it), a point with a small determinant in the disc, at a scalar pole: the centre
conditions at `θO`, `‖h - θO‖² > 1/7`, `‖r‖ = 7`, and the configuration (the shift residues and
`r' = 7r`) is outside the mask. -/
theorem pole_core {S : Type*} [CommRing S] [DecidableEq S] {ψ : S →+* Rk 1}
    (κ : F7 →+* S) (hκ : ∀ x, ψ (κ x) = ιk 1 x) {θ : S} {θO : C7} (h1 : ‖θO‖ ≤ 1)
    (hθ : ψ θ = ηO h1) {inv : S → S} (hfield : ∀ x : S, x = 0 ∨ x * inv x = 1)
    (hdisc : Ctr14.Disc θO) {a0 b0 d0 : ℕ}
    (hcen : centreOK κ inv θ (a0 : F7) (b0 : F7) (d0 : F7) = true)
    (hres : (entRes κ inv θ (rtAt (pt3 (a0 : F7) (b0 : F7) (d0 : F7)))).1 = true)
    {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {aq bq dq Bq Cq rq : ℚ} (ha : (aq : C7) * m = α) (hb : (bq : C7) * m = β)
    (hd : (dq : C7) * m = δ) (ca : ‖(aq : C7) - (a0 : C7)‖ < 1)
    (cb : ‖(bq : C7) - (b0 : C7)‖ < 1) (cd : ‖(dq : C7) - (d0 : C7)‖ < 1) {B0 C0 : ℕ}
    (hB0 : B0 < 7) (hC0 : C0 < 7) (cB : ‖(Bq : C7) - (B0 : C7)‖ < 1)
    (cC : ‖(Cq : C7) - (C0 : C7)‖ < 1) {mr : ℕ} (hmr : 1 ≤ mr) (hr : ‖(rq : C7)‖ = 7 ^ mr)
    {x y X Y : C7}
    (P : Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ x y
      X Y)
    (hh : ‖(aq : C7) + X‖ = 1) (hD : ‖hessDet (aq : C7) bq dq X Y‖ < 1)
    (hc : ‖(aq : C7) + X - θO‖ < 1) :
    ‖Cubic22.qcub (aq : C7) bq dq θO‖ ≤ 7⁻¹ ∧ ‖Cubic22.dqcub (aq : C7) bq dq θO‖ = 1 ∧
      (‖(aq : C7) + X - θO‖ ^ 2 ≤ 7⁻¹ → False) ∧ mr = 1 ∧
      ∀ {k : ℕ}, k < 6 → Rg (ιk 1) ((k + 1 : ℕ) : F7) (7 * (rq : C7)) →
        ((entRes κ inv θ (rtAt (pt3 (a0 : F7) (b0 : F7) (d0 : F7)))).2.getD (7 * B0 + C0)
          []).getD k true = false := by
  -- residues
  have ra : Rg (ιk 1) (a0 : F7) (aq : C7) := rat_res_of_close ca
  have rb : Rg (ιk 1) (b0 : F7) (bq : C7) := rat_res_of_close cb
  have rd : Rg (ιk 1) (d0 : F7) (dq : C7) := rat_res_of_close cd
  have hn49 : 7 * B0 + C0 < 49 := by omega
  have e1 : (7 * B0 + C0) / 7 = B0 := by omega
  have e2 : (7 * B0 + C0) % 7 = C0 := by omega
  have rB : Rg (ιk 1) (((7 * B0 + C0) / 7 : ℕ) : F7) (Bq : C7) := by
    rw [e1]
    exact rat_res_of_close cB
  have rC : Rg (ιk 1) (((7 * B0 + C0) % 7 : ℕ) : F7) (Cq : C7) := by
    rw [e2]
    exact rat_res_of_close cC
  have na : ‖(aq : C7)‖ ≤ 1 := ra.norm_le
  have nb : ‖(bq : C7)‖ ≤ 1 := rb.norm_le
  have nd : ‖(dq : C7)‖ ≤ 1 := rd.norm_le
  have nB : ‖(Bq : C7)‖ ≤ 1 := rB.norm_le
  have nC : ‖(Cq : C7)‖ ≤ 1 := rC.norm_le
  -- the centre and its exact root
  obtain ⟨hq0, hdq0⟩ := centreOK_spec hcen
  have rθ : Rg ψ θ θO := Rg_centre h1 hθ (by rw [sub_self, norm_zero]; norm_num)
  have ra' : Rg ψ (κ (a0 : F7)) (aq : C7) := Rg.map κ hκ ra
  have rb' : Rg ψ (κ (b0 : F7)) (bq : C7) := Rg.map κ hκ rb
  have rd' : Rg ψ (κ (d0 : F7)) (dq : C7) := Rg.map κ hκ rd
  have nq : ‖Cubic22.qcub (aq : C7) bq dq θO‖ ≤ 7⁻¹ :=
    (Rg_qcub ra' rb' rd' rθ).norm_le_seventh hq0
  have ndq : ‖Cubic22.dqcub (aq : C7) bq dq θO‖ = 1 :=
    (Rg_dqcub ra' rb' rd' rθ).norm_eq_one hdq0
  obtain ⟨H, hqH, hHθ⟩ := Root14.root_near na nb nd h1 (nq.trans_lt (by norm_num)) ndq
  have hH : ‖H - θO‖ ≤ 7⁻¹ := hHθ.trans nq
  have nθ : ‖θO‖ = 1 := Ctr14.unit_of_close hh hc
  have nH : ‖H‖ ≤ 1 := by
    have e : H = (H - θO) + θO := by ring
    rw [e]
    exact nle_add (hH.trans (by norm_num)) h1
  have hθH : ‖θO - H‖ ≤ 7⁻¹ := by rw [norm_sub_rev]; exact hH
  have ht : ‖(aq : C7) + X - H‖ ≤ max ‖(aq : C7) + X - θO‖ 7⁻¹ := by
    have e : (aq : C7) + X - H = ((aq : C7) + X - θO) + (θO - H) := by ring
    rw [e]
    exact nle_add (le_max_left _ _) (hθH.trans (le_max_right _ _))
  have ht1 : ‖(aq : C7) + X - H‖ < 1 :=
    lt_of_le_of_lt ht (max_lt hc (by norm_num))
  -- the jet census at the exact centre
  have hD0 : hessDet (aq : C7) bq dq X Y ≠ 0 := P.hD0
  obtain ⟨F, -, -, hmask⟩ := cfg_generic κ hκ h1 hθ hfield ra rb rd hres hqH hH hn49 rB rC
    (D := hessDet (aq : C7) bq dq X Y) (t := (aq : C7) + X - H) (h := (aq : C7) + X) hD.le
    ht1.le hh.le
  -- the chart at the exact centre
  obtain ⟨e1', e2', e3', eA', eV', P0⟩ := Chart14.chart_pt0 na nb nd nB nC nH hh hD0 hD ht1 hqH
    ((Asm22.Psi_one P.h1).trans (mul_comm _ _)) (Asm22.Psi_zero (P.hl 2 (by decide)))
    (Asm22.Psi_zero (P.hl 3 (by decide)))
  have Pt := Chart14.Pt0.toPt F P0
  -- the disc: `‖t‖³ ≤ 1/7`
  have h1x : (1 : C7) - x ≠ 0 := fun h => by
    have := P.u1x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have h1y : (1 : C7) - y ≠ 0 := fun h => by
    have := P.u1y
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hXd : x / (1 - x) = X := (eq_div_of_mul_eq h1x P.hXx).symm
  have hYd : y / (1 - y) = Y := (eq_div_of_mul_eq h1y P.hYy).symm
  have hS : ∀ p ∈ ({(x, y)} : Finset (C7 × C7)),
      (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
      ‖hessDet (aq : C7) bq dq (p.1 / (1 - p.1)) (p.2 / (1 - p.2))‖ < 1 ∧
      ‖(aq : C7) + p.1 / (1 - p.1) - θO‖ < 1 := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    simp only
    rw [hXd, hYd]
    exact ⟨P.E1, P.E2, P.ux, P.u1x, P.uy, P.u1y, hD, hc⟩
  have nβ : ‖(β : C7)‖ = 1 := hβ
  obtain ⟨hdich, hE, hN⟩ := Ctr14.tau_cases hm nβ ha hb hd hdisc nθ nq ndq _ hS
    (Finset.singleton_nonempty _)
  have hmem : (x, y) ∈ ({(x, y)} : Finset (C7 × C7)) := Finset.mem_singleton_self _
  have hu : ‖(aq : C7) + X - θO‖ ^ 3 = 7⁻¹ ∨ ‖(aq : C7) + X - θO‖ ^ 2 ≤ 7⁻¹ := by
    rcases hdich with h7 | h49
    · left
      have := (hE h7).2 _ hmem
      simp only at this
      rwa [hXd] at this
    · right
      have := hN h49 _ hmem
      simp only at this
      rwa [hXd] at this
  -- Proposition 14.8
  have hτ : ‖(aq : C7) + X - H‖ ^ 3 = 7⁻¹ ∨ ‖(aq : C7) + X - H‖ ^ 2 ≤ 7⁻¹ := tau_shift hθH hu
  obtain ⟨ht3, hm1, hζ, hQ, hc3⟩ := Val14.pole F Pt hmr hr hτ
  refine ⟨nq, ndq, fun hsq => cube_sq_false (norm_nonneg _) ht1 ht3 (sq_shift hθH hsq), hm1, ?_⟩
  intro k hk hr'
  -- the mask
  cases hbit : ((entRes κ inv θ (rtAt (pt3 (a0 : F7) (b0 : F7) (d0 : F7)))).2.getD
      (7 * B0 + C0) []).getD k true
  · rfl
  · exfalso
    have nH1 : ‖H‖ = 1 := Ctr14.unit_of_close hh ht1
    have hs := (jets_rel κ hκ ra rb rd rB rC (Rg_centre h1 hθ hH) hD.le ht1.le hh.le hqH).2
    obtain ⟨dQ, dc⟩ := qv_close F hh.le nH ht1 hζ.le
    exact hmask hk hbit nH1 hr' hζ.le ⟨lt_of_close hQ dQ, mask_close hs.k00 hc3 dc⟩

/-- The same at a centre of the census (dispatch on the degree of the factor). -/
theorem pole_ent {M : CMat} (hM : M ∈ mats) {E : CEnt} (hE : E ∈ M.ents) {θO : C7}
    (hroot : mev E.m θO = 0) {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {aq bq dq Bq Cq rq : ℚ} (ha : (aq : C7) * m = α) (hb : (bq : C7) * m = β)
    (hd : (dq : C7) * m = δ) (ca : ‖(aq : C7) - (M.a : C7)‖ < 1)
    (cb : ‖(bq : C7) - (M.b : C7)‖ < 1) (cd : ‖(dq : C7) - (M.d : C7)‖ < 1) {B0 C0 : ℕ}
    (hB0 : B0 < 7) (hC0 : C0 < 7) (cB : ‖(Bq : C7) - (B0 : C7)‖ < 1)
    (cC : ‖(Cq : C7) - (C0 : C7)‖ < 1) {mr : ℕ} (hmr : 1 ≤ mr) (hr : ‖(rq : C7)‖ = 7 ^ mr)
    {x y X Y : C7}
    (P : Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ x y
      X Y)
    (hh : ‖(aq : C7) + X‖ = 1) (hD : ‖hessDet (aq : C7) bq dq X Y‖ < 1)
    (hc : ‖(aq : C7) + X - θO‖ < 1) :
    Ctr14.Disc θO ∧ ‖Cubic22.qcub (aq : C7) bq dq θO‖ ≤ 7⁻¹ ∧
      ‖Cubic22.dqcub (aq : C7) bq dq θO‖ = 1 ∧
      (‖(aq : C7) + X - θO‖ ^ 2 ≤ 7⁻¹ → False) ∧ mr = 1 ∧
      ∀ {k : ℕ}, k < 6 → Rg (ιk 1) ((k + 1 : ℕ) : F7) (7 * (rq : C7)) →
        ((entCheck (M.a : F7) (M.b : F7) (M.d : F7)
          (rtAt (pt3 (M.a : F7) (M.b : F7) (M.d : F7))) E).2.getD (7 * B0 + C0) []).getD k
            true = false := by
  have hent := Int14.ent_ok hM hE
  have h1 : ‖θO‖ ≤ 1 := root_le_one hroot
  rcases hmE : E.m with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, rest⟩⟩⟩⟩
  · simp [entCheck, hmE] at hent
  · -- a rational centre
    rw [hmE] at hroot
    simp only [entCheck, hmE, Bool.and_eq_true] at hent
    obtain ⟨hcen, hres⟩ := hent
    have hθ := η_rat h1 hroot
    have hdisc : Ctr14.Disc θO := fun z hz =>
      disc_adjoin (ψ := ιk 1) (RingHom.id F7) (fun x => rfl) h1 hθ field_F7 (Loc14.mPol [m0])
        (Loc14.mPol_monic _) (by rw [Ctr14.natDegree_mPol]; norm_num)
        (by rw [Ctr14.aeval_mPol]; exact hroot) (Ctr14.ind_F7 m0) hz
    simp only [entCheck, hmE]
    exact ⟨hdisc, pole_core (ψ := ιk 1) (RingHom.id F7) (fun x => rfl) h1 hθ field_F7 hdisc hcen
      hres hm hβ ha hb hd ca cb cd hB0 hC0 cB cC hmr hr P hh hD hc⟩
  · -- a quadratic centre
    rw [hmE] at hroot
    simp only [entCheck, hmE, Bool.and_eq_true] at hent
    obtain ⟨⟨hcen, hfld⟩, hres⟩ := hent
    have hη := η_quad h1 hroot
    have hdisc : Ctr14.Disc θO := fun z hz =>
      disc_adjoin qκ (qhom1_κ (ιk 1) (ηO h1) hη) h1 (qhom1_θ (ιk 1) (ηO h1) hη) (field_QA hfld)
        (Loc14.mPol [m0, m1]) (Loc14.mPol_monic _) (by rw [Ctr14.natDegree_mPol]; norm_num)
        (by rw [Ctr14.aeval_mPol]; exact hroot) (Ctr14.ind_QA m0 m1) hz
    simp only [entCheck, hmE]
    exact ⟨hdisc, pole_core qκ (qhom1_κ (ιk 1) (ηO h1) hη) h1 (qhom1_θ (ιk 1) (ηO h1) hη)
      (field_QA hfld) hdisc hcen hres hm hβ ha hb hd ca cb cd hB0 hC0 cB cC hmr hr P hh hD hc⟩
  · -- a cubic centre
    rw [hmE] at hroot
    simp only [entCheck, hmE, Bool.and_eq_true] at hent
    obtain ⟨⟨hcen, hfld⟩, hres⟩ := hent
    have hη := η_cub h1 hroot
    have hdisc : Ctr14.Disc θO := fun z hz =>
      disc_adjoin cκ (chom_κ (ιk 1) (ηO h1) hη) h1 (chom_θ (ιk 1) (ηO h1) hη) (field_Cub hfld)
        (Loc14.mPol [m0, m1, m2]) (Loc14.mPol_monic _) (by rw [Ctr14.natDegree_mPol]; norm_num)
        (by rw [Ctr14.aeval_mPol]; exact hroot) (Ctr14.ind_Cub m0 m1 m2) hz
    simp only [entCheck, hmE]
    exact ⟨hdisc, pole_core cκ (chom_κ (ιk 1) (ηO h1) hη) h1 (chom_θ (ιk 1) (ηO h1) hη)
      (field_Cub hfld) hdisc hcen hres hm hβ ha hb hd ca cb cd hB0 hC0 cB cC hmr hr P hh hD hc⟩
  · simp [entCheck, hmE] at hent

/-! ## The census at an embedding -/

theorem mem_matRes {M : CMat} {E : CEnt} (hE : E ∈ M.ents) :
    (E, entCheck (M.a : F7) (M.b : F7) (M.d : F7) (rtAt (pt3 (M.a : F7) (M.b : F7) (M.d : F7)))
      E) ∈ matRes M := by
  unfold matRes
  exact List.mem_map.mpr ⟨E, hE, rfl⟩

/-- **What `covOK` says**: two open centres at a configuration coincide and are rational. -/
theorem cov_spec {rs : List (CEnt × (Bool × List (List Bool)))} (h : covOK rs = true) {n k : ℕ}
    (hn : n < 49) (hk : k < 6) {p q : CEnt × (Bool × List (List Bool))} (hp : p ∈ rs)
    (hq : q ∈ rs) (hop : openAt p n k = true) (hoq : openAt q n k = true) :
    p.1 = q.1 ∧ p.1.m.length = 1 := by
  simp only [covOK, List.all_eq_true, List.mem_range] at h
  have h4 := h n hn k hk p hp q hq
  simpa [hop, hoq] using h4

theorem openAt_true {p : CEnt × (Bool × List (List Bool))} {n k : ℕ} (h1 : p.1.nonE = false)
    (h2 : p.1.kill.contains (n / 7, n % 7) = false)
    (h3 : (p.2.2.getD n []).getD k true = false) : openAt p n k = true := by
  unfold openAt
  rw [h1, h2, h3]
  all_goals rfl

/-- **Proposition 14.8 at an embedding.** At a scalar pole every embedding lies in the disc of an
open centre of the census (not flagged, not killed, outside the mask). -/
theorem pole_place {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    {aq bq dq Bq Cq rq : ℚ} (ha : (aq : C7) * m = α) (hb : (bq : C7) * m = β)
    (hd : (dq : C7) * m = δ) {M : CMat} (hM : M ∈ mats) (ha0 : M.a < 7) (hb0 : M.b < 7)
    (hd0 : M.d < 7) (ca : ‖(aq : C7) - (M.a : C7)‖ < 1) (cb : ‖(bq : C7) - (M.b : C7)‖ < 1)
    (cd : ‖(dq : C7) - (M.d : C7)‖ < 1)
    (hreg : Cen22.regular (M.a : ZMod 7) (M.b : ZMod 7) (M.d : ZMod 7) = true) {B0 C0 : ℕ}
    (hB0 : B0 < 7) (hC0 : C0 < 7) (cB : ‖(Bq : C7) - (B0 : C7)‖ < 1)
    (cC : ‖(Cq : C7) - (C0 : C7)‖ < 1) {mr : ℕ} (hmr : 1 ≤ mr) (hr : ‖(rq : C7)‖ = 7 ^ mr)
    {x y X Y : C7}
    (P : Asm22.PtFacts (aq : C7) (bq : C7) (dq : C7) (Bq : C7) (Cq : C7) (rq : C7) m α β δ x y
      X Y) :
    ∃ E ∈ M.ents, ∃ θO : C7, mev E.m θO = 0 ∧ ‖(aq : C7) + X - θO‖ < 1 ∧
      ‖(aq : C7) + X‖ = 1 ∧ ‖hessDet (aq : C7) bq dq X Y‖ < 1 ∧ Ctr14.Disc θO ∧
      ‖Cubic22.qcub (aq : C7) bq dq θO‖ ≤ 7⁻¹ ∧ ‖Cubic22.dqcub (aq : C7) bq dq θO‖ = 1 ∧
      (‖(aq : C7) + X - θO‖ ^ 2 ≤ 7⁻¹ → False) ∧ mr = 1 ∧
      ∀ {k : ℕ}, k < 6 → Rg (ιk 1) ((k + 1 : ℕ) : F7) (7 * (rq : C7)) →
        openAt (E, entCheck (M.a : F7) (M.b : F7) (M.d : F7)
          (rtAt (pt3 (M.a : F7) (M.b : F7) (M.d : F7))) E) (7 * B0 + C0) k = true := by
  -- `b` is a unit
  have hb0z : (M.b : ZMod 7) ≠ 0 := Ctr14.regular_b hreg
  have hb0' : M.b ≠ 0 := fun h => hb0z (by rw [h, Nat.cast_zero])
  have nb0 : ‖(M.b : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one (coprime_seven hb0 hb0')
  have nb : ‖(bq : C7)‖ = 1 := by
    refine Ctr14.unit_of_close nb0 ?_
    rw [norm_sub_rev]
    exact cb
  have nm : ‖(m : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one hm
  have hβ : ‖(β : C7)‖ = 1 := by
    rw [← hb, norm_mul, nb, nm, mul_one]
  -- integrality
  have ia : ‖(aq : C7)‖ ≤ 1 := (rat_res_of_close ca).norm_le
  have ib : ‖(bq : C7)‖ ≤ 1 := nb.le
  have id : ‖(dq : C7)‖ ≤ 1 := (rat_res_of_close cd).norm_le
  have iB : ‖(Bq : C7)‖ ≤ 1 := (rat_res_of_close cB).norm_le
  have iC : ‖(Cq : C7)‖ ≤ 1 := (rat_res_of_close cC).norm_le
  have iX : ‖X‖ ≤ 1 := P.uX.le
  have iY : ‖Y‖ ≤ 1 := P.uY.le
  -- a small determinant
  have hr1 : 1 < ‖(rq : C7)‖ := by
    rw [hr]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hD : ‖hessDet (aq : C7) bq dq X Y‖ < 1 := pole_small P ia ib id iB iC hr1
  -- the disc of a centre
  obtain ⟨iR, iA, iJ⟩ := Int14.int_vals ia ib id iB iC iX iY
  have hR := Loc14.R_small ia ib id iB iC iX iY P.hD0 hD (Asm22.Psi_zero (P.hl 2 (by decide)))
    iR iA iJ
  have hq := Loc14.q_small ia ib id iB iC (nle_add ia iX) hD hR
  have hloc : Loc14.locOK M = true := List.all_eq_true.mp Loc14.locOK_all M hM
  obtain ⟨hh, E, hE, θO, hroot, hc⟩ := Loc14.locate ca cb cd nb P.uX P.uX1 P.uY P.uY1 hD hq hloc
    rfl rfl rfl
  obtain ⟨hdisc, hq0, hdq0, hsq, hm1, hmask⟩ :=
    pole_ent hM hE hroot hm hβ ha hb hd ca cb cd hB0 hC0 cB cC hmr hr P hh hD hc
  refine ⟨E, hE, θO, hroot, hc, hh, hD, hdisc, hq0, hdq0, hsq, hm1, fun {k} hk hr' => ?_⟩
  -- the point
  have h1x : (1 : C7) - x ≠ 0 := fun h => by
    have := P.u1x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have h1y : (1 : C7) - y ≠ 0 := fun h => by
    have := P.u1y
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hXd : x / (1 - x) = X := (eq_div_of_mul_eq h1x P.hXx).symm
  have hYd : y / (1 - y) = Y := (eq_div_of_mul_eq h1y P.hYy).symm
  have nθ : ‖θO‖ = 1 := Ctr14.unit_of_close hh hc
  -- the digits
  have ja : Nat.Coprime 7 aq.den := SemTr14.coprime_den_of_norm_le ia
  have jb : Nat.Coprime 7 bq.den := SemTr14.coprime_den_of_norm_le ib
  have jd : Nat.Coprime 7 dq.den := SemTr14.coprime_den_of_norm_le id
  have jB : Nat.Coprime 7 Bq.den := SemTr14.coprime_den_of_norm_le iB
  have jC : Nat.Coprime 7 Cq.den := SemTr14.coprime_den_of_norm_le iC
  have da : (qmod 2 aq).val % 7 = M.a := Eis14N.digit2 ja ha0 ca
  have db : (qmod 2 bq).val % 7 = M.b := Eis14N.digit2 jb hb0 cb
  have dd : (qmod 2 dq).val % 7 = M.d := Eis14N.digit2 jd hd0 cd
  have dB : (qmod 2 Bq).val % 7 = B0 := Eis14N.digit2 jB hB0 cB
  have dC : (qmod 2 Cq).val % 7 = C0 := Eis14N.digit2 jC hC0 cC
  have hpsi2 : Psi (aq : C7) bq dq Bq Cq (x / (1 - x)) (y / (1 - y)) 2 = 0 := by
    rw [hXd, hYd]
    exact Asm22.Psi_zero (P.hl 2 (by decide))
  -- not a flagged centre
  have hnE : E.nonE = false := by
    cases hn : E.nonE
    · rfl
    · exfalso
      obtain ⟨m0, hm0, hm7, hmem⟩ := Cen14N.nonE_bridge hM hE hn
      rw [hm0] at hroot
      obtain ⟨hθ', nθ', hc', cx, cy⟩ := lift_facts hm7 (mev1 hroot) nθ nb.le P.hXx P.hYy P.u1x
        P.u1y P.uX P.uX1 P.uY P.uY1 hD hc
      have hN := Cen14N.nChk_ok hmem
      have hε : ‖Ctr14.epsC m α β δ aq bq dq (((7 - m0) % 7 : ℕ) : C7)‖ ≤ 7⁻¹ ^ 2 :=
        Eis14N.noneis_eps ⟨M.a, M.b, M.d, 0, 0, (7 - m0) % 7⟩ hN ja jb jd da db dd hm ha hb hd
          P.E1 P.E2 cx cy
      have hcen' : ‖Cubic22.qcub (aq : C7) bq dq
            ((aq : C7) + Brg14.Xc ((7 - m0) % 7) (aq : C7))‖ ≤ 7⁻¹ ∧
          ‖Cubic22.dqcub (aq : C7) bq dq ((aq : C7) + Brg14.Xc ((7 - m0) % 7) (aq : C7))‖ = 1 :=
        Eis14.centre_ent ⟨M.a, M.b, M.d, 0, 0, (7 - m0) % 7⟩
          (Cen14N.nChk_spec hN).2.2.2.2.2.2.2.2 ja jb jd da db dd
      have hXc : (aq : C7) + Brg14.Xc ((7 - m0) % 7) (aq : C7) = (((7 - m0) % 7 : ℕ) : C7) := by
        unfold Brg14.Xc
        ring
      rw [hXc] at hcen'
      have hS : ∀ p ∈ ({(x, y)} : Finset (C7 × C7)),
          (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
          ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
          ‖hessDet (aq : C7) bq dq (p.1 / (1 - p.1)) (p.2 / (1 - p.2))‖ < 1 ∧
          ‖(aq : C7) + p.1 / (1 - p.1) - (((7 - m0) % 7 : ℕ) : C7)‖ < 1 := by
        intro p hp
        rw [Finset.mem_singleton] at hp
        subst hp
        simp only
        rw [hXd, hYd]
        exact ⟨P.E1, P.E2, P.ux, P.u1x, P.uy, P.u1y, hD, hc'⟩
      obtain ⟨-, -, hNb⟩ := Ctr14.tau_cases hm hβ ha hb hd (disc_nat _) nθ' hcen'.1 hcen'.2 _ hS
        (Finset.singleton_nonempty _)
      have h2 := hNb hε (x, y) (Finset.mem_singleton_self _)
      simp only at h2
      rw [hXd] at h2
      exact hsq (sq_shift hθ' h2)
  -- not a killed shift residue
  have e1 : (7 * B0 + C0) / 7 = B0 := by omega
  have e2 : (7 * B0 + C0) % 7 = C0 := by omega
  have hkill : E.kill.contains ((7 * B0 + C0) / 7, (7 * B0 + C0) % 7) = false := by
    rw [e1, e2]
    cases hk' : E.kill.contains (B0, C0)
    · rfl
    · exfalso
      rcases Cen14N.kill_bridge hM hE (List.contains_iff.mp hk') with
        ⟨m0, hm0, hm7, hmem⟩ | ⟨m0, m1, hm0, hmem⟩
      · -- a rational kill
        rw [hm0] at hroot
        obtain ⟨-, -, -, cx, cy⟩ := lift_facts hm7 (mev1 hroot) nθ nb.le P.hXx P.hYy P.u1x
          P.u1y P.uX P.uX1 P.uY P.uY1 hD hc
        exact Eis14N.kill_rat hmem ja jb jd jB jC da db dd dB dC hm ha hb hd P.E1 P.E2 cx cy hpsi2
      · -- a quadratic kill
        rw [hm0] at hroot
        have hθ7 : θO7 nθ.le * θO7 nθ.le = -((m0 : ℕ) : O7) - ((m1 : ℕ) : O7) * θO7 nθ.le := by
          rw [← sq]
          apply Subtype.ext
          simp [θO7, mev2 hroot]
        obtain ⟨cx, cy⟩ := near_base nb.le nθ P.hXx P.hYy P.u1x P.u1y P.uX P.uX1 P.uY P.uY1 hD hc
        have cx' : ‖x - Brg14Q.xq (θO7 nθ.le) (aq : C7)‖ < 1 := by
          rw [← Eis14N.bxq_eq]
          exact cx
        have cy' : ‖y - Brg14Q.yq (θO7 nθ.le) (bq : C7) (dq : C7)‖ < 1 := by
          rw [← Eis14N.byq_eq]
          exact cy
        exact Eis14N.kill_q hmem hθ7 ja jb jd jB jC da db dd dB dC hm ha hb hd P.E1 P.E2 cx' cy'
          rq (by rw [hXd, hYd]; exact (Asm22.Psi_one P.h1).trans (mul_comm _ _)) hpsi2
  exact openAt_true hnE hkill (hmask hk hr')

/-! ## The row bound -/

/-- At most three embeddings, by injectivity into a set of at most three points. -/
theorem card_le_three {ι : Type*} [Fintype ι] (f : ι → C7 × C7) (hf : Function.Injective f)
    (S : Finset (C7 × C7)) (hS : ∀ i, f i ∈ S) (h3 : S.card ≤ 3) : Fintype.card ι ≤ 3 := by
  classical
  have hsub : Finset.univ.image f ⊆ S := fun p hp => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact hS i
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ] at h
  omega

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 4000000 in
/-- **Row `U0.int` for a scalar pole.** The hypotheses of `Int14.finrank_le_four_int`, but
`‖r‖ > 1`. Then `[K : ℚ] ≤ 3`. -/
theorem finrank_le_four_pole {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hreg : Cen22.regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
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
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have hU : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖Ncap.emb σ x‖ = 1 ∧ ‖Ncap.emb σ (1 - x)‖ = 1 ∧
      ‖Ncap.emb σ y‖ = 1 ∧ ‖Ncap.emb σ (1 - y)‖ = 1 := by
    intro σ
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
  -- the residues of the shifts, the order of the pole
  obtain ⟨B0, hB0, cB⟩ := UCap.exists_res hB
  obtain ⟨C0, hC0, cC⟩ := UCap.exists_res hC
  obtain ⟨mr, hmr, hrm⟩ := pole_exp hr
  obtain ⟨M, hM, hMa, hMb, hMd⟩ := Int14.mat_of_regular ha0 hb0 hd0 hreg
  subst hMa hMb hMd
  -- `b` and `β` are units
  have hb0z : (M.b : ZMod 7) ≠ 0 := Ctr14.regular_b hreg
  have hb0' : M.b ≠ 0 := fun h => hb0z (by rw [h, Nat.cast_zero])
  have nb0 : ‖(M.b : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one (coprime_seven hb0 hb0')
  have nb : ‖(bq : C7)‖ = 1 := by
    refine Ctr14.unit_of_close nb0 ?_
    rw [norm_sub_rev]
    exact cb
  have nm : ‖(m : C7)‖ = 1 := NahmDR.Branch7.C7.norm_natCast_eq_one hm
  have hβ : ‖(β : C7)‖ = 1 := by
    rw [← hbC, norm_mul, nb, nm, mul_one]
  -- every place
  have hP := fun σ : K →ₐ[ℚ] PadicAlgCl 7 =>
    pole_place hm haC hbC hdC hM ha0 hb0 hd0 ca cb cd hreg hB0 hC0 cB cC hmr hrm (hpt σ)
  -- one place
  have hcardK := Branch7.card_embeddings (K := K)
  have hpos : 0 < Fintype.card (K →ₐ[ℚ] PadicAlgCl 7) := by
    rw [hcardK]
    exact Module.finrank_pos
  obtain ⟨σ0⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨E0, hE0, θ0, hroot0, hc0, hh0, -, hdisc0, hq0, hdq0, hsq0, hm1, hop0⟩ := hP σ0
  subst hm1
  -- the residue of `r' = 7r`
  have n7r : ‖((7 * rq : ℚ) : C7)‖ = 1 := by
    rw [Rat.cast_mul, Rat.cast_ofNat, norm_mul, NahmDR.Gauss7.C7.norm_seven, hrm, pow_one]
    norm_num
  obtain ⟨r0, hr07, hres0, hr00⟩ := rat_res n7r.le
  have hr0z : r0 ≠ 0 := fun h0 => by
    have h := hr00.mp h0
    rw [n7r] at h
    exact lt_irrefl _ h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k + 1 = r0 := ⟨r0 - 1, by omega⟩
  have hk6 : k < 6 := by omega
  have hrk : Rg (ιk 1) ((k + 1 : ℕ) : F7) (7 * (rq : C7)) := by
    rw [hk]
    have h := hres0
    rwa [Rat.cast_mul, Rat.cast_ofNat] at h
  -- one open centre, and it is rational
  have hcov : covOK (matRes M) = true := by
    have h := Int14.mats_ok hM
    simp only [matOK, Bool.and_eq_true] at h
    exact h.2
  have hn49 : 7 * B0 + C0 < 49 := by omega
  have hlen : E0.m.length = 1 :=
    (cov_spec hcov hn49 hk6 (mem_matRes hE0) (mem_matRes hE0) (hop0 hk6 hrk) (hop0 hk6 hrk)).2
  obtain ⟨m0, hm0⟩ := List.length_eq_one_iff.mp hlen
  have hθ0 : θ0 = -(m0 : C7) := by
    rw [hm0] at hroot0
    exact mev1 hroot0
  have nθ0 : ‖θ0‖ = 1 := Ctr14.unit_of_close hh0 hc0
  have hall : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖(aq : C7) + Ncap.emb σ (x / (1 - x)) - θ0‖ < 1 ∧
        ‖hessDet (aq : C7) bq dq (Ncap.emb σ (x / (1 - x))) (Ncap.emb σ (y / (1 - y)))‖ < 1 := by
    intro σ
    obtain ⟨E, hE, θ, hroot, hc, -, hDσ, -, -, -, -, -, hop⟩ := hP σ
    have hEE : E = E0 :=
      (cov_spec hcov hn49 hk6 (mem_matRes hE) (mem_matRes hE0) (hop hk6 hrk) (hop0 hk6 hrk)).1
    rw [hEE, hm0] at hroot
    rw [hθ0, ← mev1 hroot]
    exact ⟨hc, hDσ⟩
  -- the points of all places, in the disc of the rational centre `θ₀`
  have hfr : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      Ncap.emb σ x / (1 - Ncap.emb σ x) = Ncap.emb σ (x / (1 - x)) ∧
        Ncap.emb σ y / (1 - Ncap.emb σ y) = Ncap.emb σ (y / (1 - y)) := by
    intro σ
    have P := hpt σ
    have h1x' : (1 : C7) - Ncap.emb σ x ≠ 0 := fun h => by
      have := P.u1x
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have h1y' : (1 : C7) - Ncap.emb σ y ≠ 0 := fun h => by
      have := P.u1y
      rw [h, norm_zero] at this
      exact zero_ne_one this
    exact ⟨(eq_div_of_mul_eq h1x' P.hXx).symm, (eq_div_of_mul_eq h1y' P.hYy).symm⟩
  have hS : ∀ p ∈ Finset.univ.image
      (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (Ncap.emb σ x, Ncap.emb σ y)),
      (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
      ‖hessDet (aq : C7) bq dq (p.1 / (1 - p.1)) (p.2 / (1 - p.2))‖ < 1 ∧
      ‖(aq : C7) + p.1 / (1 - p.1) - θ0‖ < 1 := by
    intro p hp
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hp
    have P := hpt σ
    obtain ⟨hcσ, hDσ⟩ := hall σ
    dsimp only
    rw [(hfr σ).1, (hfr σ).2]
    exact ⟨P.E1, P.E2, P.ux, P.u1x, P.uy, P.u1y, hDσ, hcσ⟩
  have hmem0 : (Ncap.emb σ0 x, Ncap.emb σ0 y) ∈ Finset.univ.image
      (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (Ncap.emb σ x, Ncap.emb σ y)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ σ0)
  obtain ⟨hdich, hE3, hN3⟩ :=
    Ctr14.tau_cases hm hβ haC hbC hdC hdisc0 nθ0 hq0 hdq0 _ hS ⟨_, hmem0⟩
  -- the centre is Eisenstein
  have h7 : ‖Ctr14.epsC m α β δ aq bq dq θ0‖ = 7⁻¹ := by
    rcases hdich with h | h
    · exact h
    · exfalso
      have h2 := hN3 h _ hmem0
      dsimp only at h2
      rw [(hfr σ0).1] at h2
      exact hsq0 h2
  have hcard3 := (hE3 h7).1
  -- at most three places
  have hinj : Function.Injective
      (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (Ncap.emb σ x, Ncap.emb σ y)) :=
    fun σ τ h => Branch7.embedding_ext hgen (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [← hcardK]
  exact le_trans (card_le_three _ hinj _ (fun σ => Finset.mem_image_of_mem _ (Finset.mem_univ σ))
    hcard3) (by norm_num)

/-- **Row `U0.int`.** Regular residue matrix, integral shifts, any rational scalar `λ₁ = r`:
`[K : ℚ] ≤ 4`. -/
theorem finrank_le_four_reg {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m)
    (aq bq dq Bq Cq rq : ℚ) (haq : aq * m = α) (hbq : bq * m = β) (hdq : dq * m = δ)
    {a0 b0 d0 : ℕ} (ha0 : a0 < 7) (hb0 : b0 < 7) (hd0 : d0 < 7)
    (ca : ‖(aq : C7) - (a0 : C7)‖ < 1) (cb : ‖(bq : C7) - (b0 : C7)‖ < 1)
    (cd : ‖(dq : C7) - (d0 : C7)‖ < 1)
    (hreg : Cen22.regular (a0 : ZMod 7) (b0 : ZMod 7) (d0 : ZMod 7) = true)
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
  · exact Int14.finrank_le_four_int hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0 hd0 ca cb cd hreg
      hB hC h hgen hx1 hy1 E1 E2 hDK hl1 hl gX gX1 gY gY1
  · exact finrank_le_four_pole hm aq bq dq Bq Cq rq haq hbq hdq ha0 hb0 hd0 ca cb cd hreg
      hB hC h hgen hx1 hy1 E1 E2 hDK hl1 hl gX gX1 gY gY1

end NahmDR.Pole14
