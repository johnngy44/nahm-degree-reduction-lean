import NahmDR.UCensus

/-!
# The facts at a determinant-unit place with a shift pole

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition
`canx:up:prop:unitpart` and Theorem 2.2 (i), in the case `v₇(h) > 0`, `τ ∈ ℤ₇` and
`k = -min(v₇ B, v₇ C) > 0`.

**At most one unit place (`u_card_le_one`).** At every determinant-unit place the shifts have the
same pole (`UPlace.upoint_shift`), `ρ = r/B²` is integral, and the residue equations hold
(`UTop.upoint_residue`). The rational numbers `τ`, `t = C/B`, `ρ` have residues
`(τ₀, t₀, ρ₀)`, the same at every place. If this class is not one of the curve classes
`(0, 1, 0)` and `(1, -1, 4)`, the census (`UCensus.census_point`) puts `q = 1/(τ + Y)` at every
unit place in the residue class of the certificate root, and then `p = 1/(1 + X) ≡ 2ρ - t²q`
too. So all unit places have the same residues of `X` and `y`, and there is at most one
(`UCount.u_embeddings_le_one`).

**Theorem (i) (`finrank_le_two_pole`).** With `HPos.finrank_le_two_of_ucap`: `[K : ℚ] ≤ 2`.

The two curve classes are excluded by the hypotheses `hnc0`, `hnc1`; they are the flat family
`X + Y + 1 = 0` and the product curve `XY = 1` of the paper's census, which need the
arbitrary-depth argument of Lemma `canx:up:lem:extra`.
-/

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Shift11
  NahmDR.Chart1 NahmDR.Chart2 NahmDR.Thm1114 NahmDR.Ncap NahmDR.Units7 NahmDR.Excl7
  NahmDR.UPlace NahmDR.UTop NahmDR.UCensusData NahmDR.UCensus

namespace NahmDR.UCap

/-- **Residues of integral rationals.** -/
theorem exists_res {a : ℚ} (ha : ‖(a : C7)‖ ≤ 1) : ∃ n : ℕ, n < 7 ∧ ‖(a : C7) - n‖ < 1 := by
  have nR : ‖(a : C7)‖ = ‖(a : ℚ_[7])‖ := by rw [← map_ratCast ιQ, norm_ιQ]
  have ha' : ‖(a : ℚ_[7])‖ ≤ 1 := by rw [← nR]; exact ha
  obtain ⟨b, hb⟩ : ∃ b : ℤ_[7], (b : ℚ_[7]) = a := ⟨⟨a, ha'⟩, rfl⟩
  obtain ⟨n, hn, hx⟩ := PadicInt.exists_mem_range b
  refine ⟨n, hn, ?_⟩
  have h1 : ‖b - n‖ < 1 := PadicInt.mem_nonunits.mp ((IsLocalRing.mem_maximalIdeal _).mp hx)
  have e : ιC (b - n) = (a : C7) - n := by
    rw [map_sub, map_natCast]
    congr 1
    show ιQ (b : ℚ_[7]) = _
    rw [hb, map_ratCast]
  rw [← e, norm_ιC]
  exact h1

variable {K : Type*} [Field K] [CharZero K]

/-- **The facts at a determinant-unit place with a shift pole.** -/
theorem ufacts {s M0 N M : ℕ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N)
    (hM : M = 7 ^ s * M0) (hq τq Bq Cq rq : ℚ) (h τ : ℤ_[7])
    (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K} (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hk : 1 < max ‖(Bq : ℚ_[7])‖ ‖(Cq : ℚ_[7])‖)
    (σ : K →ₐ[ℚ] PadicAlgCl 7) (hUx : ‖emb σ x‖ = 1) (hUy : ‖emb σ y‖ = 1)
    (hU1x : ‖emb σ (1 - x)‖ = 1) (hU1y : ‖emb σ (1 - y)‖ = 1)
    (hUD : ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1)
    {p q t ρ : C7} (hp : p = (1 + emb σ X)⁻¹) (hqd : q = ((τq : C7) + emb σ (y / (1 - y)))⁻¹)
    (ht : t = ((Cq / Bq : ℚ) : C7)) (hρ : ρ = ((rq / Bq ^ 2 : ℚ) : C7)) :
    ‖q‖ = 1 ∧ ‖q * τq - 1‖ = 1 ∧ ‖q * τq - q - 1‖ = 1 ∧ ‖p‖ = 1 ∧ ‖p - 1‖ = 1 ∧ ‖t‖ = 1 ∧
      ‖ρ‖ ≤ 1 ∧ ‖p + t ^ 2 * q - 2 * ρ‖ < 1 ∧
      ‖p * (p - 1) - t ^ 3 * q * (q * τq - 1) * (q * τq - q - 1)‖ < 1 ∧
      ‖2 * p - 1 + t * (3 * q ^ 2 * (τq : C7) ^ 2 - 3 * q ^ 2 * τq - 4 * q * τq + 2 * q + 1)‖
        < 1 := by
  -- facts in `K`
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have h1X1 : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  -- the letters
  have nX : ‖emb σ X‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) hXx
    simp only [map_mul, norm_mul, hU1x, hUx, mul_one] at e
    exact e
  have n1X : ‖1 + emb σ X‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) h1X1
    simp only [map_mul, map_add, map_one, norm_mul, norm_one, hU1x, mul_one] at e
    exact e
  have nY : ‖emb σ (y / (1 - y))‖ = 1 := by
    rw [map_div₀, norm_div, hUy, hU1y, div_one]
  have n1Y : ‖1 + emb σ (y / (1 - y))‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) h1Y1
    simp only [map_mul, map_add, map_one, norm_mul, norm_one, hU1y, mul_one] at e
    exact e
  -- the parameters
  have hιh : ιC h = (hq : C7) := by
    show ιQ (h : ℚ_[7]) = _
    rw [hh, map_ratCast]
  have hιτ : ιC τ = (τq : C7) := by
    show ιQ (τ : ℚ_[7]) = _
    rw [hτ, map_ratCast]
  have hnh := norm_h_eq hM0 hN hM hNM
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hh' : ‖(hq : C7)‖ < 1 := by
    rw [← hιh, hnh]
    exact rpow7_lt_one hs'
  have hτ' : ‖(τq : C7)‖ ≤ 1 := by
    rw [← hιτ, norm_ιC]
    exact PadicInt.norm_le_one τ
  have nR : ∀ q : ℚ, ‖(q : C7)‖ = ‖(q : ℚ_[7])‖ := fun q => by rw [← map_ratCast ιQ, norm_ιQ]
  -- `D` and `τ + Y`
  have hDσ : emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y))) =
      hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ (y / (1 - y))) := by
    rw [map_hessDet (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ)]
  have nD : ‖hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ (y / (1 - y)))‖ = 1 := by
    rw [← hDσ]
    exact hUD
  have hD0 : hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ (y / (1 - y))) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at nD
    exact zero_ne_one nD
  have nτY : ‖(τq : C7) + emb σ (y / (1 - y))‖ = 1 := by
    have e : (1 + emb σ X) * ((τq : C7) + emb σ (y / (1 - y))) =
        hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ (y / (1 - y))) + (hq : C7) ^ 2 := by
      rw [hessDet]
      ring
    have hsq : ‖(hq : C7) ^ 2‖ < ‖hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X)
        (emb σ (y / (1 - y)))‖ := by
      rw [nD, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hh' two_ne_zero
    have e2 := congrArg norm e
    rw [norm_mul, n1X, one_mul, ultra_norm_add_of_lt hsq, nD] at e2
    exact e2
  -- the coefficient equations
  have l1 := congrArg (emb σ) hlam1
  rw [map_lam (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
    map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ),
    map_ratCast (emb σ)] at l1
  have l2 := congrArg (emb σ) hlam2
  rw [map_lam (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
    map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_zero] at l2
  have l3 := congrArg (emb σ) hlam3
  rw [map_lam (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
    map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_zero] at l3
  have p2 : Psi 1 (-(hq : C7)) (τq : C7) (Bq : C7) (Cq : C7) (emb σ X)
      (emb σ (y / (1 - y))) 2 = 0 := by
    rw [Psi, l2, mul_zero]
  -- `‖B‖ = ‖C‖ > 1`
  have hshift := upoint_shift nX n1X nY n1Y nτY hh' hτ' hD0 p2
  have hBC : ‖(Bq : ℚ_[7])‖ = ‖(Cq : ℚ_[7])‖ := by
    rcases lt_trichotomy ‖(Cq : ℚ_[7])‖ ‖(Bq : ℚ_[7])‖ with hlt | heq | hgt
    · exfalso
      have hB1 : 1 < ‖(Bq : ℚ_[7])‖ := by rwa [max_eq_left hlt.le] at hk
      exact hshift.1 (by rw [nR]; exact hB1) (by rw [nR, nR]; exact hlt)
    · exact heq.symm
    · exfalso
      have hC1 : 1 < ‖(Cq : ℚ_[7])‖ := by rwa [max_eq_right hgt.le] at hk
      exact hshift.2 (by rw [nR]; exact hC1) (by rw [nR, nR]; exact hgt)
  have hB1 : 1 < ‖(Bq : ℚ_[7])‖ := by rwa [max_eq_left (le_of_eq hBC.symm)] at hk
  have hB1C : 1 < ‖(Bq : C7)‖ := by rw [nR]; exact hB1
  have hBCC : ‖(Cq : C7)‖ = ‖(Bq : C7)‖ := by rw [nR, nR]; exact hBC.symm
  have nB : 0 < ‖(Bq : C7)‖ := by linarith
  -- `‖r‖ ≤ ‖B‖²`
  have hr : ‖(rq : C7)‖ ≤ ‖(Bq : C7)‖ ^ 2 := by
    have hψ := upoint_psi1_le (B := (Bq : C7)) (C := (Cq : C7)) nX.le nY.le hh'.le hτ' hD0
      (M := ‖(Bq : C7)‖) hB1C.le le_rfl hBCC.le
    rw [Psi, l1, norm_mul, norm_pow, nD, one_pow, one_mul] at hψ
    exact hψ
  -- the residue equations
  have ht' : t = (Cq : C7) / (Bq : C7) := by rw [ht, Rat.cast_div]
  have hρ' : ρ = (rq : C7) / (Bq : C7) ^ 2 := by rw [hρ, Rat.cast_div, Rat.cast_pow]
  obtain ⟨R1, R2, R3⟩ := upoint_residue nX n1X nY nτY hh' hτ' hD0 hB1C hBCC l1 l2 l3 hp hqd ht' hρ'
  -- the units
  have h1X0 : 1 + emb σ X ≠ 0 := fun e => by rw [e, norm_zero] at n1X; exact zero_ne_one n1X
  have hτY0 : (τq : C7) + emb σ (y / (1 - y)) ≠ 0 := fun e => by
    rw [e, norm_zero] at nτY
    exact zero_ne_one nτY
  have e1 : (1 + emb σ X) * p = 1 := by rw [hp, mul_inv_cancel₀ h1X0]
  have e2 : ((τq : C7) + emb σ (y / (1 - y))) * q = 1 := by rw [hqd, mul_inv_cancel₀ hτY0]
  have nq : ‖q‖ = 1 := by rw [hqd, norm_inv, nτY, inv_one]
  have np : ‖p‖ = 1 := by rw [hp, norm_inv, n1X, inv_one]
  have u2 : ‖q * τq - 1‖ = 1 := by
    have e : q * (τq : C7) - 1 = -(emb σ (y / (1 - y)) * q) := by linear_combination e2
    rw [e, norm_neg, norm_mul, nY, nq, one_mul]
  have u3 : ‖q * τq - q - 1‖ = 1 := by
    have e : q * (τq : C7) - q - 1 = -((1 + emb σ (y / (1 - y))) * q) := by linear_combination e2
    rw [e, norm_neg, norm_mul, n1Y, nq, one_mul]
  have np1 : ‖p - 1‖ = 1 := by
    have e : p - 1 = -(emb σ X * p) := by linear_combination e1
    rw [e, norm_neg, norm_mul, nX, np, one_mul]
  have nt : ‖t‖ = 1 := by
    rw [ht', norm_div, hBCC, div_self nB.ne']
  have nρ : ‖ρ‖ ≤ 1 := by
    rw [hρ', norm_div, norm_pow]
    exact (div_le_one (pow_pos nB 2)).mpr hr
  exact ⟨nq, u2, u3, np, np1, nt, nρ, R1, R2, R3⟩

end NahmDR.UCap
