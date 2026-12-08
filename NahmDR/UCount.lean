import NahmDR.TPlace

/-!
# At most one determinant-unit place over a residue point

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section
"The determinant-unit part", paragraph "Why local units give unique lifts", in the case
`v₇(h) > 0`, `τ ∈ ℤ₇`: at a unit place the Nahm Jacobian is a unit, so each residue point
has at most one lift.

**Statement (`ucore`).** Let `7 ∤ N d`, `7 ∣ M`, `α = 2Nd`, `γ = 2Md` and `e₁, e₂ ∈ ℕ` with
`e₂ = e₁ + ατ`. Let `S ⊂ ℂ₇²` be a finite set of points `(X, y)` with `X, 1 + X, y, 1 - y`
units, all in the residue disc of one of them `(X₀, y₀)`, with `‖y/(1 - y) + τ‖ = 1` and the
two signed Nahm equations

  `X^{2N} = y^{2M}`,   `(1 - y)^α X^γ y^{e₁} = y^{e₂} (1 + X)^γ`.

Then `|S| ≤ 1`.

**Proof.** As in `TCount.tcore`: `y/y₀ = (1 + u)ᴺ`, `X/X₀ = (1 + u)ᴹ`, and the second equation
becomes `F(u) = 0` with `F(0) = 0`. Now the linear coefficient is a unit:

  `[u] F = -αN(Y₀ + τ) + Mγ(1 - Z₀)`     (`coeff_one_Fser`),

since `Y₀ + τ` is a unit and `7 ∣ M`. Strassmann gives at most one zero (`card_le_one`).

**Embeddings (`u_embeddings_le_one`).** If all unit places with `‖D‖ = 1` have the same
residues of `X` and `y`, there is at most one of them.
-/

set_option linter.unusedSectionVars false

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Chart1 NahmDR.Excl7
  NahmDR.TPoint NahmDR.TCount NahmDR.Thm1114 NahmDR.Ncap

namespace NahmDR.UCount

/-! ## The linear coefficient -/

section Coeff

variable {R : Type*} [CommRing R]

theorem coeff_one_Fser (a z : R) (N M α γ e1 e2 : ℕ) :
    coeff 1 (Fser a z N M α γ e1 e2) =
      (α : R) * (a * N) + ((M * γ : ℕ) : R) + ((N * e1 : ℕ) : R) -
        (((N * e2 : ℕ) : R) + (γ : R) * (z * M)) := by
  obtain ⟨n0, n1, -⟩ := coeff_one_add_X_pow (R := R) N
  obtain ⟨m0, m1, -⟩ := coeff_one_add_X_pow (R := R) M
  obtain ⟨g0, g1, -⟩ := coeff_one_add_X_pow (R := R) (M * γ)
  obtain ⟨f0, f1, -⟩ := coeff_one_add_X_pow (R := R) (N * e1)
  obtain ⟨k0, k1, -⟩ := coeff_one_add_X_pow (R := R) (N * e2)
  obtain ⟨s0, s1, -⟩ := coeff_shift ((1 + X) ^ N) a n0
  obtain ⟨t0, t1, -⟩ := coeff_shift ((1 + X) ^ M) z m0
  rw [n1] at s1
  rw [m1] at t1
  obtain ⟨p0, p1, -⟩ := coeff_pow_of_one _ s0 α
  obtain ⟨v0, v1, -⟩ := coeff_pow_of_one _ t0 γ
  rw [s1] at p1
  rw [t1] at v1
  rw [Fser, map_sub]
  simp only [coeff_one_mul', coeff_zero_mul', p0, p1, g0, g1, f0, f1, k0, k1, v0, v1]
  ring

end Coeff

/-! ## Strassmann with a unit linear coefficient -/

theorem card_le_one (a : ℕ → C7) (ha1 : ∀ n, ‖a n‖ ≤ 1) (ha0 : a 0 = 0) (h1 : ‖a 1‖ = 1)
    (T : Finset C7) (hT : ∀ t ∈ T, ‖t‖ < 1 ∧ StrassmannC.ev a t = 0) : T.card ≤ 1 := by
  classical
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · rw [hTe, Finset.card_empty]
    norm_num
  obtain ⟨c, hcT, hcmax⟩ := Finset.exists_max_image T (fun t => ‖t‖) hTne
  by_cases hc0 : c = 0
  · have hsub : ∀ t ∈ T, t = 0 := fun t ht => by
      have := hcmax t ht
      rw [hc0, norm_zero] at this
      exact norm_le_zero_iff.mp this
    exact Finset.card_le_one.mpr fun s hs t ht => by rw [hsub s hs, hsub t ht]
  have hc1 : ‖c‖ < 1 := (hT c hcT).1
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hnull : StrassmannC.Null fun n => a n * c ^ n := by
    refine StrassmannC.Null.of_le (c := fun n => c ^ n) ?_ fun n => ?_
    · show Filter.Tendsto (fun n => ‖c ^ n‖) Filter.atTop (nhds 0)
      simp only [norm_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hc1
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha1 n)
  have hS : ∀ x ∈ T, ‖x‖ ≤ ‖c‖ ∧ StrassmannC.ev a x = 0 := fun x hx => ⟨hcmax x hx, (hT x hx).2⟩
  have hbig : ∀ n, 2 ≤ n → ‖a n‖ * ‖c‖ ^ n < ‖c‖ ^ 1 := fun n hn =>
    (mul_le_of_le_one_left (by positivity) (ha1 n)).trans_lt
      (pow_lt_pow_right_of_lt_one₀ hcpos hc1 (by omega))
  refine card_zeros_C7_le a hc0 hnull 1 (fun n => ?_) (fun n hn => ?_) T hS
  · rw [h1, one_mul]
    match n with
    | 0 => rw [ha0, norm_zero, zero_mul]; positivity
    | 1 => rw [h1, one_mul]
    | n + 2 => exact (hbig (n + 2) (by omega)).le
  · rw [h1, one_mul]
    exact hbig n (by omega)

/-! ## The local count -/

/-- `‖[u] F‖ = 1` from `[u] F = -αN ε + Mγ(1 - z)`. -/
theorem norm_one_coeff {a1 Nc αc γc Mc zc ε : C7} (nN : ‖Nc‖ = 1) (nα : ‖αc‖ = 1)
    (nγ : ‖γc‖ ≤ 1) (nM : ‖Mc‖ < 1) (nz : ‖zc‖ ≤ 1) (hε : ‖ε‖ = 1)
    (key : a1 = -(αc * Nc * ε) + Mc * (γc * (1 - zc))) : ‖a1‖ = 1 := by
  have hlead : ‖-(αc * Nc * ε)‖ = 1 := by
    rw [norm_neg, norm_mul, norm_mul, nα, nN, hε]
    norm_num
  have h1z : ‖1 - zc‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact ultra_add_le (le_of_eq norm_one) (by rw [norm_neg]; exact nz)
  have hrest : ‖Mc * (γc * (1 - zc))‖ < ‖-(αc * Nc * ε)‖ := by
    rw [hlead, norm_mul, norm_mul]
    calc ‖Mc‖ * (‖γc‖ * ‖1 - zc‖) ≤ ‖Mc‖ * 1 :=
          mul_le_mul_of_nonneg_left (mul_le_one₀ nγ (norm_nonneg _) h1z) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact nM
  rw [key, ultra_norm_add_of_lt hrest, hlead]

/-- **At most one determinant-unit point over one residue point.** -/
theorem ucore {N M d e1 e2 : ℕ} (hN : Nat.Coprime 7 N) (hd : Nat.Coprime 7 d) (hM : 7 ∣ M)
    {τ : C7} (he : (e2 : C7) = e1 + ((2 * N * d : ℕ) : C7) * τ)
    (S : Finset (C7 × C7)) (X0 y0 : C7) (hp0 : (X0, y0) ∈ S)
    (hS : ∀ p ∈ S, ‖p.1‖ = 1 ∧ ‖1 + p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
      p.1 ^ (2 * N) = p.2 ^ (2 * M) ∧
      (1 - p.2) ^ (2 * N * d) * p.1 ^ (2 * M * d) * p.2 ^ e1 =
        p.2 ^ e2 * (1 + p.1) ^ (2 * M * d) ∧
      ‖p.2 / (1 - p.2) + τ‖ = 1 ∧ ‖p.1 - X0‖ < 1 ∧ ‖p.2 - y0‖ < 1) :
    S.card ≤ 1 := by
  classical
  obtain ⟨nX0, n1X0, ny0, n1y0, E10, E20, hε, -, -⟩ := hS (X0, y0) hp0
  simp only at nX0 n1X0 ny0 n1y0 E10 E20 hε
  have hX00 := norm_unit nX0
  have h1X00 := norm_unit n1X0
  have hy00 := norm_unit ny0
  have h1y00 := norm_unit n1y0
  -- `1/N` in `ℤ₇`
  have hNn : ‖(N : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_natCast]
    exact C7.norm_natCast_eq_one hN
  obtain ⟨uN, huN⟩ : IsUnit (N : ℤ_[7]) := PadicInt.isUnit_iff.mpr hNn
  obtain ⟨hinv, hNinv⟩ : ∃ hinv : ℤ_[7], (N : ℤ_[7]) * hinv = ((1 : ℕ) : ℤ_[7]) :=
    ⟨↑uN⁻¹, by rw [← huN, Units.mul_inv, Nat.cast_one]⟩
  have h2N : ‖((2 * N : ℕ) : C7)‖ = 1 :=
    C7.norm_natCast_eq_one (Nat.Coprime.mul_right (by decide) hN)
  -- the coordinate `u` of a point: `y/y₀ = (1 + u)^N`
  let uval : C7 → C7 := fun y =>
    if h : ‖y / y0 - 1‖ < 1 then
      ((br hinv (ξ := ⟨y / y0 - 1, mem_O7.mpr h.le⟩) h : O7) : C7) - 1
    else 0
  have hu : ∀ p ∈ S, ‖uval p.2‖ < 1 ∧ (1 + uval p.2) ^ N = p.2 / y0 ∧
      (1 + uval p.2) ^ M = p.1 / X0 := by
    intro p hp
    obtain ⟨-, -, -, -, E1, -, -, hXc, hyc⟩ := hS p hp
    have hξ : ‖p.2 / y0 - 1‖ < 1 := by
      rw [show p.2 / y0 - 1 = (p.2 - y0) / y0 by field_simp, norm_div, ny0, div_one]
      exact hyc
    have hval : uval p.2 =
        ((br hinv (ξ := ⟨p.2 / y0 - 1, mem_O7.mpr hξ.le⟩) hξ : O7) : C7) - 1 := dif_pos hξ
    have hb1 := norm_br_sub_one_lt hinv (ξ := ⟨p.2 / y0 - 1, mem_O7.mpr hξ.le⟩) hξ
    have hbN := br_pow hinv (ξ := ⟨p.2 / y0 - 1, mem_O7.mpr hξ.le⟩) hξ hNinv
    have hbN' : ((br hinv (ξ := ⟨p.2 / y0 - 1, mem_O7.mpr hξ.le⟩) hξ : O7) : C7) ^ N =
        p.2 / y0 := by
      have e := congrArg (fun w : O7 => (w : C7)) hbN
      simp only [SubmonoidClass.coe_pow, pow_one, AddMemClass.coe_add, OneMemClass.coe_one] at e
      rw [e]
      ring
    have h1u : 1 + uval p.2 = ((br hinv (ξ := ⟨p.2 / y0 - 1, mem_O7.mpr hξ.le⟩) hξ : O7) : C7) := by
      rw [hval]
      ring
    have hu1 : ‖uval p.2‖ < 1 := by rw [hval]; exact hb1
    have huN : (1 + uval p.2) ^ N = p.2 / y0 := by rw [h1u]; exact hbN'
    refine ⟨hu1, huN, ?_⟩
    -- `X/X₀ = (1 + u)^M`, by uniqueness of `2N`-th roots of principal units
    have hq1 : ‖p.1 / X0 - 1‖ < 1 := by
      rw [show p.1 / X0 - 1 = (p.1 - X0) / X0 by field_simp, norm_div, nX0, div_one]
      exact hXc
    have hw1 : ‖(1 + uval p.2) - 1‖ < 1 := by simpa using hu1
    have hwM : ‖(1 + uval p.2) ^ M - 1‖ < 1 := (norm_pow_sub_one_le hw1 M).trans_lt hw1
    have hpow : (p.1 / X0) ^ (2 * N) = ((1 + uval p.2) ^ M) ^ (2 * N) := by
      calc (p.1 / X0) ^ (2 * N) = p.1 ^ (2 * N) / X0 ^ (2 * N) := div_pow _ _ _
        _ = p.2 ^ (2 * M) / y0 ^ (2 * M) := by rw [E1, E10]
        _ = (p.2 / y0) ^ (2 * M) := (div_pow _ _ _).symm
        _ = ((1 + uval p.2) ^ N) ^ (2 * M) := by rw [huN]
        _ = ((1 + uval p.2) ^ M) ^ (2 * N) := by ring
    exact (eq_of_pow_eq_pow h2N hq1 hwM hpow).symm
  -- `u` determines the point
  have hinj : Set.InjOn (fun p : C7 × C7 => uval p.2) S := by
    intro p hp q hq hpq
    obtain ⟨-, hpN, hpM⟩ := hu p hp
    obtain ⟨-, hqN, hqM⟩ := hu q hq
    simp only at hpq
    have k2 : p.2 / y0 = q.2 / y0 := by rw [← hpN, ← hqN, hpq]
    have k1 : p.1 / X0 = q.1 / X0 := by rw [← hpM, ← hqM, hpq]
    exact Prod.ext ((div_left_inj' hX00).mp k1) ((div_left_inj' hy00).mp k2)
  -- the series and its coefficients
  obtain ⟨Ao, hAo⟩ : ∃ Ao : O7, (Ao : C7) = -(y0 / (1 - y0)) :=
    ⟨⟨-(y0 / (1 - y0)), mem_O7.mpr (by rw [norm_neg, norm_div, ny0, n1y0, div_one])⟩, rfl⟩
  obtain ⟨Zo, hZo⟩ : ∃ Zo : O7, (Zo : C7) = X0 / (1 + X0) :=
    ⟨⟨X0 / (1 + X0), mem_O7.mpr (by rw [norm_div, nX0, n1X0, div_one])⟩, rfl⟩
  set F := Fser Ao Zo N M (2 * N * d) (2 * M * d) e1 e2 with hF
  let a : ℕ → C7 := fun n => ((coeff n F : O7) : C7)
  have hamap : ∀ n, a n =
      coeff n (Fser (Ao : C7) (Zo : C7) N M (2 * N * d) (2 * M * d) e1 e2) := by
    intro n
    show O7.subtype (coeff n F) = _
    rw [← coeff_map, hF, map_Fser]
    rfl
  obtain ⟨c0, -⟩ := coeff_Fser (Ao : C7) (Zo : C7) N M (2 * N * d) (2 * M * d) e1 e2
  have c1 := coeff_one_Fser (Ao : C7) (Zo : C7) N M (2 * N * d) (2 * M * d) e1 e2
  have ha0 : a 0 = 0 := by rw [hamap, c0]
  have ha1 : ∀ n, ‖a n‖ ≤ 1 := fun n => mem_O7.mp (coeff n F).2
  -- `‖[u] F‖ = 1`
  have ha1' : ‖a 1‖ = 1 := by
    obtain ⟨ε, hεd⟩ : ∃ ε, y0 / (1 - y0) + τ = ε := ⟨_, rfl⟩
    rw [hεd] at hε
    have hA : (Ao : C7) = τ - ε := by rw [hAo, ← hεd]; ring
    have key : a 1 = -(((2 * N * d : ℕ) : C7) * (N : C7) * ε) +
        (M : C7) * (((2 * M * d : ℕ) : C7) * (1 - (Zo : C7))) := by
      rw [hamap, c1, hA]
      simp only [Nat.cast_mul]
      rw [he]
      push_cast
      ring
    have hM7 : ‖(M : C7)‖ < 1 := by
      obtain ⟨k, hk⟩ := hM
      rw [hk, Nat.cast_mul, norm_mul, Nat.cast_ofNat, C7.norm_seven]
      calc (7 : ℝ)⁻¹ * ‖(k : C7)‖ ≤ 7⁻¹ * 1 := by gcongr; exact norm_nat_le_one k
        _ < 1 := by norm_num
    exact norm_one_coeff (C7.norm_natCast_eq_one hN)
      (C7.norm_natCast_eq_one (Nat.Coprime.mul_right (Nat.Coprime.mul_right (by decide) hN) hd))
      (norm_nat_le_one _) hM7 (mem_O7.mp Zo.2) hε key
  -- every point gives a zero of `F`
  have hzero : ∀ p ∈ S, StrassmannC.ev a (uval p.2) = 0 := by
    intro p hp
    obtain ⟨hu1, huN, huM⟩ := hu p hp
    obtain ⟨-, -, -, -, -, E2, -, -, -⟩ := hS p hp
    have ht : ‖((⟨uval p.2, mem_O7.mpr hu1.le⟩ : O7) : C7)‖ < 1 := hu1
    have hev' : StrassmannC.ev a (uval p.2) =
        ((evO ⟨uval p.2, mem_O7.mpr hu1.le⟩ ht F : O7) : C7) := (coe_evO_eq_ev F ht).symm
    have e0 : ((⟨uval p.2, mem_O7.mpr hu1.le⟩ : O7) : C7) = uval p.2 := rfl
    rw [hev', hF, coe_evO_Fser, e0, pow_mul (1 + uval p.2) M, pow_mul (1 + uval p.2) N,
      pow_mul (1 + uval p.2) N, huN, huM, hAo, hZo]
    have k1 : 1 + -(y0 / (1 - y0)) * (p.2 / y0 - 1) = (1 - p.2) / (1 - y0) := by
      field_simp
      ring
    have k2 : 1 + X0 / (1 + X0) * (p.1 / X0 - 1) = (1 + p.1) / (1 + X0) := by
      field_simp
      ring
    rw [k1, k2, div_pow, div_pow, div_pow, div_pow, div_pow, div_mul_div_comm,
      div_mul_div_comm, div_mul_div_comm, E2, E20, sub_self]
  -- the count
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_one a ha1 ha0 ha1' _ fun t ht => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨(hu p hp).1, hzero p hp⟩

/-! ## Over embeddings -/

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **At most one determinant-unit place when they all have the same residues.** The
residue hypothesis `hres` is what the residue census supplies. -/
theorem u_embeddings_le_one {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0)
    (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d) (hd7 : Nat.Coprime 7 d)
    (hq τq : ℚ) (hτq : τq = n / d) (h : ℤ_[7]) (hh : (h : ℚ_[7]) = (hq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hres : ∀ σ σ' : K →ₐ[ℚ] PadicAlgCl 7,
      (‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
        ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1) →
      (‖emb σ' x‖ = 1 ∧ ‖emb σ' (1 - x)‖ = 1 ∧ ‖emb σ' y‖ = 1 ∧ ‖emb σ' (1 - y)‖ = 1 ∧
        ‖emb σ' (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1) →
      ‖emb σ X - emb σ' X‖ < 1 ∧ ‖emb σ y - emb σ' y‖ < 1) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1).card ≤ 1 := by
  classical
  -- facts in `K`
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have h1X1 : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have hxX : x * (1 + X) = X := by linear_combination (-1 : K) * hXx
  obtain ⟨E1', e1, e2, he12, E2'⟩ := TPlace.signed_eqs (N := N) (M := M) (d := d) (n := n)
    hy0 hx1 hX E1 E2
  have hh' : ‖(hq : C7)‖ < 1 := TPlace.norm_hq_lt hs hM0 hN hM hh hNM
  have hM7 : 7 ∣ M := by
    rw [hM]
    exact Dvd.dvd.mul_right (dvd_pow_self 7 (by omega)) M0
  have hdC : (d : C7) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have he : (e2 : C7) = e1 + ((2 * N * d : ℕ) : C7) * (τq : C7) := by
    have k1 : ((e2 : ℤ) : C7) = ((2 * n * N + e1 : ℤ) : C7) := by rw [he12]
    rw [hτq]
    push_cast at k1 ⊢
    rw [k1]
    field_simp
    ring
  -- the facts at a unit place
  have hfacts : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      (‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
        ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1) →
      ‖emb σ X‖ = 1 ∧ ‖1 + emb σ X‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖1 - emb σ y‖ = 1 ∧
        emb σ X ^ (2 * N) = emb σ y ^ (2 * M) ∧
        (1 - emb σ y) ^ (2 * N * d) * emb σ X ^ (2 * M * d) * emb σ y ^ e1 =
          emb σ y ^ e2 * (1 + emb σ X) ^ (2 * M * d) ∧
        ‖emb σ y / (1 - emb σ y) + (τq : C7)‖ = 1 := by
    rintro σ ⟨hUx, hU1x, hUy, hU1y, hUD⟩
    have nX : ‖emb σ X‖ = 1 := by
      have e := congrArg (fun z => ‖emb σ z‖) hXx
      simp only [map_mul, norm_mul, hU1x, hUx, mul_one] at e
      exact e
    have n1X : ‖1 + emb σ X‖ = 1 := by
      have e := congrArg (fun z => ‖emb σ z‖) h1X1
      simp only [map_mul, map_add, map_one, norm_mul, norm_one, hU1x, mul_one] at e
      exact e
    have n1y : ‖1 - emb σ y‖ = 1 := by
      have e := hU1y
      rwa [map_sub, map_one] at e
    have hYσ : emb σ (y / (1 - y)) = emb σ y / (1 - emb σ y) := by
      rw [map_div₀, map_sub, map_one]
    have E1σ : emb σ X ^ (2 * N) = emb σ y ^ (2 * M) := by
      have e := congrArg (emb σ) E1'
      simpa only [map_pow] using e
    have E2σ : (1 - emb σ y) ^ (2 * N * d) * emb σ X ^ (2 * M * d) * emb σ y ^ e1 =
        emb σ y ^ e2 * (1 + emb σ X) ^ (2 * M * d) := by
      have e := congrArg (emb σ) E2'
      simpa only [map_mul, map_pow, map_sub, map_add, map_one] using e
    -- `‖τ + Y‖ = 1` from `‖D‖ = 1`
    have hDσ : emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y))) =
        hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ y / (1 - emb σ y)) := by
      rw [map_hessDet (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
        map_ratCast (emb σ), hYσ]
    have nD : ‖hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ y / (1 - emb σ y))‖ = 1 := by
      rw [← hDσ]
      exact hUD
    have e : (1 + emb σ X) * (emb σ y / (1 - emb σ y) + (τq : C7)) =
        hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ y / (1 - emb σ y)) + (hq : C7) ^ 2 := by
      rw [hessDet]
      ring
    have hsq : ‖(hq : C7) ^ 2‖ <
        ‖hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ y / (1 - emb σ y))‖ := by
      rw [nD, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hh' two_ne_zero
    have hε : ‖emb σ y / (1 - emb σ y) + (τq : C7)‖ = 1 := by
      have e2 := congrArg norm e
      rw [norm_mul, n1X, one_mul, ultra_norm_add_of_lt hsq, nD] at e2
      exact e2
    exact ⟨nX, n1X, hUy, n1y, E1σ, E2σ, hε⟩
  -- the point determines the embedding
  have h1Xσ : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, 1 + emb σ X ≠ 0 := fun σ => by
    rw [← map_one (emb σ), ← map_add (emb σ)]
    refine (map_ne_zero (emb σ)).mpr ?_
    intro h0
    rw [h0, zero_mul] at h1X1
    exact zero_ne_one h1X1
  have hf : ∀ σ σ' : K →ₐ[ℚ] PadicAlgCl 7,
      (‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
        ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1) →
      (‖emb σ' x‖ = 1 ∧ ‖emb σ' (1 - x)‖ = 1 ∧ ‖emb σ' y‖ = 1 ∧ ‖emb σ' (1 - y)‖ = 1 ∧
        ‖emb σ' (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1) →
      (emb σ X, emb σ y) = (emb σ' X, emb σ' y) → σ = σ' := by
    intro σ σ' _ _ hpq
    have hX' : emb σ X = emb σ' X := congrArg Prod.fst hpq
    have hy' : emb σ y = emb σ' y := congrArg Prod.snd hpq
    have k : ∀ ρ : K →ₐ[ℚ] PadicAlgCl 7, emb ρ x * (1 + emb ρ X) = emb ρ X := fun ρ => by
      have e := congrArg (emb ρ) hxX
      rwa [map_mul (emb ρ), map_add (emb ρ), map_one (emb ρ)] at e
    have hx' : emb σ x = emb σ' x := by
      have k1 := k σ
      have k2 := k σ'
      rw [hX'] at k1
      exact mul_right_cancel₀ (h1Xσ σ') (k1.trans k2.symm)
    exact embedding_ext hgen hx' hy'
  -- the set of points
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (C7 × C7), S = (Finset.univ.filter
      fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧
        ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
        ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1).image
      fun σ => (emb σ X, emb σ y) := ⟨_, rfl⟩
  have hmem : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      (‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
        ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1) →
      (emb σ X, emb σ y) ∈ S := by
    intro σ hσ
    rw [hSdef]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩)
  refine (card_filter_le (fun σ => (emb σ X, emb σ y)) hf S hmem).trans ?_
  rcases S.eq_empty_or_nonempty with hSe | ⟨p0, hp0⟩
  · rw [hSe, Finset.card_empty]
    norm_num
  have hp0' := hp0
  rw [hSdef] at hp0'
  obtain ⟨σ0, hσ0, rfl⟩ := Finset.mem_image.mp hp0'
  have hσ0' := (Finset.mem_filter.mp hσ0).2
  refine ucore hN hd7 hM7 he S (emb σ0 X) (emb σ0 y) hp0 fun p hp => ?_
  rw [hSdef] at hp
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hp
  have hσ' := (Finset.mem_filter.mp hσ).2
  obtain ⟨nX, n1X, ny, n1y, e1σ, e2σ, hε⟩ := hfacts σ hσ'
  obtain ⟨rX, ry⟩ := hres σ σ0 hσ' hσ0'
  exact ⟨nX, n1X, ny, n1y, e1σ, e2σ, hε, rX, ry⟩

end NahmDR.UCount
