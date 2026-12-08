import NahmDR.TCount

/-!
# The integral determinant boundary has length at most two: `n_T ≤ 2`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma
`canx:close:lem:det` (`v₇(h) > 0`, `τ ∈ ℤ₇`): the total local degree of the places above `7` at
which the four letters `x, 1 - x, y, 1 - y` are units and `D` is not is at most two.

**Setting.** As in `Ncap` and `UPlace`: `K = ℚ(x, y)`, `X = x/(1 - x)`, `Y = y/(1 - y)`,
`h = M/N` with `M = 7ˢ M₀`, `s ≥ 1`, `7 ∤ M₀ N`, `τ = n/d` with `7 ∤ d`, rational `B, C, r`; in
`K` the signed equations `(1 - x)^{2N} y^{2M} = x^{2N}`, `(1 - y)^{2Nd} x^{2Md} = y^{2nN}`, and
`λ₁ = r`, `λ₂ = λ₃ = 0`, `D ≠ 0`.

**Statement (`t_embeddings_le_two`).** At most two embeddings `σ : K → ℚ̄₇` have
`‖σx‖ = ‖σ(1 - x)‖ = ‖σy‖ = ‖σ(1 - y)‖ = 1` and `‖σD‖ < 1`.

**Proof.** At each such `σ` (`tplace_at`): the letters `X, 1 + X, y, 1 - y` are units, `D` small
gives `‖Y + τ‖ < 1`, hence `‖τ‖ = ‖τ - 1‖ = 1`, and the point estimate `TPoint.tpoint_bounds`
gives `‖2(1 + X)r - B²‖ < ‖B‖²`, so `‖r‖ = ‖B‖²`. For two such embeddings `σ, σ₀` this gives
`‖X_σ - X_{σ₀}‖ < 1` and `‖y_σ - y_{σ₀}‖ < 1`: all the points `(σX, σy)` lie over one residue
point. `TCount.tcore` bounds their number by two, and the point determines the embedding.

`tplace_at` also records `1 < ‖B‖` and `‖C‖ < ‖B‖` at such a place, the shift bounds used to rule
out the other kinds of places beside it.
-/

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Chart1 NahmDR.Excl7
  NahmDR.Ncap NahmDR.Thm1114 NahmDR.TPoint NahmDR.TCount

namespace NahmDR.TPlace

theorem norm_eq_of_norm_sub_lt {a b : C7} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have e : a = b + (a - b) := by ring
  rw [e, ultra_norm_add_of_lt h]

variable {K : Type*} [Field K] [CharZero K]

/-- **The facts at one integral determinant boundary place.** -/
theorem tplace_at {N M d e1 e2 : ℕ} {hq τq Bq Cq rq : ℚ} {x y X : K}
    (hh' : ‖(hq : C7)‖ < 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1' : X ^ (2 * N) = y ^ (2 * M))
    (E2' : (1 - y) ^ (2 * N * d) * X ^ (2 * M * d) * y ^ e1 = y ^ e2 * (1 + X) ^ (2 * M * d))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (σ : K →ₐ[ℚ] PadicAlgCl 7) (hσx : ‖emb σ x‖ = 1) (hσ1x : ‖emb σ (1 - x)‖ = 1)
    (hσy : ‖emb σ y‖ = 1) (hσ1y : ‖emb σ (1 - y)‖ = 1)
    (hσD : ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ < 1) :
    ‖emb σ X‖ = 1 ∧ ‖1 + emb σ X‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖1 - emb σ y‖ = 1 ∧
      emb σ X ^ (2 * N) = emb σ y ^ (2 * M) ∧
      (1 - emb σ y) ^ (2 * N * d) * emb σ X ^ (2 * M * d) * emb σ y ^ e1 =
        emb σ y ^ e2 * (1 + emb σ X) ^ (2 * M * d) ∧
      ‖emb σ y / (1 - emb σ y) + (τq : C7)‖ < 1 ∧ ‖(τq : C7)‖ = 1 ∧ ‖(τq : C7) - 1‖ = 1 ∧
      1 < ‖(Bq : C7)‖ ∧ ‖(Cq : C7)‖ < ‖(Bq : C7)‖ ∧
      ‖2 * (1 + emb σ X) * (rq : C7) - (Bq : C7) ^ 2‖ < ‖(Bq : C7)‖ ^ 2 := by
  -- facts in `K`
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have h1X1 : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  -- the letters at `σ`
  have nX : ‖emb σ X‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) hXx
    simp only [map_mul, norm_mul, hσ1x, hσx, mul_one] at e
    exact e
  have n1X : ‖1 + emb σ X‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) h1X1
    simp only [map_mul, map_add, map_one, norm_mul, norm_one, hσ1x, mul_one] at e
    exact e
  have hYσ : emb σ (y / (1 - y)) = emb σ y / (1 - emb σ y) := by
    rw [map_div₀, map_sub, map_one]
  have nY : ‖emb σ (y / (1 - y))‖ = 1 := by
    rw [map_div₀, norm_div, hσy, hσ1y, div_one]
  have n1Y : ‖1 + emb σ (y / (1 - y))‖ = 1 := by
    have e := congrArg (fun z => ‖emb σ z‖) h1Y1
    simp only [map_mul, map_add, map_one, norm_mul, norm_one, hσ1y, mul_one] at e
    exact e
  have n1y : ‖1 - emb σ y‖ = 1 := by rw [← map_one (emb σ), ← map_sub]; exact hσ1y
  -- `D` at `σ`
  have hDσ : emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y))) =
      hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ (y / (1 - y))) := by
    rw [map_hessDet (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
      map_ratCast (emb σ)]
  have nD : ‖hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ (y / (1 - y)))‖ < 1 := by
    rw [← hDσ]
    exact hσD
  have hD0 : hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ (y / (1 - y))) ≠ 0 := by
    rw [← hDσ]
    exact (map_ne_zero (emb σ)).mpr hdet
  -- `‖τ + Y‖ < 1`, so `‖τ‖ = ‖τ - 1‖ = 1`
  have nτY : ‖(τq : C7) + emb σ (y / (1 - y))‖ < 1 := by
    have e : (1 + emb σ X) * ((τq : C7) + emb σ (y / (1 - y))) =
        hessDet 1 (-(hq : C7)) (τq : C7) (emb σ X) (emb σ (y / (1 - y))) + (hq : C7) ^ 2 := by
      rw [hessDet]
      ring
    have e2 := congrArg norm e
    rw [norm_mul, n1X, one_mul] at e2
    rw [e2]
    refine (C7.isNonarchimedean _ _).trans_lt (max_lt nD ?_)
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hh' two_ne_zero
  have nτ : ‖(τq : C7)‖ = 1 := by
    have e : (τq : C7) = -emb σ (y / (1 - y)) + ((τq : C7) + emb σ (y / (1 - y))) := by ring
    rw [e, ultra_norm_add_of_lt (by rw [norm_neg, nY]; exact nτY), norm_neg, nY]
  have nτ1 : ‖(τq : C7) - 1‖ = 1 := by
    have e : (τq : C7) - 1 = -(1 + emb σ (y / (1 - y))) + ((τq : C7) + emb σ (y / (1 - y))) := by
      ring
    rw [e, ultra_norm_add_of_lt (by rw [norm_neg, n1Y]; exact nτY), norm_neg, n1Y]
  -- the coefficient equations at `σ`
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
  obtain ⟨hB1, hCB, hr⟩ := tpoint_bounds n1X nτ nτ1 hh' hD0 nD l1 l2 l3
  -- the signed equations at `σ`
  have k1 : emb σ X ^ (2 * N) = emb σ y ^ (2 * M) := by
    rw [← map_pow, ← map_pow, E1']
  have k2 : (1 - emb σ y) ^ (2 * N * d) * emb σ X ^ (2 * M * d) * emb σ y ^ e1 =
      emb σ y ^ e2 * (1 + emb σ X) ^ (2 * M * d) := by
    have := congrArg (emb σ) E2'
    simpa only [map_mul, map_pow, map_sub, map_add, map_one] using this
  refine ⟨nX, n1X, hσy, n1y, k1, k2, ?_, nτ, nτ1, hB1, hCB, hr⟩
  rw [← hYσ, add_comm]
  exact nτY

variable [FiniteDimensional ℚ K]

/-- **The total contribution of the integral determinant boundary is at most two.** -/
theorem t_embeddings_le_two {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0)
    (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d) (hd7 : Nat.Coprime 7 d)
    (hq τq Bq Cq rq : ℚ) (hτq : τq = n / d) (h : ℤ_[7]) (hh : (h : ℚ_[7]) = (hq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ < 1).card ≤ 2 := by
  classical
  -- facts in `K`
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have hxX : x * (1 + X) = X := by linear_combination (-1 : K) * hXx
  have E1' : X ^ (2 * N) = y ^ (2 * M) := by
    have e : (1 - x) ^ (2 * N) * y ^ (2 * M) = (1 - x) ^ (2 * N) * X ^ (2 * N) := by
      calc (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N) := E1
        _ = (X * (1 - x)) ^ (2 * N) := by rw [hXx]
        _ = (1 - x) ^ (2 * N) * X ^ (2 * N) := by rw [mul_pow, mul_comm]
    exact (mul_left_cancel₀ (pow_ne_zero _ h1x) e).symm
  obtain ⟨e1, e2, he12⟩ : ∃ e1 e2 : ℕ, (e2 : ℤ) = 2 * n * N + e1 :=
    ⟨(-(2 * n * N)).toNat, (2 * n * N).toNat, by
      have := Int.toNat_sub_toNat_neg (2 * n * N)
      linarith⟩
  have E2' : (1 - y) ^ (2 * N * d) * X ^ (2 * M * d) * y ^ e1 =
      y ^ e2 * (1 + X) ^ (2 * M * d) := by
    have hy2 : y ^ e2 = y ^ (2 * n * N) * y ^ e1 := by
      rw [← zpow_natCast y e2, he12, zpow_add₀ hy0, zpow_natCast]
    have hpow : X ^ (2 * M * d) = x ^ (2 * M * d) * (1 + X) ^ (2 * M * d) := by
      rw [← mul_pow, hxX]
    rw [hy2, ← E2, hpow]
    ring
  -- the parameters in `ℂ₇`
  have hιh : ιC h = (hq : C7) := by
    show ιQ (h : ℚ_[7]) = _
    rw [hh, map_ratCast]
  have hnh := norm_h_eq hM0 hN hM hNM
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hh' : ‖(hq : C7)‖ < 1 := by
    rw [← hιh, hnh]
    exact rpow7_lt_one hs'
  have hM7 : 7 ∣ M := by
    rw [hM]
    exact Dvd.dvd.mul_right (dvd_pow_self 7 (by omega)) M0
  have hdC : (d : C7) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have he : (e2 : C7) = e1 + ((2 * N * d : ℕ) : C7) * (τq : C7) := by
    have h1 : ((e2 : ℤ) : C7) = ((2 * n * N + e1 : ℤ) : C7) := by rw [he12]
    rw [hτq]
    push_cast at h1 ⊢
    rw [h1]
    field_simp
    ring
  -- the facts at every such place
  have hfacts := fun σ (hσ : ‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧
      ‖emb σ (1 - y)‖ = 1 ∧ ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ < 1) =>
    tplace_at (N := N) (M := M) (d := d) (e1 := e1) (e2 := e2) (Bq := Bq) (Cq := Cq)
      (rq := rq) hh' hx1 hy1 hX E1' E2' hdet hlam1 hlam2 hlam3 σ hσ.1 hσ.2.1 hσ.2.2.1
      hσ.2.2.2.1 hσ.2.2.2.2
  -- the point determines the embedding
  have h1Xσ : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, 1 + emb σ X ≠ 0 := fun σ => by
    rw [← map_one (emb σ), ← map_add (emb σ)]
    refine (map_ne_zero (emb σ)).mpr ?_
    intro h0
    have e : (1 + X) * (1 - x) = 1 := by linear_combination hXx
    rw [h0, zero_mul] at e
    exact zero_ne_one e
  have hf : ∀ σ σ' : K →ₐ[ℚ] PadicAlgCl 7,
      (‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
        ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ < 1) →
      (‖emb σ' x‖ = 1 ∧ ‖emb σ' (1 - x)‖ = 1 ∧ ‖emb σ' y‖ = 1 ∧ ‖emb σ' (1 - y)‖ = 1 ∧
        ‖emb σ' (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ < 1) →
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
        ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ < 1).image
      fun σ => (emb σ X, emb σ y) := ⟨_, rfl⟩
  have hmem : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      (‖emb σ x‖ = 1 ∧ ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
        ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ < 1) →
      (emb σ X, emb σ y) ∈ S := by
    intro σ hσ
    rw [hSdef]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩)
  refine (card_filter_le (fun σ => (emb σ X, emb σ y)) hf S hmem).trans ?_
  -- all points lie over one residue point
  rcases S.eq_empty_or_nonempty with hSe | ⟨p0, hp0⟩
  · rw [hSe, Finset.card_empty]
    norm_num
  have hp0' := hp0
  rw [hSdef] at hp0'
  obtain ⟨σ0, hσ0, rfl⟩ := Finset.mem_image.mp hp0'
  obtain ⟨-, -, -, -, -, -, hε0, nτ, nτ1, hB1, -, hr0⟩ := hfacts σ0 (Finset.mem_filter.mp hσ0).2
  have nr : ‖2 * (rq : C7)‖ = ‖(Bq : C7)‖ ^ 2 := by
    have e := norm_eq_of_norm_sub_lt (a := 2 * (1 + emb σ0 X) * (rq : C7)) (b := (Bq : C7) ^ 2)
      (by rw [norm_pow]; exact hr0)
    obtain ⟨-, n1X0, -⟩ := hfacts σ0 (Finset.mem_filter.mp hσ0).2
    rw [show 2 * (1 + emb σ0 X) * (rq : C7) = (1 + emb σ0 X) * (2 * (rq : C7)) by ring,
      norm_mul, n1X0, one_mul, norm_pow] at e
    exact e
  have hB0 : 0 < ‖(Bq : C7)‖ ^ 2 := pow_pos (by linarith) 2
  refine tcore hN hd7 hM7 nτ nτ1 he S (emb σ0 X) (emb σ0 y) hp0 fun p hp => ?_
  rw [hSdef] at hp
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨nX, n1X, ny, n1y, e1σ, e2σ, hε, -, -, -, -, hr⟩ :=
    hfacts σ (Finset.mem_filter.mp hσ).2
  obtain ⟨-, -, -, n1y0, -, -, -, -, -, -, -, -⟩ := hfacts σ0 (Finset.mem_filter.mp hσ0).2
  refine ⟨nX, n1X, ny, n1y, e1σ, e2σ, hε, ?_, ?_⟩
  · -- `2r(X_σ - X_{σ₀})` is a difference of two small quantities
    show ‖emb σ X - emb σ0 X‖ < 1
    have e : 2 * (rq : C7) * (emb σ X - emb σ0 X) =
        (2 * (1 + emb σ X) * (rq : C7) - (Bq : C7) ^ 2) +
          -(2 * (1 + emb σ0 X) * (rq : C7) - (Bq : C7) ^ 2) := by ring
    have hlt : ‖2 * (rq : C7) * (emb σ X - emb σ0 X)‖ < ‖(Bq : C7)‖ ^ 2 := by
      rw [e]
      refine (C7.isNonarchimedean _ _).trans_lt (max_lt hr ?_)
      rw [norm_neg]
      exact hr0
    rw [norm_mul, nr] at hlt
    have := lt_of_mul_lt_mul_left (hlt.trans_eq (mul_one _).symm) hB0.le
    exact this
  · -- `y = Y/(1 + Y)` and both `Y` are close to `-τ`
    show ‖emb σ y - emb σ0 y‖ < 1
    have h1y : (1 : C7) - emb σ y ≠ 0 := norm_unit n1y
    have h1y0 : (1 : C7) - emb σ0 y ≠ 0 := norm_unit n1y0
    have e : emb σ y - emb σ0 y = ((emb σ y / (1 - emb σ y) + (τq : C7)) +
        -(emb σ0 y / (1 - emb σ0 y) + (τq : C7))) * (1 - emb σ y) * (1 - emb σ0 y) := by
      field_simp
      ring
    rw [e, norm_mul, norm_mul, n1y, n1y0, mul_one, mul_one]
    refine (C7.isNonarchimedean _ _).trans_lt (max_lt hε ?_)
    rw [norm_neg]
    exact hε0

/-! ## The other kinds of places beside an integral determinant boundary place -/

omit [FiniteDimensional ℚ K] in
/-- The signed equations in the coordinates of `TCount.tcore`. -/
theorem signed_eqs {N M d : ℕ} {n : ℤ} {x y X : K} (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hX : X = x / (1 - x)) (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N)) :
    X ^ (2 * N) = y ^ (2 * M) ∧ ∃ e1 e2 : ℕ, (e2 : ℤ) = 2 * n * N + e1 ∧
      (1 - y) ^ (2 * N * d) * X ^ (2 * M * d) * y ^ e1 = y ^ e2 * (1 + X) ^ (2 * M * d) := by
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have hxX : x * (1 + X) = X := by linear_combination (-1 : K) * hXx
  refine ⟨?_, ?_⟩
  · have e : (1 - x) ^ (2 * N) * y ^ (2 * M) = (1 - x) ^ (2 * N) * X ^ (2 * N) := by
      calc (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N) := E1
        _ = (X * (1 - x)) ^ (2 * N) := by rw [hXx]
        _ = (1 - x) ^ (2 * N) * X ^ (2 * N) := by rw [mul_pow, mul_comm]
    exact (mul_left_cancel₀ (pow_ne_zero _ h1x) e).symm
  · obtain ⟨e1, e2, he12⟩ : ∃ e1 e2 : ℕ, (e2 : ℤ) = 2 * n * N + e1 :=
      ⟨(-(2 * n * N)).toNat, (2 * n * N).toNat, by
        have := Int.toNat_sub_toNat_neg (2 * n * N)
        linarith⟩
    refine ⟨e1, e2, he12, ?_⟩
    have hy2 : y ^ e2 = y ^ (2 * n * N) * y ^ e1 := by
      rw [← zpow_natCast y e2, he12, zpow_add₀ hy0, zpow_natCast]
    have hpow : X ^ (2 * M * d) = x ^ (2 * M * d) * (1 + X) ^ (2 * M * d) := by
      rw [← mul_pow, hxX]
    rw [hy2, ← E2, hpow]
    ring

omit [FiniteDimensional ℚ K] in
theorem norm_hq_lt {s M0 N M : ℕ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N)
    (hM : M = 7 ^ s * M0) {hq : ℚ} {h : ℤ_[7]} (hh : (h : ℚ_[7]) = (hq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) : ‖(hq : C7)‖ < 1 := by
  have hιh : ιC h = (hq : C7) := by
    show ιQ (h : ℚ_[7]) = _
    rw [hh, map_ratCast]
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  rw [← hιh, norm_h_eq hM0 hN hM hNM]
  exact rpow7_lt_one hs'

/-- **No nonunit place beside an integral determinant boundary place.** The shift bounds of
`tplace_at` are those of `Excl7.no_nonunit_of_shift_bounds`. -/
theorem no_nonunit_of_tplace {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0)
    (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d) (hτ1 : n ≠ d)
    (hτh : n * N ^ 2 ≠ M ^ 2 * d) (hq τq Bq Cq rq : ℚ) (h τ : ℤ_[7])
    (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (σT : K →ₐ[ℚ] PadicAlgCl 7) (hTx : ‖emb σT x‖ = 1) (hT1x : ‖emb σT (1 - x)‖ = 1)
    (hTy : ‖emb σT y‖ = 1) (hT1y : ‖emb σT (1 - y)‖ = 1)
    (hTD : ‖emb σT (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ < 1)
    (σ : K →ₐ[ℚ] PadicAlgCl 7) : ¬ ‖1 + ιA (σ X)‖ < 1 := by
  obtain ⟨E1', e1, e2, -, E2'⟩ := signed_eqs (d := d) (n := n) hy0 hx1 hX E1 E2
  have hh' := norm_hq_lt hs hM0 hN hM hh hNM
  obtain ⟨-, n1X, -, -, -, -, -, -, -, hB1, hCB, hr⟩ := tplace_at (Bq := Bq) (Cq := Cq)
    (rq := rq) hh' hx1 hy1 hX E1' E2' hdet hlam1 hlam2 hlam3 σT hTx hT1x hTy hT1y hTD
  have nR : ∀ q : ℚ, ‖(q : C7)‖ = ‖(q : ℚ_[7])‖ := fun q => by rw [← map_ratCast ιQ, norm_ιQ]
  have hr' : ‖(rq : C7)‖ = ‖(Bq : C7)‖ ^ 2 := by
    have e := norm_eq_of_norm_sub_lt (a := 2 * (1 + emb σT X) * (rq : C7)) (b := (Bq : C7) ^ 2)
      (by rw [norm_pow]; exact hr)
    simp only [norm_mul, C7.norm_two, n1X, one_mul, norm_pow] at e
    exact e
  exact no_nonunit_of_shift_bounds hs hM0 hN hM hd hτ1 hτh hq τq Bq Cq rq h τ hh hτ hNM hx0 hy0
    hx1 hy1 hX E1 E2 hdet hlam1 (by rw [← nR]; exact hB1) (by rw [← nR, ← nR]; exact hCB.le)
    (by rw [← nR, ← nR]; exact hr'.le) σ

omit [FiniteDimensional ℚ K] in
/-- **No determinant-unit place beside an integral determinant boundary place.** At a `U` place
`UPlace.upoint_shift` forbids `1 < ‖B‖` together with `‖C‖ < ‖B‖`, which `tplace_at` gives. -/
theorem no_unit_of_tplace {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0)
    (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hq τq Bq Cq rq : ℚ) (h : ℤ_[7])
    (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hNM : (N : ℤ_[7]) * h = M) {x y X : K}
    (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (σT : K →ₐ[ℚ] PadicAlgCl 7) (hTx : ‖emb σT x‖ = 1) (hT1x : ‖emb σT (1 - x)‖ = 1)
    (hTy : ‖emb σT y‖ = 1) (hT1y : ‖emb σT (1 - y)‖ = 1)
    (hTD : ‖emb σT (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ < 1)
    (σU : K →ₐ[ℚ] PadicAlgCl 7) (hUx : ‖emb σU x‖ = 1) (hUy : ‖emb σU y‖ = 1)
    (hU1x : ‖emb σU (1 - x)‖ = 1) (hU1y : ‖emb σU (1 - y)‖ = 1)
    (hUD : ‖emb σU (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1) : False := by
  obtain ⟨E1', e1, e2, -, E2'⟩ := signed_eqs (d := d) (n := n) hy0 hx1 hX E1 E2
  have hh' := norm_hq_lt hs hM0 hN hM hh hNM
  obtain ⟨-, -, -, -, -, -, -, nτ, -, hB1, hCB, -⟩ := tplace_at (Bq := Bq) (Cq := Cq)
    (rq := rq) hh' hx1 hy1 hX E1' E2' hdet hlam1 hlam2 hlam3 σT hTx hT1x hTy hT1y hTD
  -- facts in `K`
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have h1X1 : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  -- the letters at the `U` place
  have nX : ‖emb σU X‖ = 1 := by
    have e := congrArg (fun z => ‖emb σU z‖) hXx
    simp only [map_mul, norm_mul, hU1x, hUx, mul_one] at e
    exact e
  have n1X : ‖1 + emb σU X‖ = 1 := by
    have e := congrArg (fun z => ‖emb σU z‖) h1X1
    simp only [map_mul, map_add, map_one, norm_mul, norm_one, hU1x, mul_one] at e
    exact e
  have nY : ‖emb σU (y / (1 - y))‖ = 1 := by
    rw [map_div₀, norm_div, hUy, hU1y, div_one]
  have n1Y : ‖1 + emb σU (y / (1 - y))‖ = 1 := by
    have e := congrArg (fun z => ‖emb σU z‖) h1Y1
    simp only [map_mul, map_add, map_one, norm_mul, norm_one, hU1y, mul_one] at e
    exact e
  -- `D` and `τ + Y` at the `U` place
  have hDσ : emb σU (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y))) =
      hessDet 1 (-(hq : C7)) (τq : C7) (emb σU X) (emb σU (y / (1 - y))) := by
    rw [map_hessDet (emb σU), map_one (emb σU), map_neg (emb σU), map_ratCast (emb σU),
      map_ratCast (emb σU)]
  have nD : ‖hessDet 1 (-(hq : C7)) (τq : C7) (emb σU X) (emb σU (y / (1 - y)))‖ = 1 := by
    rw [← hDσ]
    exact hUD
  have hD0 : hessDet 1 (-(hq : C7)) (τq : C7) (emb σU X) (emb σU (y / (1 - y))) ≠ 0 :=
    norm_unit nD
  have nτY : ‖(τq : C7) + emb σU (y / (1 - y))‖ = 1 := by
    have e : (1 + emb σU X) * ((τq : C7) + emb σU (y / (1 - y))) =
        hessDet 1 (-(hq : C7)) (τq : C7) (emb σU X) (emb σU (y / (1 - y))) + (hq : C7) ^ 2 := by
      rw [hessDet]
      ring
    have hsq : ‖(hq : C7) ^ 2‖ < ‖hessDet 1 (-(hq : C7)) (τq : C7) (emb σU X)
        (emb σU (y / (1 - y)))‖ := by
      rw [nD, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hh' two_ne_zero
    have e2 := congrArg norm e
    rw [norm_mul, n1X, one_mul, ultra_norm_add_of_lt hsq, nD] at e2
    exact e2
  have l2 := congrArg (emb σU) hlam2
  rw [map_lam (emb σU), map_one (emb σU), map_neg (emb σU), map_ratCast (emb σU),
    map_ratCast (emb σU), map_ratCast (emb σU), map_ratCast (emb σU), map_zero] at l2
  have p2 : Psi 1 (-(hq : C7)) (τq : C7) (Bq : C7) (Cq : C7) (emb σU X)
      (emb σU (y / (1 - y))) 2 = 0 := by
    rw [Psi, l2, mul_zero]
  exact (UPlace.upoint_shift nX n1X nY n1Y nτY hh' nτ.le hD0 p2).1 hB1 hCB

end NahmDR.TPlace
