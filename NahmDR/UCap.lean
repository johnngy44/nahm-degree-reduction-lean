import NahmDR.UCapFacts
import NahmDR.UCount
import NahmDR.HPos

/-!
# Theorem (i) for `v₇(h) > 0` with a shift pole, outside two residue classes

See `UCapFacts` for the overview. This file has the count of unit places
(`u_card_le_one`) and the theorem (`finrank_le_two_pole`).
-/

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Shift11
  NahmDR.Chart1 NahmDR.Chart2 NahmDR.Thm1114 NahmDR.Ncap NahmDR.Units7 NahmDR.Excl7
  NahmDR.UPlace NahmDR.UTop NahmDR.UCensusData NahmDR.UCensus

namespace NahmDR.UCap

variable {K : Type*} [Field K] [CharZero K]

variable [FiniteDimensional ℚ K]

/-- **At most one determinant-unit place**, for a shift pole outside the two curve classes. -/
theorem u_card_le_one {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0)
    (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d) (hd7 : Nat.Coprime 7 d)
    (hq τq Bq Cq rq : ℚ) (hτq : τq = n / d) (h τ : ℤ_[7])
    (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hk : 1 < max ‖(Bq : ℚ_[7])‖ ‖(Cq : ℚ_[7])‖)
    (hnc0 : ¬ (‖(τq : ℚ_[7])‖ < 1 ∧ ‖((Cq / Bq - 1 : ℚ) : ℚ_[7])‖ < 1 ∧
      ‖((rq / Bq ^ 2 : ℚ) : ℚ_[7])‖ < 1))
    (hnc1 : ¬ (‖((τq - 1 : ℚ) : ℚ_[7])‖ < 1 ∧ ‖((Cq / Bq + 1 : ℚ) : ℚ_[7])‖ < 1 ∧
      ‖((rq / Bq ^ 2 - 4 : ℚ) : ℚ_[7])‖ < 1)) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖emb σ x‖ = 1 ∧
      ‖emb σ (1 - x)‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖emb σ (1 - y)‖ = 1 ∧
      ‖emb σ (hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)))‖ = 1).card ≤ 1 := by
  refine UCount.u_embeddings_le_one hs hM0 hN hM hd hd7 hq τq hτq h hh hNM hgen hy0 hx1 hy1 hX
    E1 E2 ?_
  rintro σ σ' ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
  have nR : ∀ q : ℚ, ‖(q : C7)‖ = ‖(q : ℚ_[7])‖ := fun q => by rw [← map_ratCast ιQ, norm_ιQ]
  have hιτ : ιC τ = (τq : C7) := by
    show ιQ (τ : ℚ_[7]) = _
    rw [hτ, map_ratCast]
  have hτ' : ‖(τq : C7)‖ ≤ 1 := by
    rw [← hιτ, norm_ιC]
    exact PadicInt.norm_le_one τ
  -- the data at the two places
  obtain ⟨t, ht⟩ : ∃ t : C7, t = ((Cq / Bq : ℚ) : C7) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : C7, ρ = ((rq / Bq ^ 2 : ℚ) : C7) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : C7, p = (1 + emb σ X)⁻¹ := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p : C7, p = (1 + emb σ' X)⁻¹ := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : C7, q = ((τq : C7) + emb σ (y / (1 - y)))⁻¹ := ⟨_, rfl⟩
  obtain ⟨q', hqd'⟩ : ∃ q : C7, q = ((τq : C7) + emb σ' (y / (1 - y)))⁻¹ := ⟨_, rfl⟩
  obtain ⟨nq, u2, u3, np, np1, nt, nρ, R1, R2, R3⟩ := ufacts hs hM0 hN hM hq τq Bq Cq rq h τ hh
    hτ hNM hx1 hy1 hX hdet hlam1 hlam2 hlam3 hk σ a1 a3 a2 a4 a5 hp hqd ht hρ
  obtain ⟨nq', u2', u3', np', np1', -, -, R1', R2', R3'⟩ := ufacts hs hM0 hN hM hq τq Bq Cq rq
    h τ hh hτ hNM hx1 hy1 hX hdet hlam1 hlam2 hlam3 hk σ' b1 b3 b2 b4 b5 hp' hqd' ht hρ
  -- the residue class
  obtain ⟨τ0, hτ0, cτ⟩ := exists_res hτ'
  obtain ⟨t0, ht0, ct⟩ := exists_res (a := Cq / Bq) (by rw [← ht]; exact nt.le)
  obtain ⟨ρ0, hρ0, cρ⟩ := exists_res (a := rq / Bq ^ 2) (by rw [← hρ]; exact nρ)
  rw [← ht] at ct
  rw [← hρ] at cρ
  have hnc : isCurve τ0 t0 ρ0 = false := by
    by_contra hc
    have hc' : isCurve τ0 t0 ρ0 = true := by simpa using hc
    simp only [isCurve, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc'
    rcases hc' with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · apply hnc0
      simp only [Nat.cast_zero, sub_zero, Nat.cast_one] at cτ ct cρ
      refine ⟨?_, ?_, ?_⟩
      · rw [← nR]
        exact cτ
      · rw [← nR, Rat.cast_sub, Rat.cast_one, ← ht]
        exact ct
      · rw [← nR, ← hρ]
        exact cρ
    · apply hnc1
      simp only [Nat.cast_one, Nat.cast_ofNat] at cτ ct cρ
      refine ⟨?_, ?_, ?_⟩
      · rw [← nR, Rat.cast_sub, Rat.cast_one]
        exact cτ
      · rw [← nR, Rat.cast_add, Rat.cast_one, ← ht]
        have e : t + 1 = (t - 6) + 7 := by ring
        rw [e]
        refine ultra_add_lt ct ?_
        rw [C7.norm_seven]
        norm_num
      · rw [← nR, Rat.cast_sub, Rat.cast_ofNat, ← hρ]
        exact cρ
  -- the census at both places
  obtain ⟨z, hz, a, ha, hqa⟩ := census_point nq hτ' nt nρ u2 u3 np np1 R1 R2 R3 hτ0 ht0 hρ0
    cτ ct cρ hnc
  obtain ⟨z', hz', a', ha', hqa'⟩ := census_point nq' hτ' nt nρ u2' u3' np' np1' R1' R2' R3'
    hτ0 ht0 hρ0 cτ ct cρ hnc
  have hzz : z' = z := Option.some.inj (hz'.symm.trans hz)
  subst hzz
  have haa : a' = a := Option.some.inj (ha'.symm.trans ha)
  rw [haa] at hqa'
  have hqq : ‖q - q'‖ < 1 := by
    have e : q - q' = (q - a) + -(q' - a) := by ring
    rw [e]
    refine ultra_add_lt hqa ?_
    rw [norm_neg]
    exact hqa'
  have hpp : ‖p - p'‖ < 1 := by
    have e : p - p' = (p + t ^ 2 * q - 2 * ρ) + -(p' + t ^ 2 * q' - 2 * ρ) +
        -(t ^ 2 * (q - q')) := by ring
    rw [e]
    refine ultra_add_lt (ultra_add_lt R1 ?_) ?_
    · rw [norm_neg]
      exact R1'
    · rw [norm_neg, norm_mul, norm_pow, nt, one_pow, one_mul]
      exact hqq
  -- back to `X` and `y`
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have h1X1 : (1 + X) * (1 - x) = 1 := by linear_combination hXx
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have n1X : ∀ v : K →ₐ[ℚ] PadicAlgCl 7, ‖emb v (1 - x)‖ = 1 → ‖1 + emb v X‖ = 1 := by
    intro v h1
    have e := congrArg (fun z => ‖emb v z‖) h1X1
    simp only [map_mul, map_add, map_one, norm_mul, norm_one, h1, mul_one] at e
    exact e
  have k1 : ∀ v : K →ₐ[ℚ] PadicAlgCl 7, (1 + emb v (y / (1 - y))) * (1 - emb v y) = 1 :=
    fun v => by
      have e := congrArg (emb v) h1Y1
      simp only [map_mul, map_add, map_sub, map_one] at e
      exact e
  have nτY : ‖(τq : C7) + emb σ (y / (1 - y))‖ = 1 := by
    have k := nq
    rwa [hqd, norm_inv, inv_eq_one] at k
  have nτY' : ‖(τq : C7) + emb σ' (y / (1 - y))‖ = 1 := by
    have k := nq'
    rwa [hqd', norm_inv, inv_eq_one] at k
  refine ⟨?_, ?_⟩
  · -- `X - X' = (p' - p)(1 + X)(1 + X')`
    have h1X0 : 1 + emb σ X ≠ 0 := fun e => by
      have := n1X σ a2
      rw [e, norm_zero] at this
      exact zero_ne_one this
    have h1X0' : 1 + emb σ' X ≠ 0 := fun e => by
      have := n1X σ' b2
      rw [e, norm_zero] at this
      exact zero_ne_one this
    have f1 : (1 + emb σ X) * p = 1 := by rw [hp, mul_inv_cancel₀ h1X0]
    have f1' : (1 + emb σ' X) * p' = 1 := by rw [hp', mul_inv_cancel₀ h1X0']
    have e : emb σ X - emb σ' X = (p' - p) * ((1 + emb σ X) * (1 + emb σ' X)) := by
      linear_combination (1 + emb σ' X) * f1 - (1 + emb σ X) * f1'
    rw [e, norm_mul, norm_mul, n1X σ a2, n1X σ' b2, mul_one, mul_one, ← norm_neg, neg_sub]
    exact hpp
  · -- `y - y' = (q' - q)(τ + Y)(τ + Y')(1 - y)(1 - y')`
    have g1 : q * ((τq : C7) + emb σ (y / (1 - y))) = 1 := by
      rw [hqd]
      exact inv_mul_cancel₀ fun e => by rw [e, norm_zero] at nτY; exact zero_ne_one nτY
    have g1' : q' * ((τq : C7) + emb σ' (y / (1 - y))) = 1 := by
      rw [hqd']
      exact inv_mul_cancel₀ fun e => by rw [e, norm_zero] at nτY'; exact zero_ne_one nτY'
    have e : emb σ y - emb σ' y = (q' - q) * ((τq : C7) + emb σ (y / (1 - y))) *
        ((τq : C7) + emb σ' (y / (1 - y))) * (1 - emb σ y) * (1 - emb σ' y) := by
      linear_combination
        (-(((τq : C7) + emb σ (y / (1 - y))) * (1 - emb σ y) * (1 - emb σ' y))) * g1' +
        (((τq : C7) + emb σ' (y / (1 - y))) * (1 - emb σ y) * (1 - emb σ' y)) * g1 -
        (1 - emb σ' y) * k1 σ + (1 - emb σ y) * k1 σ'
    have n1y : ‖1 - emb σ y‖ = 1 := by
      have k := a4
      rwa [map_sub, map_one] at k
    have n1y' : ‖1 - emb σ' y‖ = 1 := by
      have k := b4
      rwa [map_sub, map_one] at k
    rw [e, norm_mul, norm_mul, norm_mul, norm_mul, nτY, nτY', n1y, n1y', mul_one, mul_one,
      mul_one, mul_one, ← norm_neg, neg_sub]
    exact hqq

/-- **Theorem 2.2 (i) for `v₇(h) > 0` with a shift pole: `[K : ℚ] ≤ 2`**, outside the two
curve classes `(τ, C/B, r/B²) ≡ (0, 1, 0)` and `(1, -1, 4)` modulo `7`. -/
theorem finrank_le_two_pole {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s)
    (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d)
    (hd7 : Nat.Coprime 7 d) (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d)
    (hq τq Bq Cq rq : ℚ) (hτq : τq = n / d)
    (h τ : ℤ_[7]) (hh : (h : ℚ_[7]) = (hq : ℚ_[7])) (hτ : (τ : ℚ_[7]) = (τq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * h = M) {x y X : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam1 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    (hlam2 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 2 = 0)
    (hlam3 : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 3 = 0)
    (hk : 1 < max ‖(Bq : ℚ_[7])‖ ‖(Cq : ℚ_[7])‖)
    (hnc0 : ¬ (‖(τq : ℚ_[7])‖ < 1 ∧ ‖((Cq / Bq - 1 : ℚ) : ℚ_[7])‖ < 1 ∧
      ‖((rq / Bq ^ 2 : ℚ) : ℚ_[7])‖ < 1))
    (hnc1 : ¬ (‖((τq - 1 : ℚ) : ℚ_[7])‖ < 1 ∧ ‖((Cq / Bq + 1 : ℚ) : ℚ_[7])‖ < 1 ∧
      ‖((rq / Bq ^ 2 - 4 : ℚ) : ℚ_[7])‖ < 1)) :
    Module.finrank ℚ K ≤ 2 :=
  HPos.finrank_le_two_of_ucap hs hM0 hN hM hd hd7 hτ1 hτh hq τq Bq Cq rq hτq h τ hh hτ hNM hgen
    hx0 hy0 hx1 hy1 hX E1 E2 hdet hlam1 hlam2 hlam3
    ((u_card_le_one hs hM0 hN hM hd hd7 hq τq Bq Cq rq hτq h τ hh hτ hNM hgen hy0 hx1 hy1 hX E1
      E2 hdet hlam1 hlam2 hlam3 hk hnc0 hnc1).trans (by norm_num))

end NahmDR.UCap
