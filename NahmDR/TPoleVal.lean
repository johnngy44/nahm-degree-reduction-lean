import NahmDR.Excl7
import NahmDR.Ram24
import NahmDR.TPoleDefs

/-!
# τ-pole places: the degree entry and the common valuation (Section 11.24, Lemma 11.18)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 11.24.
The Strassmann counts of the nonunit places in the τ-pole chart (`TPoleCount`, `TPoleBalR`,
`TPoleBal0`) are statements about a finite set `S ⊂ ℂ₇` of values `v = σ(1 - y)`. This file
supplies the two facts about these values which come from the number field and not from the
first-coefficient equation, and the passage from embeddings to `S`.

* **The degree entry (D24)** (`val_ge_rho`). At a nonunit embedding the canonical relation is
  `N w = M u` with `w = v₇(σ(1 - y))`, `u = v₇(σ(1 + X))`, `M = 7ˢ M₀`, `7 ∤ N`. Choose integers
  with `7ˢ a + N b = 1`. Then `w = 7ˢ g` with `g = a w + b M₀ u`, the valuation of
  `σ((1 - y)ᵃ (1 + X)^{b M₀})`. The valuation of an element of `K` has denominator at most
  `[K : ℚ] ≤ 24` (`Ram24.val_denom_emb`), and `g > 0`, so `g ≥ 1/24` and `w ≥ 7/24`. No
  integrality of `τ` is used.
* **Lemma 11.18** (`val_rel_branch`, `val_unique`). On the disc `w > 1/6` the principal branch
  gives `u = s + w` (`Excl7.norm_one_add_X_eq`), so `N w = M (s + w)`: all nonunit embeddings
  have the same `w`.
* **From embeddings to values** (`nonunit_embeddings_le_of_count`). Any bound for the number of
  points of a set `S` of nonunit values lying on one circle inside the disc `v₇ ≥ 7/24`, each
  carrying a solution of the first-coefficient equation on the principal branch, bounds the
  number of nonunit embeddings. The first-coefficient data are given in the inverse variables
  `B = J - h K`, `C = -h J + τ K`, `r = Rscalar h τ J K R`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Depth11 NahmDR.Chart1 NahmDR.Ncap
  NahmDR.Val7 NahmDR.Shift11

namespace NahmDR.TPoleVal

/-! ## Norms and valuations -/

/-- `‖x‖ = 7^{-v(x)}`. -/
theorem norm_eq_rpow_val {x : C7} (hx : x ≠ 0) : ‖x‖ = (7 : ℝ) ^ (-val x) := by
  have h7 : (0 : ℝ) < 7 := by norm_num
  have h71 : (7 : ℝ) ≠ 1 := by norm_num
  rw [val, neg_neg, Real.rpow_logb h7 h71 (norm_pos_iff.mpr hx)]

/-- `‖x‖ = 7^{-t}` gives `v(x) = t`. -/
theorem val_of_norm {x : C7} {t : ℝ} (h : ‖x‖ = (7 : ℝ) ^ (-t)) : val x = t := by
  have h7 : (0 : ℝ) < 7 := by norm_num
  have h71 : (7 : ℝ) ≠ 1 := by norm_num
  rw [val, h, Real.logb_rpow h7 h71, neg_neg]

/-- A relation between powers of norms, as a relation between valuations. -/
theorem val_rel_of_norm {N M : ℕ} {v P : C7} (h : ‖v‖ ^ N = ‖P‖ ^ M) :
    (N : ℝ) * val v = M * val P := by
  have e : ‖v ^ N‖ = ‖P ^ M‖ := by
    rw [norm_pow, norm_pow]
    exact h
  have h1 := val_eq_of_norm_eq e
  rwa [val_pow, val_pow] at h1

/-- The inverse scalar commutes with the cast of rational numbers. -/
theorem ratCast_Rscalar {L : Type*} [Field L] [CharZero L] (h τ J K R : ℚ) :
    ((Rscalar h τ J K R : ℚ) : L) = Rscalar (h : L) (τ : L) (J : L) (K : L) (R : L) := by
  simp only [Rscalar, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_one]

/-! ## The degree entry -/

/-- **The arithmetic of the degree entry.** If `N w = M u` with `M = 7ˢ M₀`, `7 ∤ N`, `w > 0`,
and every integral combination `a w + b u` has denominator at most `24`, then `w ≥ 7/24`. -/
theorem seven_div_le_of_denom {s M0 N M : ℕ} (hs : 1 ≤ s) (hM0 : 0 < M0)
    (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) {w u : ℝ} (hw : 0 < w)
    (hrel : (N : ℝ) * w = M * u)
    (hden : ∀ a b : ℤ, ∃ m : ℕ, 1 ≤ m ∧ m ≤ 24 ∧
      ∃ Z : ℤ, (m : ℝ) * ((a : ℝ) * w + (b : ℝ) * u) = (Z : ℝ)) :
    7 / 24 ≤ w := by
  have hcop : Nat.gcd (7 ^ s) N = 1 := Nat.Coprime.pow_left s hN
  have hbz := Nat.gcd_eq_gcd_ab (7 ^ s) N
  rw [hcop] at hbz
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = Nat.gcdA (7 ^ s) N := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = Nat.gcdB (7 ^ s) N := ⟨_, rfl⟩
  rw [← ha, ← hb] at hbz
  have hbzR : (1 : ℝ) = (7 : ℝ) ^ s * (a : ℝ) + (N : ℝ) * (b : ℝ) := by exact_mod_cast hbz
  have hMR : (M : ℝ) = (7 : ℝ) ^ s * (M0 : ℝ) := by
    rw [hM, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨m, hm1, hm24, Z, hZ⟩ := hden a (b * (M0 : ℤ))
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (a : ℝ) * w + (b : ℝ) * (M0 : ℝ) * u := ⟨_, rfl⟩
  have hZ' : (m : ℝ) * G = (Z : ℝ) := by
    rw [hG, ← hZ, Int.cast_mul, Int.cast_natCast]
  -- `w = 7ˢ g`
  have hGw : (7 : ℝ) ^ s * G = w := by
    have e : (7 : ℝ) ^ s * G = ((7 : ℝ) ^ s * (a : ℝ) + (N : ℝ) * (b : ℝ)) * w := by
      rw [hMR] at hrel
      rw [hG]
      linear_combination (-(b : ℝ)) * hrel
    rw [e, ← hbzR, one_mul]
  have h7s : (7 : ℝ) ≤ (7 : ℝ) ^ s := by
    calc (7 : ℝ) = (7 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (7 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs
  have h7pos : (0 : ℝ) < (7 : ℝ) ^ s := by positivity
  have hGpos : 0 < G := by
    by_contra hG0
    push_neg at hG0
    have h1 : (7 : ℝ) ^ s * G ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h7pos.le hG0
    linarith
  -- `g ≥ 1/24`
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hZpos : (0 : ℝ) < Z := by
    rw [← hZ']
    exact mul_pos hmpos hGpos
  have hZ1 : (1 : ℝ) ≤ Z := by
    have h0 : (0 : ℤ) < Z := by exact_mod_cast hZpos
    exact_mod_cast (show (1 : ℤ) ≤ Z by omega)
  have hm24' : (m : ℝ) ≤ 24 := by exact_mod_cast hm24
  have h24 : (m : ℝ) * G ≤ 24 * G := mul_le_mul_of_nonneg_right hm24' hGpos.le
  have h7G : 7 * G ≤ (7 : ℝ) ^ s * G := mul_le_mul_of_nonneg_right h7s hGpos.le
  linarith

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

/-- **The degree entry (D24).** At a nonunit embedding of a field of degree at most `24`,
`v₇(σ(1 - y)) ≥ 7/24`, given the canonical relation `‖1 - σy‖ᴺ = ‖1 + σX‖ᴹ`. -/
theorem val_ge_rho {s M0 N M : ℕ} (hs : 1 ≤ s) (hM0 : Nat.Coprime 7 M0)
    (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hdeg : Module.finrank ℚ K ≤ 24) {y X : K}
    (hy1 : y ≠ 1) (h1X : (1 : K) + X ≠ 0) (σ : K →ₐ[ℚ] PadicAlgCl 7)
    (hσ : ‖1 + emb σ X‖ < 1) (hrel : ‖1 - emb σ y‖ ^ N = ‖1 + emb σ X‖ ^ M) :
    7 / 24 ≤ val (emb σ (1 - y)) := by
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hv0 : emb σ (1 - y) ≠ 0 := (map_ne_zero (emb σ)).mpr h1y
  have hP0 : emb σ (1 + X) ≠ 0 := (map_ne_zero (emb σ)).mpr h1X
  have hM0' : 0 < M0 := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hM0 (by decide))
  have hMne : M ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hM0'.ne'
  have hrel' : ‖emb σ (1 - y)‖ ^ N = ‖emb σ (1 + X)‖ ^ M := by
    rw [map_sub (emb σ), map_one (emb σ), map_add (emb σ), map_one (emb σ)]
    exact hrel
  have hvlt : ‖emb σ (1 - y)‖ < 1 := by
    by_contra hge
    push_neg at hge
    have h1 : 1 ≤ ‖emb σ (1 - y)‖ ^ N := one_le_pow₀ hge
    have h2 : ‖emb σ (1 + X)‖ ^ M < 1 := by
      rw [map_add (emb σ), map_one (emb σ)]
      exact pow_lt_one₀ (norm_nonneg _) hσ hMne
    linarith
  have hw0 : 0 < val (emb σ (1 - y)) := (val_pos hv0).mpr hvlt
  refine seven_div_le_of_denom hs hM0' hN hM hw0 (val_rel_of_norm hrel') fun a b => ?_
  have hz : (1 - y) ^ a * (1 + X) ^ b ≠ 0 :=
    mul_ne_zero (zpow_ne_zero a h1y) (zpow_ne_zero b h1X)
  obtain ⟨m, hm1, hm, Z, hZ⟩ := Ram24.val_denom_emb σ hz
  refine ⟨m, hm1, hm.trans hdeg, Z, ?_⟩
  rw [← hZ, map_mul (emb σ), map_zpow₀ (emb σ), map_zpow₀ (emb σ),
    val_mul (zpow_ne_zero a hv0) (zpow_ne_zero b hP0), val_zpow, val_zpow]

/-! ## Lemma 11.18 -/

/-- **Lemma 11.18, at one place.** A nonunit point of the disc `v₇(v) ≥ 7/24` on the principal
branch has `N w = M (s + w)`, `w = v₇(v)`. -/
theorem val_rel_branch {s M0 N M : ℕ} (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N)
    (hM : M = 7 ^ s * M0) {v Xv : C7} (hv0 : v ≠ 0) (hw : 7 / 24 ≤ val v)
    (hX1 : ‖1 + Xv‖ < 1) (hXN : (-Xv) ^ N = (1 - v) ^ M)
    (hrel : ‖v‖ ^ N = ‖1 + Xv‖ ^ M) : (N : ℝ) * val v = M * ((s : ℝ) + val v) := by
  subst hM
  have hn := Excl7.norm_one_add_X_eq hM0 hN (norm_eq_rpow_val hv0) (by linarith) hX1 hXN
  have h1 := val_rel_of_norm hrel
  rwa [val_of_norm hn] at h1

/-- **Lemma 11.18.** The relation `N w = M (s + w)` has at most one solution `w`. -/
theorem val_unique {N M s : ℕ} (hs : 1 ≤ s) (hM : 0 < M) {w w' : ℝ}
    (h1 : (N : ℝ) * w = M * ((s : ℝ) + w)) (h2 : (N : ℝ) * w' = M * ((s : ℝ) + w')) :
    w = w' := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hne : (N : ℝ) - M ≠ 0 := by
    intro h0
    have e : ((N : ℝ) - M) * w = M * s := by linear_combination h1
    rw [h0, zero_mul] at e
    have hpos := mul_pos hM' hs'
    linarith
  have e : ((N : ℝ) - M) * w = ((N : ℝ) - M) * w' := by linear_combination h1 - h2
  exact mul_left_cancel₀ hne e

/-! ## From embeddings to values -/

/-- **From embeddings to values.** Let `hcount` bound the number of points of any finite set
`S ⊂ ℂ₇` whose points lie on one circle, in the disc `v₇ ≥ 7/24`, and carry a solution of the
first-coefficient equation on the principal branch. Then the number of nonunit embeddings of a
field of degree at most `24` is bounded by the same number. The canonical equations `E1`, `E2`
are the signed equations multiplied by `2Nd`, with `τ = n/d`; no integrality of `τ` is used. -/
theorem nonunit_embeddings_le_of_count {s M0 N M d : ℕ} {n : ℤ} (hs : 1 ≤ s)
    (hM0 : Nat.Coprime 7 M0) (hN : Nat.Coprime 7 N) (hM : M = 7 ^ s * M0) (hd : 0 < d)
    (hτ1 : n ≠ d) (hτh : n * N ^ 2 ≠ M ^ 2 * d) (hq τq Bq Cq rq Jq Kq Rq : ℚ)
    (hB : Bq = Jq - hq * Kq) (hC : Cq = -(hq * Jq) + τq * Kq)
    (hr : rq = Rscalar hq τq Jq Kq Rq) (hp : ℤ_[7]) (hh : (hp : ℚ_[7]) = (hq : ℚ_[7]))
    (hNM : (N : ℤ_[7]) * hp = M) (hdeg : Module.finrank ℚ K ≤ 24) {x y X : K}
    (hgen : Algebra.adjoin ℚ {x, y} = ⊤) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1)
    (hy1 : y ≠ 1) (hX : X = x / (1 - x))
    (E1 : (1 - x) ^ (2 * N) * y ^ (2 * M) = x ^ (2 * N))
    (E2 : (1 - y) ^ (2 * N * d) * x ^ (2 * M * d) = y ^ (2 * n * N))
    (hdet : hessDet 1 (-(hq : K)) (τq : K) X (y / (1 - y)) ≠ 0)
    (hlam : lam 1 (-(hq : K)) (τq : K) (Bq : K) (Cq : K) X (y / (1 - y)) 1 = (rq : K))
    {n0 : ℕ}
    (hcount : ∀ (S : Finset C7) (r : ℝ), (∀ v ∈ S, ‖v‖ = r) →
      (∀ v ∈ S, v ≠ 0 ∧ ‖v‖ ≤ (7 : ℝ) ^ (-(7 / 24 : ℝ)) ∧
        ∃ Xv : C7, ‖1 + Xv‖ < 1 ∧ (-Xv) ^ N = (1 - v) ^ M ∧
        hessDet 1 (-ιC hp) (τq : C7) Xv ((1 - v) / v) ≠ 0 ∧
        lam 1 (-ιC hp) (τq : C7) ((Jq : C7) - ιC hp * (Kq : C7))
          (-(ιC hp * (Jq : C7)) + (τq : C7) * (Kq : C7)) Xv ((1 - v) / v) 1 =
          Rscalar (ιC hp) (τq : C7) (Jq : C7) (Kq : C7) (Rq : C7)) → S.card ≤ n0) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1).card ≤ n0 := by
  classical
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hN (by decide))
  have hM0' : 0 < M0 := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hM0 (by decide))
  have hMpos : 0 < M := by
    rw [hM]
    exact mul_pos (pow_pos (by norm_num) s) hM0'
  have hrel := Units7.rel_of_eqs hN0 hMpos hd hτ1 hτh hx0 hy0 hx1 hy1 hX E1 E2
  -- with no nonunit embedding there is nothing to count
  by_cases hex : ∃ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖1 + ιA (σ X)‖ < 1
  swap
  · push_neg at hex
    have e : (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun σ _ => not_lt.mpr (hex σ)
    rw [e, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨σ0, hσ0⟩ := hex
  have hbr := Units7.branch_of_eqs hMpos hx1 hX E1 σ0 hσ0 (hrel σ0)
  -- facts in `K`
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : X * (1 - x) = x := by
    rw [hX]
    exact div_mul_cancel₀ x h1x
  have h1X : (1 : K) + X ≠ 0 := by
    intro h0
    have e : (1 + X) * (1 - x) = 1 := by linear_combination hXx
    rw [h0, zero_mul] at e
    exact zero_ne_one e
  -- the parameters in `ℂ₇`
  have hιh : ιC hp = (hq : C7) := by
    show ιQ (hp : ℚ_[7]) = _
    rw [hh, map_ratCast]
  have hBC : (Bq : C7) = (Jq : C7) - (hq : C7) * (Kq : C7) := by
    rw [hB, Rat.cast_sub, Rat.cast_mul]
  have hCC : (Cq : C7) = -((hq : C7) * (Jq : C7)) + (τq : C7) * (Kq : C7) := by
    rw [hC, Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_mul]
  have hrC : (rq : C7) = Rscalar (hq : C7) (τq : C7) (Jq : C7) (Kq : C7) (Rq : C7) := by
    rw [hr]
    exact ratCast_Rscalar hq τq Jq Kq Rq
  have hNn : ‖(N : C7)‖ = 1 := C7.norm_natCast_eq_one hN
  -- facts at one embedding
  have hbrσ : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, (-emb σ X) ^ N = (emb σ y) ^ M := fun σ => by
    rw [← map_neg (emb σ), ← map_pow (emb σ), ← map_pow (emb σ), hbr]
  have h1Xσ : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, 1 + emb σ X ≠ 0 := fun σ => by
    rw [← map_one (emb σ), ← map_add (emb σ)]
    exact (map_ne_zero (emb σ)).mpr h1X
  have hv1 : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, 1 - emb σ (1 - y) = emb σ y := fun σ => by
    rw [map_sub (emb σ), map_one (emb σ)]
    ring
  have hbrv : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, (-emb σ X) ^ N = (1 - emb σ (1 - y)) ^ M :=
    fun σ => by
      rw [hv1 σ]
      exact hbrσ σ
  -- the degree entry and Lemma 11.18
  have key : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖1 + ιA (σ X)‖ < 1 →
      7 / 24 ≤ val (emb σ (1 - y)) ∧
      (N : ℝ) * val (emb σ (1 - y)) = M * ((s : ℝ) + val (emb σ (1 - y))) := by
    intro σ hσ
    have hP : ‖1 + emb σ X‖ < 1 := hσ
    have hw := val_ge_rho hs hM0 hN hM hdeg hy1 h1X σ hP (hrel σ)
    have hrelσ : ‖emb σ (1 - y)‖ ^ N = ‖1 + emb σ X‖ ^ M := by
      rw [map_sub (emb σ), map_one (emb σ)]
      exact hrel σ
    exact ⟨hw, val_rel_branch hM0 hN hM ((map_ne_zero (emb σ)).mpr h1y) hw hP (hbrv σ) hrelσ⟩
  -- distinct embeddings give distinct `v`
  have hf : ∀ σ σ' : K →ₐ[ℚ] PadicAlgCl 7, ‖1 + ιA (σ X)‖ < 1 → ‖1 + ιA (σ' X)‖ < 1 →
      emb σ (1 - y) = emb σ' (1 - y) → σ = σ' := by
    intro σ σ' hσ hσ' hfeq
    have hy' : emb σ y = emb σ' y := by
      rw [← hv1 σ, ← hv1 σ', hfeq]
    have hu1 : ‖-emb σ X - 1‖ < 1 := by
      rw [show -emb σ X - 1 = -(1 + emb σ X) by ring, norm_neg]
      exact hσ
    have hu2 : ‖-emb σ' X - 1‖ < 1 := by
      rw [show -emb σ' X - 1 = -(1 + emb σ' X) by ring, norm_neg]
      exact hσ'
    have hpow : (-emb σ X) ^ N = (-emb σ' X) ^ N := by rw [hbrσ σ, hbrσ σ', hy']
    have hX' : emb σ X = emb σ' X := neg_injective (eq_of_pow_eq_pow hNn hu1 hu2 hpow)
    have k : ∀ ρ : K →ₐ[ℚ] PadicAlgCl 7, emb ρ x * (1 + emb ρ X) = emb ρ X := fun ρ => by
      have e := congrArg (emb ρ) hXx
      rw [map_mul (emb ρ), map_sub (emb ρ), map_one (emb ρ)] at e
      linear_combination (-1 : C7) * e
    have hx' : emb σ x = emb σ' x := by
      have k1 := k σ
      have k2 := k σ'
      rw [hX'] at k1
      exact mul_right_cancel₀ (h1Xσ σ') (k1.trans k2.symm)
    exact embedding_ext hgen hx' hy'
  -- the set of values `v`
  obtain ⟨S, hSdef⟩ : ∃ S : Finset C7, S = (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 =>
      ‖1 + ιA (σ X)‖ < 1).image fun σ => emb σ (1 - y) := ⟨_, rfl⟩
  have hmem : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7, ‖1 + ιA (σ X)‖ < 1 → emb σ (1 - y) ∈ S := by
    intro σ hσ
    rw [hSdef]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩)
  have hcard := card_filter_le (P := fun σ : K →ₐ[ℚ] PadicAlgCl 7 => ‖1 + ιA (σ X)‖ < 1)
    (fun σ => emb σ (1 - y)) hf S hmem
  have hv0S : emb σ0 (1 - y) ≠ 0 := (map_ne_zero (emb σ0)).mpr h1y
  refine hcard.trans (hcount S ‖emb σ0 (1 - y)‖ ?_ ?_)
  · -- Lemma 11.18: the values lie on one circle
    intro v hv
    rw [hSdef] at hv
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv
    have hP : ‖1 + ιA (σ X)‖ < 1 := (Finset.mem_filter.mp hσ).2
    exact norm_eq_of_val_eq ((map_ne_zero (emb σ)).mpr h1y) hv0S
      (val_unique hs hMpos (key σ hP).2 (key σ0 hσ0).2)
  · -- each value carries a solution on the principal branch
    intro v hv
    rw [hSdef] at hv
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv
    have hP : ‖1 + emb σ X‖ < 1 := (Finset.mem_filter.mp hσ).2
    have hv0 : emb σ (1 - y) ≠ 0 := (map_ne_zero (emb σ)).mpr h1y
    have hY : (1 - emb σ (1 - y)) / emb σ (1 - y) = emb σ (y / (1 - y)) := by
      rw [hv1 σ, map_div₀ (emb σ)]
    have hdetσ : hessDet 1 (-ιC hp) (τq : C7) (emb σ X)
        ((1 - emb σ (1 - y)) / emb σ (1 - y)) ≠ 0 := by
      rw [hY, hιh]
      have e := (map_ne_zero (emb σ)).mpr hdet
      rwa [map_hessDet (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
        map_ratCast (emb σ)] at e
    have hlamσ : lam 1 (-ιC hp) (τq : C7) ((Jq : C7) - ιC hp * (Kq : C7))
        (-(ιC hp * (Jq : C7)) + (τq : C7) * (Kq : C7)) (emb σ X)
        ((1 - emb σ (1 - y)) / emb σ (1 - y)) 1 =
        Rscalar (ιC hp) (τq : C7) (Jq : C7) (Kq : C7) (Rq : C7) := by
      rw [hY, hιh, ← hBC, ← hCC, ← hrC]
      have e := congrArg (emb σ) hlam
      rwa [map_lam (emb σ), map_one (emb σ), map_neg (emb σ), map_ratCast (emb σ),
        map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ), map_ratCast (emb σ)] at e
    have hle : ‖emb σ (1 - y)‖ ≤ (7 : ℝ) ^ (-(7 / 24 : ℝ)) := by
      rw [norm_eq_rpow_val hv0]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(key σ hP).1])
    exact ⟨hv0, hle, emb σ X, hP, hbrv σ, hdetσ, hlamσ⟩

end NahmDR.TPoleVal
