import NahmDR.Ent24Deep
import NahmDR.End24c
import NahmDR.Deep24

/-!
# The deep places of the five rank-one directions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 24.6
("Deep-entry conclusion"), 24.7 and 24.12.

The matrix is `(tp, 1 + tq; 1 + tq, tg)` with `‖t‖ = 7^{-(k+1)}`, `(p, q, g) ≡ (α, β, γ)` one of
the `57` directions, `τ = 1/C` small and `τB` integral. By `deep_row_emb` an embedding with
`‖D‖ < ‖t‖` exists only for the five rank-one directions, and there `gX ≡ q` and
`‖x + y − 1‖ < ‖t‖`. For such a direction put

  `t′ = tg`,  `z = q/g`,  `ε = p/g − z²`.

Then the matrix is `(t′(z² + ε), 1 + t′z; 1 + t′z, t′)` with `z`, `1 + z` units and `ε` small
(`rank_norms`), `X ≡ z` at a deep place, and if `x + y ≠ 1` the place satisfies the hypotheses
`End24.Deep` of the endpoint statement. Theorem 24.4 (`End24.endpoint_gap`) gives
`‖X − z‖² ≤ 1/7`, and the deep count (`Deep24.deep_count`) allows at most three such points.

* `deep_card_le_three`: if `K = ℚ(x, y)` has degree at most `41`, `x + y ≠ 1`, `λ₁ = r ∈ ℚ` and
  `λ₂ = λ₃ = λ₄ = 0`, then at most three embeddings `K → ℚ̄₇` have `‖D‖ < ‖t‖`
  ("the total deep contribution bound when `σ ≠ 0`", Section 24.12).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Calc NahmDR.QPoly NahmDR.Univ
  NahmDR.Univ5 NahmDR.Deriv7 NahmDR.Soft24 NahmDR.Res22 NahmDR.Ncap NahmDR.Lemma223 NahmDR.BP

namespace NahmDR.Ent24

/-- The five rank-one directions: `γ`, `β`, `β + γ` are prime to `7` and `αγ ≡ β²`. -/
theorem rk5_facts {α β γ : ℕ} (h : (α, β, γ) ∈ rk5) :
    γ % 7 ≠ 0 ∧ β % 7 ≠ 0 ∧ (β + γ) % 7 ≠ 0 ∧ (α * γ + 6 * (β * β)) % 7 = 0 := by
  have key : ∀ d ∈ rk5, d.2.2 % 7 ≠ 0 ∧ d.2.1 % 7 ≠ 0 ∧ (d.2.1 + d.2.2) % 7 ≠ 0 ∧
      (d.1 * d.2.2 + 6 * (d.2.1 * d.2.1)) % 7 = 0 := by decide
  exact key (α, β, γ) h

theorem unit_nat {n : ℕ} (h : n % 7 ≠ 0) : ‖(n : C7)‖ = 1 :=
  C7.norm_natCast_eq_one ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr
    fun hdvd => h (Nat.mod_eq_zero_of_dvd hdvd))

/-- **A rank-one direction in `ℂ₇`**: `g`, `q`, `g + q` are units and `pg − q²` is small. -/
theorem rank_norms {α β γ : ℕ} (h : (α, β, γ) ∈ rk5) {p q g : C7} (hα : ‖p - (α : C7)‖ < 1)
    (hβ : ‖q - (β : C7)‖ < 1) (hγ : ‖g - (γ : C7)‖ < 1) :
    ‖g‖ = 1 ∧ ‖q‖ = 1 ∧ ‖g + q‖ = 1 ∧ ‖p * g - q ^ 2‖ < 1 := by
  obtain ⟨c1, c2, c3, c4⟩ := rk5_facts h
  have ug : ‖g‖ = 1 := Cen22.unit_of_cong (unit_nat c1) hγ
  have uq : ‖q‖ = 1 := Cen22.unit_of_cong (unit_nat c2) hβ
  have us : ‖g + q‖ = 1 := by
    refine Cen22.unit_of_cong (unit_nat c3) ?_
    have e : g + q - ((β + γ : ℕ) : C7) = (g - (γ : C7)) + (q - (β : C7)) := by
      push_cast
      ring
    rw [e]
    exact FlatExtra.nlt_add hγ hβ
  refine ⟨ug, uq, us, ?_⟩
  have iβ : ‖(β : C7)‖ ≤ 1 := FlatExtra.norm_nat_le β
  have iα : ‖(α : C7)‖ ≤ 1 := FlatExtra.norm_nat_le α
  have n4 : ‖((α * γ + 6 * (β * β) : ℕ) : C7)‖ < 1 :=
    lt_of_le_of_lt (FlatExtra.norm_nat_dvd7 (Nat.dvd_of_mod_eq_zero c4)) (by norm_num)
  have e : p * g - q ^ 2 = (p - (α : C7)) * g + (α : C7) * (g - (γ : C7)) -
      (q - (β : C7)) * (q + (β : C7)) + ((α * γ + 6 * (β * β) : ℕ) : C7) -
      7 * (β : C7) ^ 2 := by
    push_cast
    ring
  have t1 : ‖(p - (α : C7)) * g‖ < 1 := lt_of_le_of_lt (Frob24.mul_small le_rfl ug.le) hα
  have t2 : ‖(α : C7) * (g - (γ : C7))‖ < 1 := lt_of_le_of_lt (Frob24.small_mul iα le_rfl) hγ
  have t3 : ‖(q - (β : C7)) * (q + (β : C7))‖ < 1 :=
    lt_of_le_of_lt (Frob24.mul_small le_rfl (Cubic22.i_add uq.le iβ)) hβ
  have t5 : ‖7 * (β : C7) ^ 2‖ < 1 :=
    lt_of_le_of_lt (FlatExtra.norm_seven_mul_le _ (Cubic22.i_pow iβ 2)) (by norm_num)
  rw [e]
  exact Frob24.lt_sub (FlatExtra.nlt_add (Frob24.lt_sub (FlatExtra.nlt_add t1 t2) t3) n4) t5

section Field

variable {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]

set_option maxHeartbeats 2000000 in
/-- **At most three deep embeddings** (Sections 24.6, 24.7 and 24.12). Let `K = ℚ(x, y)` be a
number field of degree at most `41`, where `(x, y)` is a solution of the Nahm equations of the
matrix `(tp, 1 + tq; 1 + tq, tg)` with `x + y ≠ 1`, `X, 1 + X, Y, 1 + Y` global units, `D ≠ 0`,
`λ₁ = r ∈ ℚ` and `λ₂ = λ₃ = λ₄ = 0`; `t, p, q, g, B, C` are rational with `‖t‖ = 7^{-(k+1)}`,
`(p, q, g) ≡ (α, β, γ)` one of the `57` directions, a pole of `C` and `B/C` integral. Then at
most three embeddings `K → ℚ̄₇` have `‖D‖ < ‖t‖`. -/
theorem deep_card_le_three {α β γ : ℕ} (hd : (α, β, γ) ∈ dirs57)
    (hdeg : Module.finrank ℚ K ≤ 41) {m : ℕ} {ea eb ed : ℤ} (hm : Nat.Coprime 7 m)
    (tq pq qq gq Bq Cq rq : ℚ) {k : ℕ} (hea : tq * pq * m = ea) (heb : (1 + tq * qq) * m = eb)
    (hed : tq * gq * m = ed) (hC0 : Cq ≠ 0) {x y : K} (hgen : Algebra.adjoin ℚ {x, y} = ⊤)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : x + y - 1 ≠ 0)
    (E1 : (1 - x) ^ m = x ^ ea * y ^ eb) (E2 : (1 - y) ^ m = x ^ eb * y ^ ed)
    (gX : Thm221.IsGlobalUnit (x / (1 - x))) (gX1 : Thm221.IsGlobalUnit (1 + x / (1 - x)))
    (gY : Thm221.IsGlobalUnit (y / (1 - y))) (gY1 : Thm221.IsGlobalUnit (1 + y / (1 - y)))
    (hl1 : lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K)
      (Cq : K) (x / (1 - x)) (y / (1 - y)) 1 = (rq : K))
    (hl : ∀ j ∈ [2, 3, 4],
      lam ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K)) (Bq : K) (Cq : K)
        (x / (1 - x)) (y / (1 - y)) j = 0)
    (ht : ‖(tq : C7)‖ = (7⁻¹ : ℝ) ^ (k + 1)) (hα : ‖(pq : C7) - (α : C7)‖ < 1)
    (hβ : ‖(qq : C7) - (β : C7)‖ < 1) (hγ : ‖(gq : C7) - (γ : C7)‖ < 1)
    (hτ : ‖(Cq : C7)⁻¹‖ < 1) (iB : ‖(Cq : C7)⁻¹ * (Bq : C7)‖ ≤ 1)
    (hD0 : hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
      (x / (1 - x)) (y / (1 - y)) ≠ 0) :
    (Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 =>
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖).card ≤ 3 := by
  -- the conclusion of the deep row at each deep embedding
  have key : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖ →
      (α, β, γ) ∈ rk5 ∧ ‖(gq : C7) * emb σ (x / (1 - x)) - (qq : C7)‖ < 1 ∧
        ‖emb σ x + emb σ y - 1‖ < ‖(tq : C7)‖ :=
    fun σ h => deep_row_emb hd hdeg hm tq pq qq gq Bq Cq hea heb hed hC0 hx1 hy1 E1 E2 gX gX1 gY
      gY1 hl ht hα hβ hγ hτ iB σ hD0 h
  -- an embedding is determined by the images of `x` and `y`
  have hinj : ∀ σ τ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖ →
      ‖emb τ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖ →
      (emb σ x, emb σ y) = (emb τ x, emb τ y) → σ = τ := by
    intro σ τ _ _ hst
    have hx : emb σ x = emb τ x := congrArg Prod.fst hst
    have hy : emb σ y = emb τ y := congrArg Prod.snd hst
    exact embedding_ext hgen hx hy
  by_cases hne : ∃ σ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖
  swap
  · -- no deep embedding
    refine le_trans (card_filter_le (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (emb σ x, emb σ y)) hinj ∅
      ?_) ?_
    · intro σ hP
      exact absurd ⟨σ, hP⟩ hne
    · rw [Finset.card_empty]
      exact Nat.zero_le 3
  obtain ⟨σ0, h0⟩ := hne
  -- the direction has rank one
  have hr : (α, β, γ) ∈ rk5 := (key σ0 h0).1
  obtain ⟨ug, uq, us, nε⟩ := rank_norms hr hα hβ hγ
  -- the rational data
  have hpos : (0 : ℝ) < (7⁻¹ : ℝ) ^ (k + 1) := by positivity
  have hlt1 : (7⁻¹ : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have htq0 : tq ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero, norm_zero] at ht
    exact absurd ht hpos.ne
  have hg0 : gq ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero, norm_zero] at ug
    exact zero_ne_one ug
  have hCC : (Cq : C7) ≠ 0 := Rat.cast_ne_zero.mpr hC0
  have hC : (Cq : C7)⁻¹ * (Cq : C7) = 1 := inv_mul_cancel₀ hCC
  have heaC : (tq : C7) * (pq : C7) * (m : C7) = (ea : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hea
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  have hebC : (1 + (tq : C7) * (qq : C7)) * (m : C7) = (eb : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) heb
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_intCast] at h
    exact h
  have hedC : (tq : C7) * (gq : C7) * (m : C7) = (ed : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hed
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h
    exact h
  -- `t′ = tg`, `z = q/g`, `ε = p/g − z²`
  obtain ⟨zq, hz⟩ : ∃ zq : ℚ, zq = qq / gq := ⟨_, rfl⟩
  obtain ⟨εq, hεd⟩ : ∃ εq : ℚ, εq = pq / gq - zq ^ 2 := ⟨_, rfl⟩
  obtain ⟨sq, hs⟩ : ∃ sq : ℚ, sq = tq * gq := ⟨_, rfl⟩
  have hpg : pq / gq * gq = pq := div_mul_cancel₀ pq hg0
  have hqg : zq * gq = qq := by
    rw [hz]
    exact div_mul_cancel₀ qq hg0
  have q1 : sq * (zq ^ 2 + εq) = tq * pq := by
    rw [hs, hεd]
    linear_combination tq * hpg
  have q2 : sq * zq = tq * qq := by
    rw [hs]
    linear_combination tq * hqg
  have q3 : εq * gq ^ 2 = pq * gq - qq ^ 2 := by
    rw [hεd, ← hqg]
    linear_combination gq * hpg
  have c1 : (sq : C7) * ((zq : C7) ^ 2 + (εq : C7)) = (tq : C7) * (pq : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) q1
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_pow] at h
    exact h
  have c2 : (sq : C7) * (zq : C7) = (tq : C7) * (qq : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) q2
    simp only [Rat.cast_mul] at h
    exact h
  have c3 : (sq : C7) = (tq : C7) * (gq : C7) := by
    rw [hs, Rat.cast_mul]
  have c4 : (zq : C7) * (gq : C7) = (qq : C7) := by
    have h := congrArg (fun r : ℚ => (r : C7)) hqg
    simp only [Rat.cast_mul] at h
    exact h
  have c5 : (εq : C7) * (gq : C7) ^ 2 = (pq : C7) * (gq : C7) - (qq : C7) ^ 2 := by
    have h := congrArg (fun r : ℚ => (r : C7)) q3
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_sub] at h
    exact h
  -- the norms
  have nt : ‖(sq : C7)‖ = ‖(tq : C7)‖ := by rw [c3, norm_mul, ug, mul_one]
  have uz : ‖(zq : C7)‖ = 1 := by
    have h := congrArg norm c4
    rw [norm_mul, ug, mul_one, uq] at h
    exact h
  have uz1 : ‖1 + (zq : C7)‖ = 1 := by
    have e : (1 + (zq : C7)) * (gq : C7) = (gq : C7) + (qq : C7) := by linear_combination c4
    have h := congrArg norm e
    rw [norm_mul, ug, mul_one, us] at h
    exact h
  have hε : ‖(εq : C7)‖ < 1 := by
    have h := congrArg norm c5
    rw [norm_mul, norm_pow, ug, one_pow, mul_one] at h
    rw [h]
    exact nε
  have hs0 : sq ≠ 0 := by
    rw [hs]
    exact mul_ne_zero htq0 hg0
  have hsC0 : (sq : C7) ≠ 0 := Rat.cast_ne_zero.mpr hs0
  have hslt : ‖(sq : C7)‖ < 1 := by
    rw [nt, ht]
    exact hlt1
  have dα : (sq : C7) * ((zq : C7) ^ 2 + (εq : C7)) * (m : C7) = (ea : C7) := by
    rw [c1]
    exact heaC
  have dβ : (1 + (sq : C7) * (zq : C7)) * (m : C7) = (eb : C7) := by
    rw [c2]
    exact hebC
  have dδ : (sq : C7) * (m : C7) = (ed : C7) := by
    rw [c3]
    exact hedC
  -- the pole
  have hCn : 1 < ‖(Cq : C7)‖ := by
    have h1 : ‖(Cq : C7)⁻¹‖ * ‖(Cq : C7)‖ = 1 := by rw [← norm_mul, hC, norm_one]
    by_contra hcon
    have hle : ‖(Cq : C7)‖ ≤ 1 := not_lt.mp hcon
    have h2 : ‖(Cq : C7)⁻¹‖ * ‖(Cq : C7)‖ ≤ ‖(Cq : C7)⁻¹‖ * 1 :=
      mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    rw [h1, mul_one] at h2
    exact absurd hτ (not_lt.mpr h2)
  have hpole : 1 < max ‖(Bq : C7)‖ ‖(Cq : C7)‖ := lt_of_lt_of_le hCn (le_max_right _ _)
  -- the facts at a deep embedding
  have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : (1 : K) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hXx : x / (1 - x) * (1 - x) = x := div_mul_cancel₀ x h1x
  have hYy : y / (1 - y) * (1 - y) = y := div_mul_cancel₀ y h1y
  have h1X1 : (1 + x / (1 - x)) * (1 - x) = 1 := by linear_combination hXx
  have h1Y1 : (1 + y / (1 - y)) * (1 - y) = 1 := by linear_combination hYy
  have fact : ∀ σ : K →ₐ[ℚ] PadicAlgCl 7,
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖ →
      ‖emb σ x‖ = 1 ∧ ‖1 - emb σ x‖ = 1 ∧ ‖emb σ y‖ = 1 ∧ ‖1 - emb σ y‖ = 1 ∧
        (1 - emb σ x) ^ m = emb σ x ^ ea * emb σ y ^ eb ∧
        (1 - emb σ y) ^ m = emb σ x ^ eb * emb σ y ^ ed ∧
        ‖emb σ x + emb σ y - 1‖ < ‖(sq : C7)‖ ∧
        ‖emb σ x / (1 - emb σ x) - (zq : C7)‖ ^ 2 ≤ 7⁻¹ := by
    intro σ hP
    obtain ⟨-, hgX, hσlt⟩ := key σ hP
    -- units at the embedding
    have aX : ‖emb σ (x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX σ
    have aX1 : ‖emb σ (1 + x / (1 - x))‖ = 1 := Thm221.unit_norm_emb gX1 σ
    have aY : ‖emb σ (y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY σ
    have aY1 : ‖emb σ (1 + y / (1 - y))‖ = 1 := Thm221.unit_norm_emb gY1 σ
    have n1x : ‖emb σ (1 - x)‖ = 1 := by
      have e : emb σ (1 + x / (1 - x)) * emb σ (1 - x) = 1 := by
        rw [← RingHom.map_mul (emb σ), h1X1, RingHom.map_one (emb σ)]
      have e2 := congrArg norm e
      rw [norm_mul, aX1, one_mul, norm_one] at e2
      exact e2
    have nx : ‖emb σ x‖ = 1 := by
      have e : emb σ (x / (1 - x)) * emb σ (1 - x) = emb σ x := by
        rw [← RingHom.map_mul (emb σ), hXx]
      have e2 := congrArg norm e
      rw [norm_mul, aX, n1x, mul_one] at e2
      exact e2.symm
    have n1y : ‖emb σ (1 - y)‖ = 1 := by
      have e : emb σ (1 + y / (1 - y)) * emb σ (1 - y) = 1 := by
        rw [← RingHom.map_mul (emb σ), h1Y1, RingHom.map_one (emb σ)]
      have e2 := congrArg norm e
      rw [norm_mul, aY1, one_mul, norm_one] at e2
      exact e2
    have ny : ‖emb σ y‖ = 1 := by
      have e : emb σ (y / (1 - y)) * emb σ (1 - y) = emb σ y := by
        rw [← RingHom.map_mul (emb σ), hYy]
      have e2 := congrArg norm e
      rw [norm_mul, aY, n1y, mul_one] at e2
      exact e2.symm
    have s1x : emb σ (1 - x) = 1 - emb σ x := by rw [map_sub (emb σ), map_one (emb σ)]
    have s1y : emb σ (1 - y) = 1 - emb σ y := by rw [map_sub (emb σ), map_one (emb σ)]
    rw [s1x] at n1x
    rw [s1y] at n1y
    have sX : emb σ (x / (1 - x)) = emb σ x / (1 - emb σ x) := by
      rw [map_div₀ (emb σ), s1x]
    have sY : emb σ (y / (1 - y)) = emb σ y / (1 - emb σ y) := by
      rw [map_div₀ (emb σ), s1y]
    have E1c : (1 - emb σ x) ^ m = emb σ x ^ ea * emb σ y ^ eb := by
      have e := congrArg (emb σ) E1
      simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
    have E2c : (1 - emb σ y) ^ m = emb σ x ^ eb * emb σ y ^ ed := by
      have e := congrArg (emb σ) E2
      simpa only [map_pow, map_sub, map_one, map_mul, map_zpow₀] using e
    -- `σ ≠ 0` and `‖σ‖ < ‖t′‖`
    have hσ0 : emb σ x + emb σ y - 1 ≠ 0 := by
      have e : emb σ (x + y - 1) = emb σ x + emb σ y - 1 := by
        rw [map_sub (emb σ), map_add (emb σ), map_one (emb σ)]
      rw [← e]
      exact (map_ne_zero (emb σ)).mpr hxy
    have hσ' : ‖emb σ x + emb σ y - 1‖ < ‖(sq : C7)‖ := by
      rw [nt]
      exact hσlt
    have DD : End24.Deep sq zq εq m ea eb ed (emb σ x) (emb σ y) :=
      ⟨hm, dα, dβ, dδ, hslt, hs0, uz, uz1, nx, n1x, ny, n1y, E1c, E2c, hσ0, hσ'⟩
    -- the determinant and the first coefficient
    have hDc : hessDet ((sq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (sq : C7) * (zq : C7))
        (sq : C7) (emb σ x / (1 - emb σ x)) (emb σ y / (1 - emb σ y)) ≠ 0 := by
      have e : emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K))
          ((tq : K) * (gq : K)) (x / (1 - x)) (y / (1 - y))) =
          hessDet ((tq : C7) * (pq : C7)) (1 + (tq : C7) * (qq : C7)) ((tq : C7) * (gq : C7))
            (emb σ (x / (1 - x))) (emb σ (y / (1 - y))) := by
        rw [map_hessDet (emb σ)]
        simp only [map_mul, map_add, map_one, map_ratCast]
      rw [c1, c2, c3, ← sX, ← sY, ← e]
      exact (map_ne_zero (emb σ)).mpr hD0
    have hlc : lam ((sq : C7) * ((zq : C7) ^ 2 + (εq : C7))) (1 + (sq : C7) * (zq : C7))
        (sq : C7) (Bq : C7) (Cq : C7) (emb σ x / (1 - emb σ x)) (emb σ y / (1 - emb σ y)) 1 =
        (rq : C7) := by
      have h := congrArg (emb σ) hl1
      rw [map_lam (emb σ)] at h
      simp only [map_mul, map_add, map_one, map_ratCast] at h
      rw [c1, c2, c3, ← sX, ← sY]
      exact h
    -- `X ≡ z`
    have hw : ‖emb σ x / (1 - emb σ x) - (zq : C7)‖ < 1 := by
      have e : (emb σ (x / (1 - x)) - (zq : C7)) * (gq : C7) =
          (gq : C7) * emb σ (x / (1 - x)) - (qq : C7) := by
        linear_combination (-1 : C7) * c4
      have h := congrArg norm e
      rw [norm_mul, ug, mul_one] at h
      rw [← sX, h]
      exact hgX
    exact ⟨nx, n1x, ny, n1y, E1c, E2c, hσ', End24.endpoint_gap DD hε Bq Cq rq hpole hDc hlc hw⟩
  -- the count
  haveI : DecidableEq (C7 × C7) := Classical.decEq _
  refine le_trans (card_filter_le (fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (emb σ x, emb σ y)) hinj
    ((Finset.univ.filter fun σ : K →ₐ[ℚ] PadicAlgCl 7 =>
      ‖emb σ (hessDet ((tq : K) * (pq : K)) (1 + (tq : K) * (qq : K)) ((tq : K) * (gq : K))
        (x / (1 - x)) (y / (1 - y)))‖ < ‖(tq : C7)‖).image
      fun σ : K →ₐ[ℚ] PadicAlgCl 7 => (emb σ x, emb σ y)) ?_) ?_
  · intro σ hP
    exact Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hP⟩, rfl⟩
  · refine Deep24.deep_count hm dα dβ dδ hsC0 hslt uz uz1 hε _ ?_
    intro pt hpt
    obtain ⟨σ, hσmem, rfl⟩ := Finset.mem_image.mp hpt
    exact fact σ (Finset.mem_filter.mp hσmem).2

end Field

end NahmDR.Ent24
