import NahmDR.Cap23Data
import NahmDR.Soft22
import NahmDR.Res22

/-!
# Section 23.9: the local lengths at the critical points

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.9,
"Determinant support and local lengths": at a determinant point with `b` a unit and `h̄` a root
of multiplicity `m` of `q_A`, the local length is `m + 2`.

* `card_le_unit`: Strassmann's theorem with a unit coefficient: a power series with integral
  coefficients whose `N`-th coefficient is a unit has at most `N` zeros in the open unit disc.
* `cprod_eq`, `Pg_eq` (inside `soft_cap`): `n! bⁿ Gₙ = Pg n a b d X Y` for the series `G` of
  `Soft22.lean` (`fact_choose`: `i! C(e, i) = e(e - 1)⋯(e - i + 1)` in `ℤ₇`).
* `soft_cap`: if `Pg N a b d X Y` is a unit at the base point, a residue disc contains at most
  `N` solutions.
* `norm_Pg`: `Pg` is a unit when its value at the residues is nonzero.
* `roots_k7`, `crit_res`: at a place with `D` small and `q_A(h)` small, `h̄` is the critical root
  of the row (the other roots of `q_A` are excluded by the letters).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Chart1 NahmDR.FlatExtra
  NahmDR.Cubic22 NahmDR.Soft22 NahmDR.Res22

namespace NahmDR.Cap23

/-! ## Strassmann with a unit coefficient -/

/-- **At most `N` zeros** in the open unit disc when the coefficients are integral and the
`N`-th one is a unit. -/
theorem card_le_unit (a : ℕ → C7) (ha1 : ∀ n, ‖a n‖ ≤ 1) {N : ℕ} (hN : 1 ≤ N)
    (haN : ‖a N‖ = 1) (T : Finset C7) (hT : ∀ t ∈ T, ‖t‖ < 1 ∧ StrassmannC.ev a t = 0) :
    T.card ≤ N := by
  classical
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · rw [hTe, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨c, hcT, hcmax⟩ := Finset.exists_max_image T (fun t => ‖t‖) hTne
  by_cases hc0 : c = 0
  · have hsub : ∀ t ∈ T, t = 0 := fun t ht => by
      have := hcmax t ht
      rw [hc0, norm_zero] at this
      exact norm_le_zero_iff.mp this
    have : T.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht => by rw [hsub s hs, hsub t ht]
    omega
  have hc1 : ‖c‖ < 1 := (hT c hcT).1
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hnull : StrassmannC.Null fun n => a n * c ^ n := by
    refine StrassmannC.Null.of_le (c := fun n => c ^ n) ?_ fun n => ?_
    · show Filter.Tendsto (fun n => ‖c ^ n‖) Filter.atTop (nhds 0)
      simp only [norm_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hc1
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha1 n)
  have hS : ∀ x ∈ T, ‖x‖ ≤ ‖c‖ ∧ StrassmannC.ev a x = 0 := fun x hx =>
    ⟨hcmax x hx, (hT x hx).2⟩
  -- the terms after `N` are below the `N`-th one
  have hbig : ∀ n, N < n → ‖a n‖ * ‖c‖ ^ n < ‖a N‖ * ‖c‖ ^ N := fun n hn => by
    rw [haN, one_mul]
    exact (mul_le_of_le_one_left (by positivity) (ha1 n)).trans_lt
      (pow_lt_pow_right_of_lt_one₀ hcpos hc1 hn)
  -- the last largest term among `0, …, N`
  obtain ⟨n0, hn0, hn0max⟩ := Finset.exists_max_image (Finset.range (N + 1))
    (fun n => ‖a n‖ * ‖c‖ ^ n) ⟨N, Finset.self_mem_range_succ N⟩
  have hmax0 : ∀ n, n ≤ N → ‖a n‖ * ‖c‖ ^ n ≤ ‖a n0‖ * ‖c‖ ^ n0 := fun n hn =>
    hn0max n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hne : ((Finset.range (N + 1)).filter fun n =>
      ‖a n‖ * ‖c‖ ^ n = ‖a n0‖ * ‖c‖ ^ n0).Nonempty :=
    ⟨n0, Finset.mem_filter.mpr ⟨hn0, rfl⟩⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ((Finset.range (N + 1)).filter fun n =>
      ‖a n‖ * ‖c‖ ^ n = ‖a n0‖ * ‖c‖ ^ n0).max' hne := ⟨_, rfl⟩
  have hKmem : K ∈ (Finset.range (N + 1)).filter fun n =>
      ‖a n‖ * ‖c‖ ^ n = ‖a n0‖ * ‖c‖ ^ n0 := by
    rw [hKdef]
    exact Finset.max'_mem _ hne
  obtain ⟨hKr, hKf0⟩ := Finset.mem_filter.mp hKmem
  have hKf : ‖a K‖ * ‖c‖ ^ K = ‖a n0‖ * ‖c‖ ^ n0 := hKf0
  have hKN : K ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hKr)
  have hNle : ‖a N‖ * ‖c‖ ^ N ≤ ‖a n0‖ * ‖c‖ ^ n0 := hmax0 N le_rfl
  refine (card_zeros_C7_le a hc0 hnull K (fun n => ?_) (fun n hn => ?_) T hS).trans hKN
  · rw [hKf]
    by_cases hnN : n ≤ N
    · exact hmax0 n hnN
    · exact (hbig n (not_le.mp hnN)).le.trans hNle
  · rw [hKf]
    by_cases hnN : n ≤ N
    · rcases lt_or_eq_of_le (hmax0 n hnN) with hlt | heq
      · exact hlt
      · exfalso
        have hmem : n ∈ (Finset.range (N + 1)).filter fun n =>
            ‖a n‖ * ‖c‖ ^ n = ‖a n0‖ * ‖c‖ ^ n0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hnN), heq⟩
        have hnK : n ≤ K := by
          rw [hKdef]
          exact Finset.le_max' _ n hmem
        omega
    · exact (hbig n (not_le.mp hnN)).trans_le hNle

/-! ## Binomial coefficients and the coefficients of `G` -/

/-- `∏_{k < i} (e - k)` in `ℤ₇`. -/
def descP (e : ℤ_[7]) (i : ℕ) : ℤ_[7] := ∏ k ∈ Finset.range i, (e - (k : ℤ_[7]))

/-- `i! C(e, i) = e(e - 1)⋯(e - i + 1)`. -/
theorem fact_choose : ∀ (i : ℕ) (e : ℤ_[7]), (i.factorial : ℤ_[7]) * Ring.choose e i = descP e i
  | 0, e => by
    rw [Nat.factorial_zero, Nat.cast_one, one_mul, Ring.choose_zero_right, descP,
      Finset.prod_range_zero]
  | i + 1, e => by
    have ih := fact_choose i (e - 1)
    have ha := choose_absorb e i
    have e1 : ∏ k ∈ Finset.range i, (e - ((k + 1 : ℕ) : ℤ_[7])) = descP (e - 1) i := by
      unfold descP
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Nat.cast_succ]
      ring
    rw [descP, Finset.prod_range_succ', e1, ← ih, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, Nat.cast_zero, sub_zero]
    linear_combination (i.factorial : ℤ_[7]) * ha

/-- `i! bⁱ C(c, i) = dsc (b c) b i`. -/
theorem scaled_dsc (c : ℤ_[7]) (b : C7) (i : ℕ) :
    (i.factorial : C7) * b ^ i * ιC (Ring.choose c i) = dsc (b * ιC c) b i := by
  have h := congrArg ιC (fact_choose i c)
  rw [map_mul, map_natCast, descP, map_prod] at h
  have e2 : dsc (b * ιC c) b i =
      (∏ _k ∈ Finset.range i, b) * ∏ k ∈ Finset.range i, ιC (c - (k : ℤ_[7])) := by
    unfold dsc
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sub, map_natCast]
    ring
  rw [e2, ← h, Finset.prod_const, Finset.card_range]
  ring

theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → O7) :
    ((∑ i ∈ s, f i : O7) : C7) = ∑ i ∈ s, (f i : C7) :=
  map_sum O7.subtype f s

/-- The coefficients of `(1 + κ s)^c (1 + s)^{c'}`. -/
theorem coe_coeff_prod (c c' : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (n : ℕ) :
    ((coeff n (Bs c hκ * Bs c' i_one) : O7) : C7) =
      ∑ i ∈ Finset.range (n + 1), ιC (Ring.choose c i) * κ ^ i * ιC (Ring.choose c' (n - i)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [Subring.coe_mul, coe_coeff_Bs, coe_coeff_Bs, bs, bs, one_pow, mul_one]

/-- `n! bⁿ` times the coefficient of `sⁿ` in `(1 + κ s)^c (1 + s)^{c'}`. -/
theorem cprod_eq (c c' : ℤ_[7]) {κ : C7} (hκ : ‖κ‖ ≤ 1) (b : C7) (n : ℕ) :
    (n.factorial : C7) * b ^ n * ((coeff n (Bs c hκ * Bs c' i_one) : O7) : C7) =
      cprod (b * ιC c) (b * ιC c') b κ n := by
  rw [coe_coeff_prod, Finset.mul_sum, cprod]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hf : (n.factorial : C7) =
      (n.choose i : C7) * (i.factorial : C7) * ((n - i).factorial : C7) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hin]
  have hb : b ^ n = b ^ i * b ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le hin]
  rw [← scaled_dsc c b i, ← scaled_dsc c' b (n - i), hf, hb]
  ring

/-! ## Ring homomorphisms and residues -/

section Map

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_dsc (f : R →+* S) (F b : R) (i : ℕ) : f (dsc F b i) = dsc (f F) (f b) i := by
  unfold dsc
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_sub, map_mul, map_natCast]

theorem map_cprod (f : R →+* S) (F F' b κ : R) (n : ℕ) :
    f (cprod F F' b κ n) = cprod (f F) (f F') (f b) (f κ) n := by
  unfold cprod
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_natCast, map_dsc, map_pow]

theorem map_Pg (f : R →+* S) (n : ℕ) (a b d X Y : R) :
    f (Pg n a b d X Y) = Pg n (f a) (f b) (f d) (f X) (f Y) := by
  unfold Pg
  simp only [map_sub, map_mul, map_neg, map_one, map_pow, map_cprod]

end Map

/-- `Pg` at integral points is a unit when its value at the residues is nonzero. -/
theorem norm_Pg {n : ℕ} {aO bO dO XO YO : O7} {a0 b0 d0 X0 Y0 : ZMod 7}
    (ra : res aO = φ7 a0) (rb : res bO = φ7 b0) (rd : res dO = φ7 d0) (rX : res XO = φ7 X0)
    (rY : res YO = φ7 Y0) (hz : Pg n a0 b0 d0 X0 Y0 ≠ 0) :
    ‖Pg n (aO : C7) (bO : C7) (dO : C7) (XO : C7) (YO : C7)‖ = 1 := by
  have hc : ((Pg n aO bO dO XO YO : O7) : C7) =
      Pg n (aO : C7) (bO : C7) (dO : C7) (XO : C7) (YO : C7) :=
    map_Pg O7.subtype n aO bO dO XO YO
  have h1 := map_Pg res n aO bO dO XO YO
  have h2 := map_Pg φ7 n a0 b0 d0 X0 Y0
  have hr : res (Pg n aO bO dO XO YO) = φ7 (Pg n a0 b0 d0 X0 Y0) := by
    rw [h1, ra, rb, rd, rX, rY, ← h2]
  have hne : res (Pg n aO bO dO XO YO) ≠ 0 := by
    rw [hr]
    exact fun h => hz (φ7_injective (h.trans (map_zero φ7).symm))
  rw [← hc]
  exact res_ne_zero.mp hne

/-! ## The count -/

/-- **The local length at a determinant point**: if `Pg N a b d X Y = N! b^N G_N` is a unit at
the base point, the residue disc contains at most `N` solutions. -/
theorem soft_cap {m : ℕ} {α β δ : ℤ} (hm : Nat.Coprime 7 m) (hβ : ‖(β : C7)‖ = 1)
    {a b d : C7} (ha : a * m = α) (hb : b * m = β) (hd : d * m = δ)
    (S : Finset (C7 × C7)) (x0 y0 : C7) (hp0 : (x0, y0) ∈ S)
    (hS : ∀ p ∈ S, ‖p.1‖ = 1 ∧ ‖1 - p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖1 - p.2‖ = 1 ∧
      (1 - p.1) ^ m = p.1 ^ α * p.2 ^ β ∧ (1 - p.2) ^ m = p.1 ^ β * p.2 ^ δ ∧
      ‖p.1 - x0‖ < 1 ∧ ‖p.2 - y0‖ < 1)
    {X Y : C7} (hXx : X * (1 - x0) = x0) (hYy : Y * (1 - y0) = y0)
    {N : ℕ} (hN : 1 ≤ N) (hP : ‖Pg N a b d X Y‖ = 1) : S.card ≤ N := by
  classical
  obtain ⟨nx0, n1x0, ny0, n1y0, E10, E20, -, -⟩ := hS (x0, y0) hp0
  simp only at nx0 n1x0 ny0 n1y0 E10 E20
  have hx00 : x0 ≠ 0 := fun h => by rw [h, norm_zero] at nx0; exact zero_ne_one nx0
  have hy00 : y0 ≠ 0 := fun h => by rw [h, norm_zero] at ny0; exact zero_ne_one ny0
  have h1x00 : 1 - x0 ≠ 0 := fun h => by rw [h, norm_zero] at n1x0; exact zero_ne_one n1x0
  have h1y00 : 1 - y0 ≠ 0 := fun h => by rw [h, norm_zero] at n1y0; exact zero_ne_one n1y0
  -- norms
  have nm : ‖(m : C7)‖ = 1 := C7.norm_natCast_eq_one hm
  have hm0 : (m : C7) ≠ 0 := fun h => by rw [h, norm_zero] at nm; exact zero_ne_one nm
  have nb : ‖b‖ = 1 := by
    have e := congrArg norm hb
    rw [norm_mul, nm, mul_one] at e
    rw [e]
    exact hβ
  have nX : ‖X‖ = 1 := by
    have e := congrArg norm hXx
    rwa [norm_mul, n1x0, mul_one, nx0] at e
  have nY : ‖Y‖ = 1 := by
    have e := congrArg norm hYy
    rwa [norm_mul, n1y0, mul_one, ny0] at e
  -- the exponents in `ℤ₇`
  have hmZ : ‖(m : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_natCast]
    exact nm
  have hβZ : ‖(β : ℤ_[7])‖ = 1 := by
    rw [← norm_ιC, map_intCast]
    exact hβ
  obtain ⟨mi, hmi⟩ := (PadicInt.isUnit_iff.mpr hmZ).exists_right_inv
  obtain ⟨βi, hβi⟩ := (PadicInt.isUnit_iff.mpr hβZ).exists_right_inv
  obtain ⟨e1, e2, e3, e4, r1, r2, r3, r4⟩ : ∃ e1 e2 e3 e4 : ℤ_[7],
      (β : ℤ_[7]) * e1 = (m : ℤ_[7]) ∧ (β : ℤ_[7]) * e2 = -(α : ℤ_[7]) ∧
        (m : ℤ_[7]) * e3 = (δ : ℤ_[7]) * e1 ∧
          (m : ℤ_[7]) * e4 = (β : ℤ_[7]) + (δ : ℤ_[7]) * e2 := by
    refine ⟨(m : ℤ_[7]) * βi, -(α : ℤ_[7]) * βi, (δ : ℤ_[7]) * βi,
      ((β : ℤ_[7]) * β - α * δ) * βi * mi, ?_, ?_, ?_, ?_⟩
    · linear_combination (m : ℤ_[7]) * hβi
    · linear_combination (-(α : ℤ_[7])) * hβi
    · ring
    · linear_combination (((β : ℤ_[7]) * β - α * δ) * βi) * hmi + (β : ℤ_[7]) * hβi
  -- the exponents in `ℂ₇`
  have R1 : (β : C7) * ιC e1 = (m : C7) := by
    have h := congrArg ιC r1
    simpa only [map_mul, map_intCast, map_natCast] using h
  have R2 : (β : C7) * ιC e2 = -(α : C7) := by
    have h := congrArg ιC r2
    simpa only [map_mul, map_neg, map_intCast] using h
  have R3 : (m : C7) * ιC e3 = (δ : C7) * ιC e1 := by
    have h := congrArg ιC r3
    simpa only [map_mul, map_intCast, map_natCast] using h
  have R4 : (m : C7) * ιC e4 = (β : C7) + (δ : C7) * ιC e2 := by
    have h := congrArg ιC r4
    simpa only [map_mul, map_add, map_intCast, map_natCast] using h
  have hE1 : b * ιC e1 = 1 := by
    have h : (b * ιC e1 - 1) * (m : C7) = 0 := by linear_combination ιC e1 * hb + R1
    have h' := (mul_eq_zero.mp h).resolve_right hm0
    linear_combination h'
  have hE2 : b * ιC e2 = -a := by
    have h : (b * ιC e2 + a) * (m : C7) = 0 := by linear_combination ιC e2 * hb + R2 + ha
    have h' := (mul_eq_zero.mp h).resolve_right hm0
    linear_combination h'
  have hE3 : b * ιC e3 = d := by
    have h : (b * ιC e3 - d) * (m : C7) = 0 := by
      linear_combination b * R3 + (-(b * ιC e1)) * hd + (d * (m : C7)) * hE1
    have h' := (mul_eq_zero.mp h).resolve_right hm0
    linear_combination h'
  have hE4 : b * ιC e4 = b ^ 2 - a * d := by
    have h : (b * ιC e4 - (b ^ 2 - a * d)) * (m : C7) = 0 := by
      linear_combination b * R4 + (-b) * hb + (δ : C7) * hE2 + a * hd
    have h' := (mul_eq_zero.mp h).resolve_right hm0
    linear_combination h'
  -- the series
  have hκ : ‖-X‖ ≤ 1 := by
    rw [norm_neg]
    exact nX.le
  obtain ⟨YO, hYO⟩ : ∃ YO : O7, (YO : C7) = Y := ⟨⟨Y, mem_O7.mpr nY.le⟩, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : PowerSeries O7, G = Gser e1 e2 e3 e4 hκ YO := ⟨_, rfl⟩
  have ha1 : ∀ n, ‖((coeff n G : O7) : C7)‖ ≤ 1 := fun n => mem_O7.mp (coeff n G).2
  -- a point gives a zero of the series, and is determined by it
  have key : ∀ (sO ξ : O7) (hs : ‖(sO : C7)‖ < 1) (hξ : ‖(ξ : C7)‖ < 1),
      (ξ : C7) = -(X * (sO : C7)) → ∀ p ∈ S, (sO : C7) = (p.1 - x0) / x0 →
        ((evO sO hs G : O7) : C7) = 0 ∧ p.2 = y0 * (cbr e1 hξ * cbr e2 hs) := by
    intro sO ξ hs hξ eξ p hp es
    obtain ⟨nx, n1x, ny, n1y, E1, E2, cx, cy⟩ := hS p hp
    obtain ⟨t, ht⟩ : ∃ t : C7, t = (p.2 - y0) / y0 := ⟨_, rfl⟩
    have hsx : (sO : C7) * x0 = p.1 - x0 := by
      rw [es]
      exact div_mul_cancel₀ _ hx00
    have hty : t * y0 = p.2 - y0 := by
      rw [ht]
      exact div_mul_cancel₀ _ hy00
    have nt : ‖t‖ < 1 := by
      rw [ht, norm_div, ny0, div_one]
      exact cy
    have ex' : p.1 = x0 * (1 + (sO : C7)) := by linear_combination (-1 : C7) * hsx
    have ey' : p.2 = y0 * (1 + t) := by linear_combination (-1 : C7) * hty
    have e1x : 1 - p.1 = (1 - x0) * (1 + -(X * (sO : C7))) := by
      linear_combination hsx + (sO : C7) * hXx
    have e1y : 1 - p.2 = (1 - y0) * (1 + -(Y * t)) := by linear_combination hty + t * hYy
    have k1 : (1 + -(X * (sO : C7))) ^ m = (1 + (sO : C7)) ^ α * (1 + t) ^ β := by
      have h : (1 - x0) ^ m * (1 + -(X * (sO : C7))) ^ m =
          (1 - x0) ^ m * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) := by
        calc (1 - x0) ^ m * (1 + -(X * (sO : C7))) ^ m = (1 - p.1) ^ m := by rw [e1x, mul_pow]
          _ = (x0 * (1 + (sO : C7))) ^ α * (y0 * (1 + t)) ^ β := by rw [E1, ← ex', ← ey']
          _ = x0 ^ α * (1 + (sO : C7)) ^ α * (y0 ^ β * (1 + t) ^ β) := by
            rw [mul_zpow, mul_zpow]
          _ = x0 ^ α * y0 ^ β * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) := mul_mul_mul_comm _ _ _ _
          _ = (1 - x0) ^ m * ((1 + (sO : C7)) ^ α * (1 + t) ^ β) := by rw [E10]
      exact mul_left_cancel₀ (pow_ne_zero m h1x00) h
    have k2 : (1 + -(Y * t)) ^ m = (1 + t) ^ δ * (1 + (sO : C7)) ^ β := by
      have h : (1 - y0) ^ m * (1 + -(Y * t)) ^ m =
          (1 - y0) ^ m * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β) := by
        calc (1 - y0) ^ m * (1 + -(Y * t)) ^ m = (1 - p.2) ^ m := by rw [e1y, mul_pow]
          _ = (x0 * (1 + (sO : C7))) ^ β * (y0 * (1 + t)) ^ δ := by rw [E2, ← ex', ← ey']
          _ = x0 ^ β * (1 + (sO : C7)) ^ β * (y0 ^ δ * (1 + t) ^ δ) := by
            rw [mul_zpow, mul_zpow]
          _ = x0 ^ β * y0 ^ δ * ((1 + (sO : C7)) ^ β * (1 + t) ^ δ) := mul_mul_mul_comm _ _ _ _
          _ = x0 ^ β * y0 ^ δ * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β) := by
            rw [mul_comm ((1 + (sO : C7)) ^ β) ((1 + t) ^ δ)]
          _ = (1 - y0) ^ m * ((1 + t) ^ δ * (1 + (sO : C7)) ^ β) := by rw [E20]
      exact mul_left_cancel₀ (pow_ne_zero m h1y00) h
    rw [← eξ] at k1
    obtain ⟨q1, q2'⟩ := soft_eq hm hβ r1 r2 r3 r4 hξ hs nY.le nt k1 k2
    have eκ : (ξ : C7) = -X * (sO : C7) := by rw [eξ, neg_mul]
    have hv := coe_evO_Gser e1 e2 e3 e4 hκ YO hs hξ eκ
    rw [← hG, ← q1, ← q2', hYO] at hv
    refine ⟨?_, ?_⟩
    · rw [hv]
      ring
    · rw [← q1]
      exact ey'
  -- the zeros
  obtain ⟨T, hTdef⟩ : ∃ T : Finset C7, T = S.image fun p : C7 × C7 => (p.1 - x0) / x0 :=
    ⟨_, rfl⟩
  have small_of : ∀ p ∈ S, ‖(p.1 - x0) / x0‖ < 1 := by
    intro p hp
    rw [norm_div, nx0, div_one]
    exact (hS p hp).2.2.2.2.2.2.1
  have hT : ∀ u ∈ T, ‖u‖ < 1 ∧ StrassmannC.ev (fun n => ((coeff n G : O7) : C7)) u = 0 := by
    intro u hu
    rw [hTdef] at hu
    obtain ⟨p, hp, hpu0⟩ := Finset.mem_image.mp hu
    have hpu : (p.1 - x0) / x0 = u := hpu0
    have hlt : ‖u‖ < 1 := by
      rw [← hpu]
      exact small_of p hp
    obtain ⟨sO, hsO⟩ : ∃ sO : O7, (sO : C7) = u := ⟨⟨u, mem_O7.mpr hlt.le⟩, rfl⟩
    have hs : ‖(sO : C7)‖ < 1 := by
      rw [hsO]
      exact hlt
    have hξlt : ‖-(X * (sO : C7))‖ < 1 := by
      rw [norm_neg, norm_mul, nX, one_mul]
      exact hs
    obtain ⟨ξ, hξe⟩ : ∃ ξ : O7, (ξ : C7) = -(X * (sO : C7)) :=
      ⟨⟨-(X * (sO : C7)), mem_O7.mpr hξlt.le⟩, rfl⟩
    have hξ : ‖(ξ : C7)‖ < 1 := by
      rw [hξe]
      exact hξlt
    obtain ⟨h0, -⟩ := key sO ξ hs hξ hξe p hp (hsO.trans hpu.symm)
    refine ⟨hlt, ?_⟩
    rw [← hsO, ← coe_evO_eq_ev G hs]
    exact h0
  have hinj : Set.InjOn (fun p : C7 × C7 => (p.1 - x0) / x0) (S : Set (C7 × C7)) := by
    intro p hp p' hp' hpp
    have hpS : p ∈ S := Finset.mem_coe.mp hp
    have hpS' : p' ∈ S := Finset.mem_coe.mp hp'
    have hpp' : (p.1 - x0) / x0 = (p'.1 - x0) / x0 := hpp
    have hlt : ‖(p.1 - x0) / x0‖ < 1 := small_of p hpS
    obtain ⟨sO, hsO⟩ : ∃ sO : O7, (sO : C7) = (p.1 - x0) / x0 :=
      ⟨⟨(p.1 - x0) / x0, mem_O7.mpr hlt.le⟩, rfl⟩
    have hs : ‖(sO : C7)‖ < 1 := by
      rw [hsO]
      exact hlt
    have hξlt : ‖-(X * (sO : C7))‖ < 1 := by
      rw [norm_neg, norm_mul, nX, one_mul]
      exact hs
    obtain ⟨ξ, hξe⟩ : ∃ ξ : O7, (ξ : C7) = -(X * (sO : C7)) :=
      ⟨⟨-(X * (sO : C7)), mem_O7.mpr hξlt.le⟩, rfl⟩
    have hξ : ‖(ξ : C7)‖ < 1 := by
      rw [hξe]
      exact hξlt
    obtain ⟨-, h2⟩ := key sO ξ hs hξ hξe p hpS hsO
    obtain ⟨-, h2'⟩ := key sO ξ hs hξ hξe p' hpS' (hsO.trans hpp')
    have h1 : p.1 = p'.1 := by
      have h := (div_left_inj' hx00).mp hpp'
      exact sub_left_inj.mp h
    exact Prod.ext h1 (h2.trans h2'.symm)
  have hcard : T.card = S.card := by
    rw [hTdef]
    exact Finset.card_image_of_injOn hinj
  -- the `N`-th coefficient is a unit
  have hN0 : N ≠ 0 := by omega
  have gN : ((coeff N G : O7) : C7) =
      0 - Y * (((coeff N (Bs e1 hκ * Bs e2 i_one) : O7) : C7) - 0) -
        ((coeff N (Bs e3 hκ * Bs e4 i_one) : O7) : C7) := by
    rw [hG, coe_coeff_G_pos e1 e2 e3 e4 hκ YO hN0, hYO]
  have c12 := cprod_eq e1 e2 hκ b N
  have c34 := cprod_eq e3 e4 hκ b N
  rw [hE1, hE2] at c12
  rw [hE3, hE4] at c34
  have hPN : (N.factorial : C7) * b ^ N * ((coeff N G : O7) : C7) = Pg N a b d X Y := by
    rw [gN, Pg, ← c12, ← c34]
    ring
  have nG : ‖((coeff N G : O7) : C7)‖ = 1 := by
    have h := congrArg norm hPN
    rw [hP, norm_mul, norm_mul, norm_pow, nb, one_pow, mul_one] at h
    have h1 : ‖(N.factorial : C7)‖ ≤ 1 := norm_nat_le _
    by_contra hne
    have h3 : ‖((coeff N G : O7) : C7)‖ < 1 := lt_of_le_of_ne (ha1 N) hne
    have h4 : ‖(N.factorial : C7)‖ * ‖((coeff N G : O7) : C7)‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) h3
    rw [h] at h4
    exact lt_irrefl _ h4
  rw [← hcard]
  exact card_le_unit (fun n => ((coeff n G : O7) : C7)) ha1 hN nG T hT

/-! ## The roots of `q_A` in the residue field

The arguments are written for an injective ring map `φ : 𝔽₇ → S` into a domain and then applied
to `φ7 : 𝔽₇ → k₇`. -/

section Gen

theorem gmap_k3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : R) :
    φ (k3 d) = k3 (φ d) := by
  simp only [k3, map_mul, map_sub, map_one]

theorem gmap_k2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (b d : R) :
    φ (k2 b d) = k2 (φ b) (φ d) := by
  simp only [k2, map_neg, map_mul, map_pow, map_add, map_sub, map_one, map_ofNat]

theorem gmap_k1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : R) :
    φ (k1 a b) = k1 (φ a) (φ b) := by
  simp only [k1, map_mul, map_pow, map_add, map_sub, map_one, map_ofNat]

theorem gmap_k0 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : R) :
    φ (k0 a b) = k0 (φ a) (φ b) := by
  simp only [k0, map_neg, map_mul, map_pow, map_sub, map_one]

/-- **The roots of `q_A`** in a domain containing `𝔽₇` are the roots in `𝔽₇` found by
`splitZ`. -/
theorem roots_gen {S : Type*} [CommRing S] [IsDomain S] (φ : ZMod 7 →+* S)
    (hφ : Function.Injective φ) {a b d : ZMod 7} (hs : splitZ a b d = true) {h : S}
    (hq : qcub (φ a) (φ b) (φ d) h = 0) :
    h = φ (qr a b d 0) ∨ h = φ (qr a b d 1) ∨ h = φ (qr a b d 2) := by
  have ne : ∀ {z : ZMod 7}, z ≠ 0 → φ z ≠ 0 := fun hz h0 =>
    hz (hφ (h0.trans (map_zero φ).symm))
  rw [qcub_eq, ← gmap_k3 φ, ← gmap_k2 φ, ← gmap_k1 φ, ← gmap_k0 φ] at hq
  unfold splitZ at hs
  split_ifs at hs with c3 c2 c1
  · -- a cubic
    simp only [vieta3, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨v2, v1⟩, v0⟩ := hs
    have w2 := congrArg φ v2
    have w1 := congrArg φ v1
    have w0 := congrArg φ v0
    simp only [map_neg, map_mul, map_add] at w2 w1 w0
    have e : φ (k3 d) * ((h - φ (qr a b d 0)) * (h - φ (qr a b d 1)) *
        (h - φ (qr a b d 2))) = 0 := by
      linear_combination hq - h ^ 2 * w2 - h * w1 - w0
    rcases mul_eq_zero.mp e with h0 | h0
    · exact absurd h0 (ne c3)
    rcases mul_eq_zero.mp h0 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · exact Or.inl (sub_eq_zero.mp h0)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h0))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h0))
  · -- a quadratic
    have z3 : k3 d = 0 := not_not.mp c3
    rw [z3, map_zero] at hq
    simp only [vieta2, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨v1, v0⟩ := hs
    have w1 := congrArg φ v1
    have w0 := congrArg φ v0
    simp only [map_neg, map_mul, map_add] at w1 w0
    have e : φ (k2 b d) * ((h - φ (qr a b d 0)) * (h - φ (qr a b d 1))) = 0 := by
      linear_combination hq - h * w1 - w0
    rcases mul_eq_zero.mp e with h0 | h0
    · exact absurd h0 (ne c2)
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact Or.inl (sub_eq_zero.mp h0)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h0))
  · -- a linear polynomial
    have z3 : k3 d = 0 := not_not.mp c3
    have z2 : k2 b d = 0 := not_not.mp c2
    rw [z3, z2, map_zero] at hq
    simp only [vieta1, decide_eq_true_eq] at hs
    have w0 := congrArg φ hs
    simp only [map_neg, map_mul] at w0
    have e : φ (k1 a b) * (h - φ (qr a b d 0)) = 0 := by
      linear_combination hq - w0
    rcases mul_eq_zero.mp e with h0 | h0
    · exact absurd h0 (ne c1)
    · exact Or.inl (sub_eq_zero.mp h0)
  · -- a nonzero constant
    have z3 : k3 d = 0 := not_not.mp c3
    have z2 : k2 b d = 0 := not_not.mp c2
    have z1 : k1 a b = 0 := not_not.mp c1
    rw [z3, z2, z1, map_zero] at hq
    have h0 : k0 a b ≠ 0 := of_decide_eq_true hs
    exfalso
    have e : φ (k0 a b) = 0 := by linear_combination hq
    exact ne h0 e

/-- An excluded root is not the residue of `h` at a place whose letters are units. -/
theorem excl_gen {S : Type*} [CommRing S] [IsDomain S] (φ : ZMod 7 →+* S)
    (hφ : Function.Injective φ) {a b d r : ZMod 7} (hr : exclZ a b d r = true) (hb0 : b ≠ 0)
    {hb Xb Yb : S} (eh : hb = φ a + Xb) (hD : hb * (φ d + Yb) = φ b ^ 2)
    (hh : hb = φ r) (uX : Xb ≠ 0) (uX1 : 1 + Xb ≠ 0) (uY : Yb ≠ 0) (uY1 : 1 + Yb ≠ 0) :
    False := by
  have hbne : hb ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hD
    have hb2 : φ b = 0 := (pow_eq_zero_iff two_ne_zero).mp hD.symm
    exact hb0 (hφ (hb2.trans (map_zero φ).symm))
  simp only [exclZ, Bool.or_eq_true, decide_eq_true_eq] at hr
  rcases hr with (((h0 | h0) | h0) | h0) | h0
  · rw [h0, map_zero] at hh
    exact hbne hh
  · rw [h0] at hh
    have e : Xb = 0 := by linear_combination hh - eh
    exact uX e
  · rw [h0, map_sub, map_one] at hh
    have e : 1 + Xb = 0 := by linear_combination hh - eh
    exact uX1 e
  · have w := congrArg φ h0
    rw [map_pow, map_mul, ← hh] at w
    have e : hb * Yb = 0 := by linear_combination hD + w
    rcases mul_eq_zero.mp e with e | e
    · exact hbne e
    · exact uY e
  · have w := congrArg φ h0
    rw [map_add, map_pow, map_mul, map_sub, map_one, ← hh, map_zero] at w
    have e : hb * (1 + Yb) = 0 := by linear_combination hD + w
    rcases mul_eq_zero.mp e with e | e
    · exact hbne e
    · exact uY1 e

/-- **The residue of a critical place.** At a place with `b` a unit, the letters
`X, 1 + X, Y, 1 + Y` units, `D` small and `q_A(h)` small, `h̄` is the critical root of the
row. -/
theorem crit_gen {S : Type*} [CommRing S] [IsDomain S] (φ : ZMod 7 →+* S)
    (hφ : Function.Injective φ) {a b d : ZMod 7} (hs : splitZ a b d = true)
    (hok : rootsOK a b d = true) (hb0 : b ≠ 0) {hb Xb Yb : S} (eh : hb = φ a + Xb)
    (hD : hb * (φ d + Yb) = φ b ^ 2) (hq : qcub (φ a) (φ b) (φ d) hb = 0) (uX : Xb ≠ 0)
    (uX1 : 1 + Xb ≠ 0) (uY : Yb ≠ 0) (uY1 : 1 + Yb ≠ 0) :
    hasCritZ a b d = true ∧ hb = φ (critZ a b d) := by
  have hroot : ∃ i ∈ ([0, 1, 2] : List ℕ), hb = φ (qr a b d i) := by
    rcases roots_gen φ hφ hs hq with h0 | h0 | h0
    · exact ⟨0, by simp, h0⟩
    · exact ⟨1, by simp, h0⟩
    · exact ⟨2, by simp, h0⟩
  obtain ⟨i, hi, hhi⟩ := hroot
  have hor : (exclZ a b d (qr a b d i) || decide (qr a b d i = critZ a b d)) = true :=
    List.all_eq_true.mp hok i hi
  rw [Bool.or_eq_true] at hor
  rcases hor with hx | hc
  · exact (excl_gen φ hφ hx hb0 eh hD hhi uX uX1 uY uY1).elim
  have hc' : qr a b d i = critZ a b d := of_decide_eq_true hc
  have hcrit : hb = φ (critZ a b d) := by rw [hhi, hc']
  refine ⟨?_, hcrit⟩
  by_contra hne
  have hnil : critL a b d = [] := by
    cases hl : critL a b d with
    | nil => rfl
    | cons r rs =>
      exfalso
      apply hne
      unfold hasCritZ
      simp [hl]
  have hz : critZ a b d = 0 := by
    show (critL a b d).headD 0 = 0
    rw [hnil]
    rfl
  have hx : exclZ a b d (critZ a b d) = true := by
    rw [hz]
    simp [exclZ]
  exact excl_gen φ hφ hx hb0 eh hD hcrit uX uX1 uY uY1

end Gen

/-! ## In the residue field `k₇` -/

theorem map_k3 (d : ZMod 7) : φ7 (k3 d) = k3 (φ7 d) := gmap_k3 φ7 d

theorem map_k2 (b d : ZMod 7) : φ7 (k2 b d) = k2 (φ7 b) (φ7 d) := gmap_k2 φ7 b d

theorem map_k1 (a b : ZMod 7) : φ7 (k1 a b) = k1 (φ7 a) (φ7 b) := gmap_k1 φ7 a b

theorem map_k0 (a b : ZMod 7) : φ7 (k0 a b) = k0 (φ7 a) (φ7 b) := gmap_k0 φ7 a b

theorem phi_ne {z : ZMod 7} (hz : z ≠ 0) : φ7 z ≠ 0 := fun h =>
  hz (φ7_injective (h.trans (RingHom.map_zero φ7).symm))

/-- **The roots of `q_A` in `k₇`** are the roots in `𝔽₇` found by `splitZ`. -/
theorem roots_k7 {a b d : ZMod 7} (hs : splitZ a b d = true) {h : k7}
    (hq : qcub (φ7 a) (φ7 b) (φ7 d) h = 0) :
    h = φ7 (qr a b d 0) ∨ h = φ7 (qr a b d 1) ∨ h = φ7 (qr a b d 2) :=
  roots_gen φ7 φ7_injective hs hq

/-- An excluded root is not the residue of `h` at a place whose letters are units. -/
theorem excl_false {a b d r : ZMod 7} (hr : exclZ a b d r = true) (hb0 : b ≠ 0)
    {hb Xb Yb : k7} (eh : hb = φ7 a + Xb) (hD : hb * (φ7 d + Yb) = φ7 b ^ 2)
    (hh : hb = φ7 r) (uX : Xb ≠ 0) (uX1 : 1 + Xb ≠ 0) (uY : Yb ≠ 0) (uY1 : 1 + Yb ≠ 0) :
    False :=
  excl_gen φ7 φ7_injective hr hb0 eh hD hh uX uX1 uY uY1

/-- **The residue of a critical place** in `k₇`. -/
theorem crit_res {a b d : ZMod 7} (hs : splitZ a b d = true) (hok : rootsOK a b d = true)
    (hb0 : b ≠ 0) {hb Xb Yb : k7} (eh : hb = φ7 a + Xb) (hD : hb * (φ7 d + Yb) = φ7 b ^ 2)
    (hq : qcub (φ7 a) (φ7 b) (φ7 d) hb = 0) (uX : Xb ≠ 0) (uX1 : 1 + Xb ≠ 0) (uY : Yb ≠ 0)
    (uY1 : 1 + Yb ≠ 0) : hasCritZ a b d = true ∧ hb = φ7 (critZ a b d) :=
  crit_gen φ7 φ7_injective hs hok hb0 eh hD hq uX uX1 uY uY1

end NahmDR.Cap23
