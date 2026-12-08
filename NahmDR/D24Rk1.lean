import NahmDR.D24Rk1Data
import NahmDR.D24Poly

/-!
# Lemma 4.12: rank-one edge divisibility

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. For rational `A, β, ρ` let `N₁(A, β; Z)`, `N₂(A, β; Z)` be the rank-one numerators and
`H = N₁ - ρ (A + Z)³ ∈ ℚ[Z]` (`N1p`, `N2p`, `Hp`: evaluations of the polynomials of `D24Rk1Data`).

* `Hp_ne_zero`: `H ≠ 0`. Its `Z³` coefficient is `1/24 - ρ`; for `ρ = 1/24` its `Z²` coefficient
  is `(6t² - 6t + 1)/12` with `t = β + A/2`, which has no rational zero.
* `edgediv` (**Lemma 4.12**): for `A > 0`, `H ∣ N₂` only if `A = 1`.

Proof of `edgediv`. Write `N₂ = H L`; `L` has degree at most `2` (at most `3` for `ρ = 1/24`).
The compiled identities of `D24Rk1Data` express `(A (A - 1))ᵏ P₄(A, β)` and `(A (A - 1))ᵏ P₅(A, β)`
as combinations of the coefficients of `N₂ - H L`, so `P₄ = P₅ = 0` when `A ≠ 0, 1`; then
`s P₄ + t P₅ = U(A)` gives `U(A) = 0`. A rational zero `n/m` of `U` in lowest terms would give a
nontrivial zero `(n, m)` of the homogenization of `U` modulo `5`, and there is none.

The file starts with general facts: the coefficients of a polynomial evaluated in `S[Z]`
(`coeff_eval`) and the slots a polynomial uses (`eval_congr_usesOnly`). It ends with the
evaluations of `H`, `N₂` and their homogenizations at points given slot by slot (`eval_Hq_of`, …),
used for the edges in `D24Width`.
-/

noncomputable section

namespace NahmDR.D24

open Polynomial

/-! ## Coefficients of an evaluation in `S[Z]` -/

section Coeff

variable {S : Type*} [CommRing S] [Algebra ℚ S]

/-- Grouping by the exponent of the slot `z`. -/
theorem eval_eq_sum_groupAt (v : ℕ → S) (z : ℕ) (q : QPoly) :
    QPoly.eval v q = ∑ k ∈ Finset.range (Univ.maxExp z q + 1),
      v z ^ k * QPoly.eval v (Univ.groupAt z k q) := by
  have h := Univ.eval_substVar v z (QPoly.var 37 z) q
  rw [QPoly.eval_var, Function.update_eq_self] at h
  rw [← h, Univ.substVar, TData.eval_hornerL, List.map_map, Univ.hval_map_range]
  simp only [Function.comp_apply, QPoly.eval_var]

theorem groupAt_eq_nil_of_lt {z k : ℕ} :
    ∀ {q : QPoly}, Univ.maxExp z q < k → Univ.groupAt z k q = []
  | [], _ => rfl
  | t :: q, hk => by
    have e : Univ.maxExp z (t :: q) = max (t.1.getD z 0) (Univ.maxExp z q) := rfl
    rw [e, max_lt_iff] at hk
    have ih : Univ.groupAt z k q = [] := groupAt_eq_nil_of_lt hk.2
    have hne : ¬ (t.1.getD z 0 == k) = true := by
      rw [beq_iff_eq]
      exact Nat.ne_of_lt hk.1
    unfold Univ.groupAt at ih ⊢
    rw [List.filter_cons, if_neg hne]
    exact ih

/-- **The coefficient of `Zᵏ`** of an evaluation with `Z` in the slot `z` and constants elsewhere:
the evaluation of the terms with exponent `k` in the slot `z`. -/
theorem coeff_eval {v : ℕ → S[X]} {w : ℕ → S} {z : ℕ} (hz : v z = X)
    (hv : ∀ i, i ≠ z → v i = C (w i)) (q : QPoly) (k : ℕ) :
    (QPoly.eval v q).coeff k = QPoly.eval w (Univ.groupAt z k q) := by
  have hg : ∀ j, QPoly.eval v (Univ.groupAt z j q) = C (QPoly.eval w (Univ.groupAt z j q)) := by
    intro j
    have e1 := eval_algHom (CAlgHom : S →ₐ[ℚ] S[X]) w (Univ.groupAt z j q)
    rw [CAlgHom_apply] at e1
    rw [e1]
    refine Univ.eval_congr _ fun t ht i hi => ?_
    unfold Univ.groupAt at ht
    obtain ⟨t', -, rfl⟩ := List.mem_map.mp ht
    have hiz : i ≠ z := by
      rintro rfl
      exact hi (Univ.getD_set_self _ _)
    rw [hv i hiz, Function.comp_apply, CAlgHom_apply]
  have hc : ∀ b, (v z ^ b * QPoly.eval v (Univ.groupAt z b q)).coeff k =
      if k = b then QPoly.eval w (Univ.groupAt z b q) else 0 := by
    intro b
    rw [hz, hg, mul_comm, coeff_C_mul_X_pow]
  rw [eval_eq_sum_groupAt v z q, finset_sum_coeff]
  simp only [hc, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [groupAt_eq_nil_of_lt (z := z) (k := k) (q := q) (by omega), QPoly.eval_nil]

theorem natDegree_eval_le {v : ℕ → S[X]} {w : ℕ → S} {z : ℕ} (hz : v z = X)
    (hv : ∀ i, i ≠ z → v i = C (w i)) (q : QPoly) :
    (QPoly.eval v q).natDegree ≤ Univ.maxExp z q := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_eval hz hv, groupAt_eq_nil_of_lt hN, QPoly.eval_nil]

/-- A compiled identity, evaluated. -/
theorem eval_eq_of_eqOK {p q : QPoly} (h : eqOK p q = true) (v : ℕ → S) :
    QPoly.eval v p = QPoly.eval v q := by
  have h' : (Univ.normalize (Div14.padM 37 (QPoly.sub p q))).isEmpty = true := h
  have h0 : Univ.normalize (Div14.padM 37 (QPoly.sub p q)) = [] := List.isEmpty_iff.mp h'
  have e := Univ.eval_normalize v (Div14.padM 37 (QPoly.sub p q))
  rw [h0, QPoly.eval_nil, Div14.eval_padM, QPoly.eval_sub] at e
  exact sub_eq_zero.mp e.symm

theorem getD_of_length_le : ∀ (m : List ℕ) (k : ℕ), m.length ≤ k → m.getD k 0 = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (by simp)
  | _ :: m, k + 1, h => getD_of_length_le m k (by simpa using h)

/-- **Only the slots in `L` matter.** -/
theorem eval_congr_usesOnly {L : List ℕ} {p : QPoly} (hp : usesOnly L p = true)
    {v v' : ℕ → S} (h : ∀ k ∈ L, v k = v' k) : QPoly.eval v p = QPoly.eval v' p := by
  refine Univ.eval_congr p fun t ht k hk => h k ?_
  unfold usesOnly at hp
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq] at hp
  have ht' := hp t ht
  have hlen := ht'.1
  by_cases hk37 : k < 37
  · rcases ht'.2 k (List.mem_range.mpr hk37) with h1 | h1
    · exact h1
    · exact absurd h1 hk
  · exact absurd (getD_of_length_le t.1 k (by omega)) hk

end Coeff

/-- The hypothesis of `Univ.eval_substAll`, from the compiled check. -/
theorem substOK_spec {n : ℕ} {L : List (ℕ × QPoly)} (h : substOK n L = true) :
    ∀ is ∈ L, is.1 < n ∧ ∀ t ∈ is.2, ∀ k < n, t.1.getD k 0 = 0 := by
  unfold substOK at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.mem_range] at h
  exact h

/-! ## Rational zeros and the homogenization modulo `p` -/

theorem hval2_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') :
    ∀ (c : List ℤ) (s t : R), f (hval2 c s t) = hval2 c (f s) (f t)
  | [], _, _ => by simp [hval2]
  | a :: c, s, t => by simp [hval2, hval2_map f c]

/-- **No rational zero.** If the homogenization of `∑ cⱼ xʲ` has no nontrivial zero modulo
`p > 1`, the polynomial has no rational zero. -/
theorem no_rat_root {p : ℕ} (hp : 1 < p) (c : List ℤ)
    (h : ∀ s t : ZMod p, s ≠ 0 ∨ t ≠ 0 → hval2 c s t ≠ 0) (x : ℚ) : pval c x ≠ 0 := by
  intro hx
  have key : ∀ c : List ℤ, hval2 c (x.num : ℚ) (x.den : ℚ) * x.den =
      (x.den : ℚ) ^ c.length * pval c x := by
    intro c
    induction c with
    | nil => simp [hval2, pval]
    | cons a c ih =>
      simp only [hval2, pval, List.length_cons]
      have hx' : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
      calc ((a : ℚ) * (x.den : ℚ) ^ c.length + (x.num : ℚ) * hval2 c (x.num : ℚ) (x.den : ℚ)) *
            x.den
          = (a : ℚ) * (x.den : ℚ) ^ c.length * x.den +
              (x.num : ℚ) * (hval2 c (x.num : ℚ) (x.den : ℚ) * x.den) := by ring
        _ = (a : ℚ) * (x.den : ℚ) ^ c.length * x.den +
              x * x.den * ((x.den : ℚ) ^ c.length * pval c x) := by rw [ih, hx']
        _ = (x.den : ℚ) ^ (c.length + 1) * ((a : ℚ) + x * pval c x) := by ring
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have h1 : hval2 c (x.num : ℚ) (x.den : ℚ) = 0 := by
    have e := key c
    rw [hx, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_right hden
  have h2 : hval2 c x.num (x.den : ℤ) = 0 := by
    have e := hval2_map (Int.castRingHom ℚ) c x.num (x.den : ℤ)
    simp only [eq_intCast, Int.cast_natCast] at e
    rw [h1] at e
    exact_mod_cast e
  have h3 := hval2_map (Int.castRingHom (ZMod p)) c x.num (x.den : ℤ)
  rw [h2, map_zero] at h3
  simp only [eq_intCast] at h3
  refine h (x.num : ZMod p) ((x.den : ℤ) : ZMod p) ?_ h3.symm
  by_contra hb
  push_neg at hb
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at hb
  have hpn : p ∣ x.num.natAbs := Int.natCast_dvd.mp hb.1
  have hpd : p ∣ x.den := Int.natCast_dvd_natCast.mp hb.2
  have := Nat.eq_one_of_dvd_coprimes x.reduced hpn hpd
  omega

/-! ## The rank-one point -/

/-- `A, β, ρ, Z` in the slots `20, 21, 22, 23`, and `l` elsewhere. -/
def vR (A β ρ : ℚ) (l : ℕ → ℚ) (i : ℕ) : ℚ[X] :=
  if i = 20 then C A else if i = 21 then C β else if i = 22 then C ρ else
    if i = 23 then X else C (l i)

/-- The same with `Z = 0`, in `ℚ`. -/
def wR (A β ρ : ℚ) (l : ℕ → ℚ) (i : ℕ) : ℚ :=
  if i = 20 then A else if i = 21 then β else if i = 22 then ρ else if i = 23 then 0 else l i

/-- The coefficients of `L` in the slots `25, 26, …`. -/
def lfun (L : ℚ[X]) (i : ℕ) : ℚ := L.coeff (i - 25)

section Point

variable (A β ρ : ℚ) (l : ℕ → ℚ)

theorem vR_20 : vR A β ρ l 20 = C A := by simp [vR]
theorem vR_21 : vR A β ρ l 21 = C β := by simp [vR]
theorem vR_22 : vR A β ρ l 22 = C ρ := by simp [vR]
theorem vR_23 : vR A β ρ l 23 = X := by simp [vR]
theorem wR_20 : wR A β ρ l 20 = A := by simp [wR]
theorem wR_21 : wR A β ρ l 21 = β := by simp [wR]
theorem wR_22 : wR A β ρ l 22 = ρ := by simp [wR]

theorem vR_ne : ∀ i, i ≠ 23 → vR A β ρ l i = C (wR A β ρ l i) := by
  intro i hi
  unfold vR wR
  split_ifs <;> rfl

theorem vRL_25 (L : ℚ[X]) : vR A β ρ (lfun L) 25 = C (L.coeff 0) := by simp [vR, lfun]
theorem vRL_26 (L : ℚ[X]) : vR A β ρ (lfun L) 26 = C (L.coeff 1) := by simp [vR, lfun]
theorem vRL_27 (L : ℚ[X]) : vR A β ρ (lfun L) 27 = C (L.coeff 2) := by simp [vR, lfun]
theorem vRL_28 (L : ℚ[X]) : vR A β ρ (lfun L) 28 = C (L.coeff 3) := by simp [vR, lfun]

end Point

/-- `N₁(A, β; Z)`. -/
def N1p (A β : ℚ) : ℚ[X] := QPoly.eval (vR A β 0 0) N1q

/-- `N₂(A, β; Z)`. -/
def N2p (A β : ℚ) : ℚ[X] := QPoly.eval (vR A β 0 0) N2q

/-- `H = N₁(A, β; Z) - ρ (A + Z)³`. -/
def Hp (A β ρ : ℚ) : ℚ[X] := N1p A β - C ρ * (C A + X) ^ 3

theorem vR_slots {A β ρ : ℚ} {l : ℕ → ℚ} {k : ℕ} (hk : k ∈ [20, 21, 23]) :
    vR A β ρ l k = vR A β 0 0 k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> simp [vR]

theorem eval_vR_N1q (A β ρ : ℚ) (l : ℕ → ℚ) : QPoly.eval (vR A β ρ l) N1q = N1p A β :=
  eval_congr_usesOnly N1q_uses fun _ hk => vR_slots hk

theorem eval_vR_N2q (A β ρ : ℚ) (l : ℕ → ℚ) : QPoly.eval (vR A β ρ l) N2q = N2p A β :=
  eval_congr_usesOnly N2q_uses fun _ hk => vR_slots hk

theorem eval_vR_Hq (A β ρ : ℚ) (l : ℕ → ℚ) : QPoly.eval (vR A β ρ l) Hq = Hp A β ρ := by
  simp only [Hq, QPoly.eval_sub, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_add, QPoly.eval_var,
    eval_vR_N1q, vR_20, vR_22, vR_23, Hp]

theorem eval_vR_Hq2 (A β ρ : ℚ) (l : ℕ → ℚ) : QPoly.eval (vR A β ρ l) Hq2 = Hp A β (1 / 24) := by
  simp only [Hq2, QPoly.eval_sub, QPoly.eval_smul, QPoly.eval_pow, QPoly.eval_add, QPoly.eval_var,
    eval_vR_N1q, vR_20, vR_23, Hp, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]

/-! ## The coefficients of `H` -/

theorem Hp_coeff (A β ρ : ℚ) (k : ℕ) :
    (Hp A β ρ).coeff k = QPoly.eval (wR A β ρ 0) (Univ.groupAt 23 k Hq) := by
  rw [← eval_vR_Hq A β ρ 0]
  exact coeff_eval (v := vR A β ρ 0) (w := wR A β ρ 0) (z := 23) (vR_23 A β ρ 0) (vR_ne A β ρ 0)
    Hq k

theorem Hp_coeff3 (A β ρ : ℚ) : (Hp A β ρ).coeff 3 = 1 / 24 - ρ := by
  rw [Hp_coeff, eval_eq_of_eqOK Hq3_ok (wR A β ρ 0), QPoly.eval_sub, QPoly.eval_const,
      QPoly.eval_var,
    Algebra.algebraMap_self_apply, wR_22]

theorem Hp_coeff2 (A β ρ : ℚ) : (Hp A β ρ).coeff 2 =
    (3 * A ^ 2 + 12 * A * β - 3 * A + 12 * β ^ 2 - 12 * β + 2) / 24 - 3 * A * ρ := by
  rw [Hp_coeff, eval_eq_of_eqOK Hq2c_ok (wR A β ρ 0)]
  simp only [h2q, QPoly.eval_sub, QPoly.eval_smul, QPoly.eval_add, QPoly.eval_pow,
    QPoly.eval_mul, QPoly.eval_var, QPoly.eval_const, Algebra.algebraMap_self_apply, wR_20, wR_21,
    wR_22]
  ring

theorem Hp_natDegree_le (A β ρ : ℚ) : (Hp A β ρ).natDegree ≤ 3 := by
  rw [← eval_vR_Hq A β ρ 0]
  exact (natDegree_eval_le (v := vR A β ρ 0) (w := wR A β ρ 0) (z := 23) (vR_23 A β ρ 0)
    (vR_ne A β ρ 0) Hq).trans Hq_deg

theorem N2p_natDegree_le (A β : ℚ) : (N2p A β).natDegree ≤ 5 := by
  rw [← eval_vR_N2q A β 0 0]
  exact (natDegree_eval_le (v := vR A β 0 0) (w := wR A β 0 0) (z := 23) (vR_23 A β 0 0)
    (vR_ne A β 0 0) N2q).trans N2q_deg

/-- `6t² - 6t + 1` (that is, `B₂(t)`) has no rational zero. -/
theorem h2_ne_zero (A β : ℚ) :
    (3 * A ^ 2 + 12 * A * β - 3 * A + 12 * β ^ 2 - 12 * β + 2) / 24 - 3 * A * (1 / 24) ≠ 0 := by
  intro h
  apply no_rat_root (by norm_num) [1, -6, 6] b2_mod5 (β + A / 2)
  simp only [pval]
  push_cast
  linear_combination 12 * h

/-- `H ≠ 0`. -/
theorem Hp_ne_zero (A β ρ : ℚ) : Hp A β ρ ≠ 0 := by
  intro h
  by_cases hρ : ρ = 1 / 24
  · have e := Hp_coeff2 A β ρ
    rw [h, coeff_zero, hρ] at e
    exact h2_ne_zero A β e.symm
  · have e := Hp_coeff3 A β ρ
    rw [h, coeff_zero] at e
    exact hρ (by linarith)

/-! ## Lemma 4.12 -/

theorem eval_Lq3 (A β ρ : ℚ) {L : ℚ[X]} (hL : L.natDegree ≤ 2) :
    QPoly.eval (vR A β ρ (lfun L)) Lq3 = L := by
  have e : L = C (L.coeff 0) + C (L.coeff 1) * X + C (L.coeff 2) * X ^ 2 := by
    conv_lhs => rw [L.as_sum_range' 3 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      ← C_mul_X_pow_eq_monomial, pow_zero, mul_one, pow_one]
  conv_rhs => rw [e]
  simp only [Lq3, QPoly.eval_add, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_var, vR_23, vRL_25,
    vRL_26, vRL_27]
  ring

theorem eval_Lq4 (A β ρ : ℚ) {L : ℚ[X]} (hL : L.natDegree ≤ 3) :
    QPoly.eval (vR A β ρ (lfun L)) Lq4 = L := by
  have e : L = C (L.coeff 0) + C (L.coeff 1) * X + C (L.coeff 2) * X ^ 2 +
      C (L.coeff 3) * X ^ 3 := by
    conv_lhs => rw [L.as_sum_range' 4 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      ← C_mul_X_pow_eq_monomial, pow_zero, mul_one, pow_one]
  conv_rhs => rw [e]
  simp only [Lq4, Lq3, QPoly.eval_add, QPoly.eval_mul, QPoly.eval_pow, QPoly.eval_var, vR_23,
    vRL_25, vRL_26, vRL_27, vRL_28]
  ring

theorem eval_sumMul_zero {v : ℕ → ℚ} : ∀ (Ms es : List QPoly),
    (∀ e ∈ es, QPoly.eval v e = 0) → QPoly.eval v (sumMul Ms es) = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | M :: Ms, e :: es, h => by
    show QPoly.eval v (QPoly.add (QPoly.mul M e) (sumMul Ms es)) = 0
    rw [QPoly.eval_add, QPoly.eval_mul, h e (by simp), mul_zero, zero_add]
    exact eval_sumMul_zero Ms es fun e' he' => h e' (by simp [he'])

theorem eval_AAq (v : ℕ → ℚ) (k : ℕ) : QPoly.eval v (AAq k) = (v 20 * (v 20 - 1)) ^ k := by
  simp only [AAq, QPoly.eval_pow, QPoly.eval_mul, QPoly.eval_sub, QPoly.eval_var,
    QPoly.eval_const, map_one]

/-- A certificate of Lemma 4.12, evaluated where the coefficients of `N₂ - H L` vanish. -/
theorem cert_zero {Ms : List String} {eqs : ℕ → QPoly} {k : ℕ} {P : String}
    (hc : certOK Ms eqs k P = true) {v : ℕ → ℚ} (he : ∀ j, QPoly.eval v (eqs j) = 0)
    (hA : v 20 * (v 20 - 1) ≠ 0) : QPoly.eval v (pq P) = 0 := by
  have e := eval_eq_of_eqOK (p := sumMul (Ms.map pq) ((List.range 6).map eqs))
    (q := QPoly.mul (AAq k) (pq P)) hc v
  rw [eval_sumMul_zero (Ms.map pq) ((List.range 6).map eqs) (fun e' he' => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp he'
      exact he j), QPoly.eval_mul, eval_AAq] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ hA)

theorem eval_listPoly (v : ℕ → ℚ) : ∀ u : List ℤ, QPoly.eval v (listPoly u) = pval u (v 20)
  | [] => rfl
  | a :: u => by
    simp only [listPoly, pval, QPoly.eval_add, QPoly.eval_mul, QPoly.eval_const, QPoly.eval_var,
      eval_listPoly v u, Algebra.algebraMap_self_apply]

theorem bez_zero {s t P4 P5 : String} {u : List ℤ} (hb : bezOK s t P4 P5 u = true)
    {v : ℕ → ℚ} (h4 : QPoly.eval v (pq P4) = 0) (h5 : QPoly.eval v (pq P5) = 0) :
    pval u (v 20) = 0 := by
  have e := eval_eq_of_eqOK (p := QPoly.add (QPoly.mul (pq s) (pq P4)) (QPoly.mul (pq t) (pq P5)))
    (q := listPoly u) hb v
  simp only [QPoly.eval_add, QPoly.eval_mul, h4, h5, mul_zero, add_zero, eval_listPoly] at e
  exact e.symm

/-- **Lemma 4.12 (rank-one edge divisibility).** For `A > 0`, `N₁ - ρ (A + Z)³ ∣ N₂` only if
`A = 1`. -/
theorem edgediv {A β ρ : ℚ} (hA : 0 < A) (hdvd : Hp A β ρ ∣ N2p A β) : A = 1 := by
  by_contra hA1
  have hAA : A * (A - 1) ≠ 0 := mul_ne_zero hA.ne' (sub_ne_zero.mpr hA1)
  obtain ⟨L, hL⟩ := hdvd
  have hH0 := Hp_ne_zero A β ρ
  by_cases hρ : ρ = 1 / 24
  · subst hρ
    have hc3 : (Hp A β (1 / 24)).coeff 3 = 0 := by rw [Hp_coeff3]; norm_num
    have hc2 : (Hp A β (1 / 24)).coeff 2 ≠ 0 := by rw [Hp_coeff2]; exact h2_ne_zero A β
    have hle : (Hp A β (1 / 24)).natDegree ≤ 2 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rcases Nat.lt_or_ge N 4 with h4 | h4
      · rw [show N = 3 by omega, hc3]
      · exact coeff_eq_zero_of_natDegree_lt ((Hp_natDegree_le A β _).trans_lt (by omega))
    have hdeg : (Hp A β (1 / 24)).natDegree = 2 := natDegree_eq_of_le_of_coeff_ne_zero hle hc2
    have hLdeg : L.natDegree ≤ 3 := by
      by_cases hL0 : L = 0
      · simp [hL0]
      · have h1 := congrArg natDegree hL
        rw [natDegree_mul hH0 hL0, hdeg] at h1
        have h5 := N2p_natDegree_le A β
        omega
    have hP : QPoly.eval (vR A β (1 / 24) (lfun L)) (QPoly.sub N2q (QPoly.mul Hq2 Lq4)) = 0 := by
      rw [QPoly.eval_sub, QPoly.eval_mul, eval_vR_N2q, eval_vR_Hq2, eval_Lq4 A β _ hLdeg, hL,
        sub_self]
    have heq : ∀ k, QPoly.eval (wR A β (1 / 24) (lfun L)) (eqQ k) = 0 := by
      intro k
      rw [eqQ, ← coeff_eval (v := vR A β (1 / 24) (lfun L)) (w := wR A β (1 / 24) (lfun L))
        (z := 23) (vR_23 A β (1 / 24) (lfun L)) (vR_ne A β (1 / 24) (lfun L)), hP, coeff_zero]
    have h20 := wR_20 A β (1 / 24) (lfun L)
    have h4 := cert_zero certQ4_ok heq (by rw [h20]; exact hAA)
    have h5 := cert_zero certQ5_ok heq (by rw [h20]; exact hAA)
    have hu := bez_zero bezQ_ok h4 h5
    rw [h20] at hu
    exact no_rat_root (by norm_num) quadU quadU_mod5 A hu
  · have hdeg : (Hp A β ρ).natDegree = 3 := by
      refine natDegree_eq_of_le_of_coeff_ne_zero (Hp_natDegree_le A β ρ) ?_
      rw [Hp_coeff3]
      intro h
      exact hρ (by linarith)
    have hLdeg : L.natDegree ≤ 2 := by
      by_cases hL0 : L = 0
      · simp [hL0]
      · have h1 := congrArg natDegree hL
        rw [natDegree_mul hH0 hL0, hdeg] at h1
        have h5 := N2p_natDegree_le A β
        omega
    have hP : QPoly.eval (vR A β ρ (lfun L)) (QPoly.sub N2q (QPoly.mul Hq Lq3)) = 0 := by
      rw [QPoly.eval_sub, QPoly.eval_mul, eval_vR_N2q, eval_vR_Hq, eval_Lq3 A β ρ hLdeg, hL,
        sub_self]
    have heq : ∀ k, QPoly.eval (wR A β ρ (lfun L)) (eqG k) = 0 := by
      intro k
      rw [eqG, ← coeff_eval (v := vR A β ρ (lfun L)) (w := wR A β ρ (lfun L)) (z := 23)
        (vR_23 A β ρ (lfun L)) (vR_ne A β ρ (lfun L)), hP, coeff_zero]
    have h20 := wR_20 A β ρ (lfun L)
    have h4 := cert_zero certG4_ok heq (by rw [h20]; exact hAA)
    have h5 := cert_zero certG5_ok heq (by rw [h20]; exact hAA)
    have hu := bez_zero bezG_ok h4 h5
    rw [h20] at hu
    exact no_rat_root (by norm_num) genU genU_mod5 A hu

/-! ## `H`, `N₂` and their homogenizations at points given slot by slot -/

theorem eval_Hq_of {A β ρ : ℚ} {v : ℕ → ℚ[X]} (h20 : v 20 = C A) (h21 : v 21 = C β)
    (h22 : v 22 = C ρ) (h23 : v 23 = X) : QPoly.eval v Hq = Hp A β ρ := by
  rw [← eval_vR_Hq A β ρ 0]
  refine eval_congr_usesOnly Hq_uses fun k hk => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [h20, vR_20]
  · rw [h21, vR_21]
  · rw [h22, vR_22]
  · rw [h23, vR_23]

theorem eval_N2q_of {A β : ℚ} {v : ℕ → ℚ[X]} (h20 : v 20 = C A) (h21 : v 21 = C β)
    (h23 : v 23 = X) : QPoly.eval v N2q = N2p A β := by
  rw [← eval_vR_N2q A β 0 0]
  refine eval_congr_usesOnly N2q_uses fun k hk => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · rw [h20, vR_20]
  · rw [h21, vR_21]
  · rw [h23, vR_23]

/-- `δ⁴ N₁(A, β; Z) - ρ δ (Aδ + δZ)³ = δ⁴ H`, from the compiled homogenization. -/
theorem eval_Hhq_of {A β ρ δ : ℚ} {v : ℕ → ℚ[X]} (h10 : v 10 = C (A * δ))
    (h11 : v 11 = C (β * δ)) (h12 : v 12 = C (ρ * δ)) (h23 : v 23 = X) (h24 : v 24 = C δ) :
    QPoly.eval v Hhq = C (δ ^ 4) * Hp A β ρ := by
  set u : ℕ → ℚ[X] := Function.update (vR A β ρ 0) 24 (C δ) with hu
  have e2 := eval_eq_of_eqOK homH_ok u
  rw [Univ.eval_substAll _ _ _ (substOK_spec homLr_ok), QPoly.eval_mul, QPoly.eval_pow,
    QPoly.eval_var] at e2
  have e3 : QPoly.eval u Hq = Hp A β ρ :=
    eval_Hq_of (by simp [hu, vR]) (by simp [hu, vR])
      (by simp [hu, vR]) (by simp [hu, vR])
  have e4 : QPoly.eval v Hhq = QPoly.eval (Univ.applyAll u homLr) Hhq := by
    refine eval_congr_usesOnly Hhq_uses fun k hk => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      simp [Univ.applyAll, homLr, QPoly.eval_mul, QPoly.eval_var, hu, vR,
          h10, h11, h12, h23, h24]
  rw [e4, e2, e3]
  simp [hu]

/-- `δ⁶ N₂(A, β; Z)`, from the compiled homogenization. -/
theorem eval_N2hq_of {A β δ : ℚ} {v : ℕ → ℚ[X]} (h10 : v 10 = C (A * δ))
    (h11 : v 11 = C (β * δ)) (h23 : v 23 = X) (h24 : v 24 = C δ) :
    QPoly.eval v N2hq = C (δ ^ 6) * N2p A β := by
  set u : ℕ → ℚ[X] := Function.update (vR A β 0 0) 24 (C δ) with hu
  have e2 := eval_eq_of_eqOK homN2_ok u
  rw [Univ.eval_substAll _ _ _ (substOK_spec homL_ok), QPoly.eval_mul, QPoly.eval_pow,
    QPoly.eval_var] at e2
  have e3 : QPoly.eval u N2q = N2p A β :=
    eval_N2q_of (by simp [hu, vR]) (by simp [hu, vR])
      (by simp [hu, vR])
  have e4 : QPoly.eval v N2hq = QPoly.eval (Univ.applyAll u homL) N2hq := by
    refine eval_congr_usesOnly N2hq_uses fun k hk => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;>
      simp [Univ.applyAll, homL, QPoly.eval_mul, QPoly.eval_var, hu, vR,
          h10, h11, h23, h24]
  rw [e4, e2, e3]
  simp [hu]

end NahmDR.D24
