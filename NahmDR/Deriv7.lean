import NahmDR.Top5

/-!
# A checker for residue derivations

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Sections 22.4 and
22.5: the leading and the normal census are finite calculations in `𝔽₇[X, Y]` (gcds, saturation
by explicitly stated nonzero factors). This file gives a small format in which such a calculation
can be written down and checked, with one soundness theorem for all of them.

Fix an integral point `w` of `ℂ₇` (`‖w i‖ ≤ 1`) and a number `n` of variables (the length of
the monomials; the census uses `n = 2`). A *derivation* starts from a list `S` of
polynomials that are small at `w` (`‖s(w)‖ < 1`) and a list `U` of polynomials that are units at
`w` (`‖u(w)‖ = 1`), and proceeds by steps of two kinds. With `gᵢ, q, r` polynomials with
`7`-integral coefficients, `c` a number prime to `7` and `eᵢ, m` exponents:

* a *small step* checks `∑ gᵢ sᵢ ≡ c ∏ uᵢ^{eᵢ} · r^m (mod 7)` with `m ≥ 1`, and adds `r` to `S`;
* a *unit step* checks `∑ gᵢ sᵢ ≡ q r - c ∏ uᵢ^{eᵢ} (mod 7)`, and adds `r` to `U`.

Both are sound: in the first case `‖r(w)‖^m < 1`; in the second `‖q(w) r(w)‖ = 1` with both
factors at most `1`. `run` checks a derivation and returns the final lists; `run_sound` says that
the final lists are again small, respectively units, at `w`. A derivation that puts the constant
`1` into `S` shows that there is no such point (`run_empty`); one that puts `xᵢ - x₀` into `S`
shows `wᵢ ≡ x₀` (`run_point`).

Only `run` is trusted. How a derivation was found does not matter.
-/

noncomputable section

set_option linter.unusedSectionVars false

open NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.Ncap NahmDR.Calc NahmDR.QPoly
  NahmDR.Univ NahmDR.Chart1

namespace NahmDR.Deriv7

/-- The coefficients are `7`-integral. -/
def intOK (p : QPoly) : Bool := p.all fun t => decide (¬ 7 ∣ t.2.den)

/-- A coefficient that is `7`-integral and divisible by `7`. -/
def small7 (t : Mon × ℚ) : Bool := decide (¬ 7 ∣ t.2.den) && decide ((7 : ℤ) ∣ t.2.num)

/-- All coefficients are divisible by `7`: the polynomial is `0` modulo `7`. -/
def smallOK (p : QPoly) : Bool := p.all small7

/-- `∑ gᵢ sᵢ` (over the common length). -/
def comb : List QPoly → List QPoly → QPoly
  | g :: gs, s :: ss => add (mul g s) (comb gs ss)
  | _, _ => []

/-- `∏ uᵢ^{eᵢ}` (over the common length), in `n` variables. -/
def prodU (n : ℕ) : List QPoly → List ℕ → QPoly
  | u :: us, k :: ks => mul (pow n u k) (prodU n us ks)
  | _, _ => const n 1

/-- `xᵢ - x₀`, in `n` variables. -/
def linVar (n i x0 : ℕ) : QPoly := sub (var n i) (const n (x0 : ℚ))

/-- One step of a derivation. -/
structure Step where
  /-- a unit step (`true`) or a small step (`false`) -/
  isUnit : Bool
  /-- the cofactors of the small list -/
  gs : List QPoly
  /-- a constant prime to `7` -/
  c : ℕ
  /-- the exponents of the unit list -/
  es : List ℕ
  /-- the multiplier of a unit step -/
  q : QPoly
  /-- the new small polynomial, or the new unit -/
  r : QPoly
  /-- the exponent of `r` in a small step -/
  m : ℕ

/-- The check of one step against the current lists (`n` is the number of variables). -/
def stepOK (n : ℕ) (S U : List QPoly) (st : Step) : Bool :=
  decide (¬ 7 ∣ st.c) && st.gs.all intOK &&
    (if st.isUnit then
      intOK st.q && intOK st.r &&
        smallOK (normalize (sub (comb st.gs S)
          (sub (mul st.q st.r) (smul (st.c : ℚ) (prodU n U st.es)))))
    else
      decide (1 ≤ st.m) &&
        smallOK (normalize (sub (comb st.gs S)
          (smul (st.c : ℚ) (mul (prodU n U st.es) (pow n st.r st.m))))))

/-- Check a derivation; the result is the final pair of lists. -/
def run (n : ℕ) : List Step → List QPoly → List QPoly → Option (List QPoly × List QPoly)
  | [], S, U => some (S, U)
  | st :: sts, S, U =>
    if stepOK n S U st then
      (if st.isUnit then run n sts S (U ++ [st.r]) else run n sts (S ++ [st.r]) U)
    else none

/-! ## Values at an integral point -/

section Point

variable {w : ℕ → C7}

theorem norm_eval_int (hw : ∀ i, ‖w i‖ ≤ 1) (p : QPoly) (hp : intOK p = true) :
    ‖eval w p‖ ≤ 1 := by
  refine Top5.norm_eval_le_of_terms (M := 1) zero_le_one p fun t ht => ?_
  have h1 : decide (¬ 7 ∣ t.2.den) = true := List.all_eq_true.mp hp t ht
  have hc := UTop.norm_coeff_le (of_decide_eq_true h1)
  have hm : ‖evalMon w t.1‖ ≤ 1 := norm_evalMonAux_le_one hw t.1 0
  calc ‖algebraMap ℚ C7 t.2‖ * ‖evalMon w t.1‖ ≤ 1 * 1 :=
        mul_le_mul hc hm (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_eval_small (hw : ∀ i, ‖w i‖ ≤ 1) (p : QPoly) (hp : smallOK p = true) :
    ‖eval w p‖ < 1 := by
  have h7 : (7 : ℝ)⁻¹ < 1 := by norm_num
  have h70 : (0 : ℝ) ≤ 7⁻¹ := by norm_num
  refine lt_of_le_of_lt (Top5.norm_eval_le_of_terms (M := 7⁻¹) h70 p fun t ht => ?_) h7
  have h1 : (decide (¬ 7 ∣ t.2.den) && decide ((7 : ℤ) ∣ t.2.num)) = true :=
    List.all_eq_true.mp hp t ht
  rw [Bool.and_eq_true] at h1
  have hc := norm_coeff_le_seventh (of_decide_eq_true h1.1) (of_decide_eq_true h1.2)
  have hm : ‖evalMon w t.1‖ ≤ 1 := norm_evalMonAux_le_one hw t.1 0
  calc ‖algebraMap ℚ C7 t.2‖ * ‖evalMon w t.1‖ ≤ 7⁻¹ * 1 :=
        mul_le_mul hc hm (norm_nonneg _) h70
    _ = 7⁻¹ := mul_one _

theorem comb_cons (g s : QPoly) (gs ss : List QPoly) :
    comb (g :: gs) (s :: ss) = add (mul g s) (comb gs ss) := rfl

theorem comb_nil_left (S : List QPoly) : comb [] S = [] := rfl

theorem comb_nil_right (g : QPoly) (gs : List QPoly) : comb (g :: gs) [] = [] := rfl

theorem norm_eval_comb_lt (hw : ∀ i, ‖w i‖ ≤ 1) :
    ∀ (gs S : List QPoly), (∀ g ∈ gs, intOK g = true) → (∀ s ∈ S, ‖eval w s‖ < 1) →
      ‖eval w (comb gs S)‖ < 1
  | [], S, _, _ => by
    rw [comb_nil_left, eval_nil, norm_zero]
    exact zero_lt_one
  | g :: gs, [], _, _ => by
    rw [comb_nil_right, eval_nil, norm_zero]
    exact zero_lt_one
  | g :: gs, s :: ss, hg, hs => by
    rw [comb_cons, eval_add, eval_mul]
    refine ultra_add_lt ?_ (norm_eval_comb_lt hw gs ss
      (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (fun x hx => hs x (List.mem_cons_of_mem _ hx)))
    have h1 := norm_eval_int hw g (hg g (by simp))
    have h2 := hs s (by simp)
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) h2

theorem prodU_cons (n : ℕ) (u : QPoly) (us : List QPoly) (k : ℕ) (ks : List ℕ) :
    prodU n (u :: us) (k :: ks) = mul (pow n u k) (prodU n us ks) := rfl

theorem prodU_nil_left (n : ℕ) (ks : List ℕ) : prodU n [] ks = const n 1 := rfl

theorem prodU_nil_right (n : ℕ) (u : QPoly) (us : List QPoly) :
    prodU n (u :: us) [] = const n 1 := rfl

theorem norm_eval_one (n : ℕ) : ‖eval w (const n 1)‖ = 1 := by
  rw [eval_const, map_one, norm_one]

theorem norm_eval_prodU (n : ℕ) :
    ∀ (U : List QPoly) (es : List ℕ), (∀ u ∈ U, ‖eval w u‖ = 1) → ‖eval w (prodU n U es)‖ = 1
  | [], ks, _ => by
    rw [prodU_nil_left]
    exact norm_eval_one n
  | u :: us, [], _ => by
    rw [prodU_nil_right]
    exact norm_eval_one n
  | u :: us, k :: ks, h => by
    rw [prodU_cons, eval_mul, eval_pow, norm_mul, norm_pow, h u (by simp), one_pow, one_mul]
    exact norm_eval_prodU n us ks fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem norm_natC {c : ℕ} (hc : ¬ 7 ∣ c) : ‖algebraMap ℚ C7 (c : ℚ)‖ = 1 := by
  rw [algebraMap_F, Rat.cast_natCast]
  exact C7.norm_natCast_eq_one ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hc)

/-- If `x` and `x - y` are small, so is `y`. -/
theorem small_of_sub {x y : C7} (hx : ‖x‖ < 1) (hxy : ‖x - y‖ < 1) : ‖y‖ < 1 := by
  have e : y = x + -(x - y) := by ring
  rw [e]
  refine ultra_add_lt hx ?_
  rw [norm_neg]
  exact hxy

/-- **One step is sound.** -/
theorem step_sound (n : ℕ) (hw : ∀ i, ‖w i‖ ≤ 1) {S U : List QPoly} {st : Step}
    (hS : ∀ s ∈ S, ‖eval w s‖ < 1) (hU : ∀ u ∈ U, ‖eval w u‖ = 1)
    (h : stepOK n S U st = true) :
    if st.isUnit = true then ‖eval w st.r‖ = 1 else ‖eval w st.r‖ < 1 := by
  unfold stepOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hc, hgs⟩, hrest⟩ := h
  have hgs' : ∀ g ∈ st.gs, intOK g = true := List.all_eq_true.mp hgs
  have hcomb := norm_eval_comb_lt hw st.gs S hgs' hS
  have hcn := norm_natC (of_decide_eq_true hc)
  have hPU := norm_eval_prodU n U st.es hU
  by_cases hu : st.isUnit = true
  · rw [if_pos hu] at hrest ⊢
    rw [Bool.and_eq_true, Bool.and_eq_true] at hrest
    obtain ⟨⟨hq, hr⟩, hsm⟩ := hrest
    have hsmall := norm_eval_small hw _ hsm
    rw [eval_normalize, eval_sub, eval_sub, eval_mul, eval_smul] at hsmall
    have h1 := small_of_sub hcomb hsmall
    have hq1 := norm_eval_int hw st.q hq
    have hr1 := norm_eval_int hw st.r hr
    have hcu : ‖algebraMap ℚ C7 (st.c : ℚ) * eval w (prodU n U st.es)‖ = 1 := by
      rw [norm_mul, hcn, hPU, one_mul]
    have hqr : ‖eval w st.q * eval w st.r‖ = 1 := by
      have e : eval w st.q * eval w st.r =
          algebraMap ℚ C7 (st.c : ℚ) * eval w (prodU n U st.es) +
            (eval w st.q * eval w st.r - algebraMap ℚ C7 (st.c : ℚ) * eval w (prodU n U st.es)) := by
        ring
      have hlt : ‖eval w st.q * eval w st.r -
          algebraMap ℚ C7 (st.c : ℚ) * eval w (prodU n U st.es)‖ <
          ‖algebraMap ℚ C7 (st.c : ℚ) * eval w (prodU n U st.es)‖ := by
        rw [hcu]
        exact h1
      rw [e, ultra_norm_add_of_lt hlt, hcu]
    rw [norm_mul] at hqr
    refine le_antisymm hr1 ?_
    calc (1 : ℝ) = ‖eval w st.q‖ * ‖eval w st.r‖ := hqr.symm
      _ ≤ 1 * ‖eval w st.r‖ := mul_le_mul_of_nonneg_right hq1 (norm_nonneg _)
      _ = ‖eval w st.r‖ := one_mul _
  · rw [if_neg hu] at hrest ⊢
    rw [Bool.and_eq_true] at hrest
    obtain ⟨-, hsm⟩ := hrest
    have hsmall := norm_eval_small hw _ hsm
    rw [eval_normalize, eval_sub, eval_smul, eval_mul, eval_pow] at hsmall
    have h1 := small_of_sub hcomb hsmall
    rw [norm_mul, norm_mul, hcn, hPU, one_mul, one_mul, norm_pow] at h1
    by_contra hge
    have hge' : 1 ≤ ‖eval w st.r‖ := not_lt.mp hge
    exact absurd h1 (not_lt.mpr (one_le_pow₀ hge'))

/-- **A checked derivation is sound**: the final lists are small, respectively units, at `w`. -/
theorem run_sound (n : ℕ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ∀ (steps : List Step) (S U S' U' : List QPoly), run n steps S U = some (S', U') →
      (∀ s ∈ S, ‖eval w s‖ < 1) → (∀ u ∈ U, ‖eval w u‖ = 1) →
      (∀ s ∈ S', ‖eval w s‖ < 1) ∧ (∀ u ∈ U', ‖eval w u‖ = 1)
  | [], S, U, S', U', h, hS, hU => by
    have e : run n [] S U = some (S, U) := rfl
    rw [e] at h
    cases h
    exact ⟨hS, hU⟩
  | st :: sts, S, U, S', U', h, hS, hU => by
    have e : run n (st :: sts) S U =
        if stepOK n S U st = true then
          (if st.isUnit = true then run n sts S (U ++ [st.r]) else run n sts (S ++ [st.r]) U)
        else none := rfl
    rw [e] at h
    by_cases hok : stepOK n S U st = true
    · rw [if_pos hok] at h
      have hs := step_sound n hw hS hU hok
      by_cases hu : st.isUnit = true
      · rw [if_pos hu] at h hs
        refine run_sound n hw sts S (U ++ [st.r]) S' U' h hS fun u hu' => ?_
        rcases List.mem_append.mp hu' with h1 | h1
        · exact hU u h1
        · rw [List.mem_singleton.mp h1]
          exact hs
      · rw [if_neg hu] at h hs
        refine run_sound n hw sts (S ++ [st.r]) U S' U' h (fun s hs' => ?_) hU
        rcases List.mem_append.mp hs' with h1 | h1
        · exact hS s h1
        · rw [List.mem_singleton.mp h1]
          exact hs
    · rw [if_neg hok] at h
      cases h

/-- A derivation of the constant `1`: there is no such point. -/
theorem run_empty {n : ℕ} (hw : ∀ i, ‖w i‖ ≤ 1) {steps : List Step} {S U S' U' : List QPoly}
    (h : run n steps S U = some (S', U')) (hS : ∀ s ∈ S, ‖eval w s‖ < 1)
    (hU : ∀ u ∈ U, ‖eval w u‖ = 1) (h1 : const n 1 ∈ S') : False := by
  have hs := (run_sound n hw steps S U S' U' h hS hU).1 _ h1
  rw [norm_eval_one] at hs
  exact lt_irrefl 1 hs

theorem eval_linVar (n i x0 : ℕ) : eval w (linVar n i x0) = w i - (x0 : C7) := by
  rw [linVar, eval_sub, eval_var, eval_const, algebraMap_F, Rat.cast_natCast]

/-- A derivation of `xᵢ - x₀`: the coordinate `wᵢ` is congruent to `x₀`. -/
theorem run_point {n : ℕ} (hw : ∀ i, ‖w i‖ ≤ 1) {steps : List Step} {S U S' U' : List QPoly}
    (h : run n steps S U = some (S', U')) (hS : ∀ s ∈ S, ‖eval w s‖ < 1)
    (hU : ∀ u ∈ U, ‖eval w u‖ = 1) {i x0 : ℕ} (h1 : linVar n i x0 ∈ S') :
    ‖w i - (x0 : C7)‖ < 1 := by
  have hs := (run_sound n hw steps S U S' U' h hS hU).1 _ h1
  rwa [eval_linVar] at hs

end Point

end NahmDR.Deriv7
