import NahmDR.Curve14
import NahmDR.QPolyEval

/-!
# Reduction modulo `7ᵏ` and truncated series (Section 14, the single-point test)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
The single-point test needs the first coefficients of series along the Nahm curve modulo `49`
(and products modulo `343`). They are computed by the census in `ZMod (7ᵏ)`; this file transports
the computation to `O7`.

* `Rk k = O7 ⧸ ballIdeal k`, `πk`, `πk_eq`: equality in `Rk k` is congruence to radius `7⁻ᵏ`.
* `ιk : ZMod (7ᵏ) →+* Rk k` (through `ZMod.val`), `ιk_intCast`, `ιk_natCast`.
* `qmod`, `qO`, `πk_qO`: residues of `7`-integral rationals.
* `evalQZ`, `evalO`, `coe_evalO`, `πk_evalO`: a `QPoly` with `7`-integral coefficients at points of
  `O7`, and its residue computed in `ZMod (7ᵏ)`.
* truncated series as lists (`lmul`, `ladd`, `lsub`, `lC`, `lX`, `lpow`, `invList`/`linv`) and the
  relation `Rep` ("the list represents the first `N` coefficients modulo `7ᵏ`"), with the lemmas
  `Rep_mul`, `Rep_add`, `Rep_sub`, `Rep_C`, `Rep_X`, `Rep_pow`, `Rep_inv`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open PowerSeries NahmDR.Strassmann NahmDR.Branch7 NahmDR.Gauss7 NahmDR.FlatExtra

namespace NahmDR.Mod14

/-! ## Reduction modulo `7ᵏ` -/

/-- `O7` modulo the closed ball of radius `7⁻ᵏ`. -/
abbrev Rk (k : ℕ) : Type := O7 ⧸ ballIdeal k

/-- The quotient ring structure (a shortcut for the instance search, as in `GaussN7`). -/
noncomputable instance instCommRingRk (k : ℕ) : CommRing (Rk k) :=
  Ideal.Quotient.commRing (ballIdeal k)

/-- The reduction map. -/
def πk (k : ℕ) : O7 →+* Rk k := Ideal.Quotient.mk (ballIdeal k)

theorem πk_eq_zero {k : ℕ} {x : O7} : πk k x = 0 ↔ ‖(x : C7)‖ ≤ 7⁻¹ ^ k := by
  rw [πk, Ideal.Quotient.eq_zero_iff_mem, mem_ballIdeal, one_div]

theorem πk_eq {k : ℕ} {x y : O7} : πk k x = πk k y ↔ ‖(x : C7) - (y : C7)‖ ≤ 7⁻¹ ^ k := by
  rw [← sub_eq_zero, ← map_sub, πk_eq_zero, AddSubgroupClass.coe_sub]

theorem seven_pow_zero (k : ℕ) : πk k ((7 ^ k : ℕ) : O7) = 0 := by
  rw [πk_eq_zero]
  have e : (((7 ^ k : ℕ) : O7) : C7) = (7 : C7) ^ k := by
    rw [show (((7 ^ k : ℕ) : O7) : C7) = ((7 ^ k : ℕ) : C7) from rfl, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [e, norm_pow, C7.norm_seven]

theorem seven_pow_zero' (k : ℕ) : ((7 ^ k : ℕ) : Rk k) = 0 := by
  rw [← map_natCast (πk k)]
  exact seven_pow_zero k

theorem natCast_mod (k n : ℕ) : ((n % 7 ^ k : ℕ) : Rk k) = (n : Rk k) := by
  conv_rhs => rw [← Nat.mod_add_div n (7 ^ k)]
  rw [Nat.cast_add, Nat.cast_mul, seven_pow_zero' k, zero_mul, add_zero]

instance (k : ℕ) : NeZero (7 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩

/-- `ℤ/7ᵏ → Rk k` (through `ZMod.val`; `7ᵏ = 0` in `Rk k`). -/
def ιk (k : ℕ) : ZMod (7 ^ k) →+* Rk k where
  toFun x := ((x.val : ℕ) : Rk k)
  map_one' := by
    show (((1 : ZMod (7 ^ k)).val : ℕ) : Rk k) = 1
    rw [show (1 : ZMod (7 ^ k)) = ((1 : ℕ) : ZMod (7 ^ k)) from Nat.cast_one.symm,
      ZMod.val_natCast, natCast_mod, Nat.cast_one]
  map_mul' x y := by
    show (((x * y).val : ℕ) : Rk k) = ((x.val : ℕ) : Rk k) * ((y.val : ℕ) : Rk k)
    rw [ZMod.val_mul, natCast_mod, Nat.cast_mul]
  map_zero' := by
    show (((0 : ZMod (7 ^ k)).val : ℕ) : Rk k) = 0
    rw [ZMod.val_zero, Nat.cast_zero]
  map_add' x y := by
    show (((x + y).val : ℕ) : Rk k) = ((x.val : ℕ) : Rk k) + ((y.val : ℕ) : Rk k)
    rw [ZMod.val_add, natCast_mod, Nat.cast_add]

theorem ιk_intCast (k : ℕ) (n : ℤ) : ιk k (n : ZMod (7 ^ k)) = πk k (n : O7) := by
  rw [map_intCast, map_intCast]

theorem ιk_natCast (k : ℕ) (n : ℕ) : ιk k (n : ZMod (7 ^ k)) = πk k (n : O7) := by
  rw [map_natCast, map_natCast]

/-! ## `7`-integral rationals -/

/-- The residue of a rational modulo `7ᵏ` (meaningful when `7 ∤ den`). -/
def qmod (k : ℕ) (q : ℚ) : ZMod (7 ^ k) := (q.num : ZMod (7 ^ k)) * (q.den : ZMod (7 ^ k))⁻¹

theorem norm_rat_le {q : ℚ} (hq : Nat.Coprime 7 q.den) : ‖(q : C7)‖ ≤ 1 := by
  have hd : ‖((q.den : ℕ) : C7)‖ = 1 := C7.norm_natCast_eq_one hq
  have hd0 : ((q.den : ℕ) : C7) ≠ 0 := fun h => by rw [h, norm_zero] at hd; exact zero_ne_one hd
  have e : (q : C7) = (q.num : C7) / ((q.den : ℕ) : C7) := by
    rw [Rat.cast_def]
  rw [e, norm_div, hd, div_one]
  exact norm_int_le q.num

/-- A `7`-integral rational as an element of `O7`. -/
def qO (q : ℚ) (hq : Nat.Coprime 7 q.den) : O7 := ⟨(q : C7), mem_O7.mpr (norm_rat_le hq)⟩

theorem coe_qO (q : ℚ) (hq : Nat.Coprime 7 q.den) : ((qO q hq : O7) : C7) = (q : C7) := rfl

theorem πk_qO (k : ℕ) (q : ℚ) (hq : Nat.Coprime 7 q.den) : πk k (qO q hq) = ιk k (qmod k q) := by
  have hd : ‖((q.den : ℕ) : C7)‖ = 1 := C7.norm_natCast_eq_one hq
  have hd0 : ((q.den : ℕ) : C7) ≠ 0 := fun h => by rw [h, norm_zero] at hd; exact zero_ne_one hd
  -- `q · den = num` in `O7`
  have e : qO q hq * ((q.den : ℕ) : O7) = ((q.num : ℤ) : O7) := by
    apply Subtype.ext
    show (q : C7) * ((q.den : ℕ) : C7) = ((q.num : ℤ) : C7)
    rw [Rat.cast_def, div_mul_cancel₀ _ hd0]
  have hcop : Nat.Coprime q.den (7 ^ k) := (Nat.Coprime.pow_right k hq.symm)
  have hinv : ((q.den : ℕ) : ZMod (7 ^ k)) * ((q.den : ℕ) : ZMod (7 ^ k))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ hcop
  have h1 := congrArg (πk k) e
  rw [map_mul, ← ιk_natCast, ← ιk_intCast] at h1
  -- multiply by the residue of `den⁻¹`
  have h2 : πk k (qO q hq) =
      πk k (qO q hq) * (ιk k ((q.den : ℕ) : ZMod (7 ^ k)) *
        ιk k ((q.den : ℕ) : ZMod (7 ^ k))⁻¹) := by
    rw [← map_mul, hinv, map_one, mul_one]
  rw [h2, ← mul_assoc, h1, qmod, map_mul]

/-! ## Polynomials with `7`-integral coefficients -/

/-- A monomial at a point of any commutative ring (the same recursion as `QPoly.evalMonAux`). -/
def evalMonZ {R : Type*} [CommRing R] (v : ℕ → R) : ℕ → Mon → R
  | _, [] => 1
  | i, e :: es => v i ^ e * evalMonZ v (i + 1) es

/-- The residue modulo `7ᵏ` of a polynomial at residues. -/
def evalQZ (k : ℕ) (v : ℕ → ZMod (7 ^ k)) : QPoly → ZMod (7 ^ k)
  | [] => 0
  | (m, c) :: p => qmod k c * evalMonZ v 0 m + evalQZ k v p

/-- The coefficients are `7`-integral. -/
def Integral (P : QPoly) : Prop := ∀ t ∈ P, Nat.Coprime 7 t.2.den

instance (P : QPoly) : Decidable (Integral P) := by
  unfold Integral
  infer_instance

/-- The value at a point of `O7`, as an element of `O7` (coefficients that are not `7`-integral
are replaced by `0`; for an integral polynomial this is the value). -/
def evalO (w : ℕ → O7) : QPoly → O7
  | [] => 0
  | (m, c) :: p =>
      (if h : Nat.Coprime 7 c.den then qO c h else 0) * evalMonZ w 0 m + evalO w p

theorem coe_evalMonZ (w : ℕ → O7) (i : ℕ) (m : Mon) :
    ((evalMonZ w i m : O7) : C7) = QPoly.evalMonAux (fun j => (w j : C7)) i m := by
  induction m generalizing i with
  | nil => rfl
  | cons e es ih =>
    show ((w i ^ e * evalMonZ w (i + 1) es : O7) : C7) =
      (w i : C7) ^ e * QPoly.evalMonAux (fun j => (w j : C7)) (i + 1) es
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ih]

theorem coe_evalO (w : ℕ → O7) (P : QPoly) (hP : Integral P) :
    ((evalO w P : O7) : C7) = QPoly.eval (fun i => (w i : C7)) P := by
  induction P with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    have hc : Nat.Coprime 7 c.den := hP (m, c) (List.mem_cons.mpr (Or.inl rfl))
    have hp : Integral p := fun t ht => hP t (List.mem_cons.mpr (Or.inr ht))
    show (((if h : Nat.Coprime 7 c.den then qO c h else 0) * evalMonZ w 0 m + evalO w p : O7) :
        C7) = algebraMap ℚ C7 c * QPoly.evalMon (fun i => (w i : C7)) m +
          QPoly.eval (fun i => (w i : C7)) p
    rw [dif_pos hc, AddMemClass.coe_add, MulMemClass.coe_mul, coe_qO, coe_evalMonZ, ih hp,
      eq_ratCast]
    rfl

theorem πk_evalMonZ (k : ℕ) (w : ℕ → O7) (v : ℕ → ZMod (7 ^ k))
    (hv : ∀ i, πk k (w i) = ιk k (v i)) (i : ℕ) (m : Mon) :
    πk k (evalMonZ w i m) = ιk k (evalMonZ v i m) := by
  induction m generalizing i with
  | nil => simp [evalMonZ]
  | cons e es ih =>
    show πk k (w i ^ e * evalMonZ w (i + 1) es) = ιk k (v i ^ e * evalMonZ v (i + 1) es)
    rw [map_mul, map_mul, map_pow, map_pow, hv, ih]

theorem πk_evalO (k : ℕ) (w : ℕ → O7) (v : ℕ → ZMod (7 ^ k))
    (hv : ∀ i, πk k (w i) = ιk k (v i)) (P : QPoly) (hP : Integral P) :
    πk k (evalO w P) = ιk k (evalQZ k v P) := by
  induction P with
  | nil => simp [evalO, evalQZ]
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    have hc : Nat.Coprime 7 c.den := hP (m, c) (List.mem_cons.mpr (Or.inl rfl))
    have hp : Integral p := fun t ht => hP t (List.mem_cons.mpr (Or.inr ht))
    show πk k ((if h : Nat.Coprime 7 c.den then qO c h else 0) * evalMonZ w 0 m + evalO w p) =
      ιk k (qmod k c * evalMonZ v 0 m + evalQZ k v p)
    rw [dif_pos hc, map_add, map_mul, map_add, map_mul, πk_qO, πk_evalMonZ k w v hv, ih hp]

/-! ## Truncated series as lists -/

section Lists

variable {R : Type*} [CommRing R]

/-- The `n`-th entry (zero past the end). -/
def lget (a : List R) (n : ℕ) : R := a.getD n 0

/-- The first `N` coefficients of a product. -/
def lmul (N : ℕ) (a b : List R) : List R :=
  (List.range N).map fun n => ∑ i ∈ Finset.range (n + 1), lget a i * lget b (n - i)

def ladd (N : ℕ) (a b : List R) : List R := (List.range N).map fun n => lget a n + lget b n

def lsub (N : ℕ) (a b : List R) : List R := (List.range N).map fun n => lget a n - lget b n

/-- A constant. -/
def lC (N : ℕ) (c : R) : List R := (List.range N).map fun n => if n = 0 then c else 0

/-- The variable. -/
def lX (N : ℕ) : List R := (List.range N).map fun n => if n = 1 then 1 else 0

def lpow (N : ℕ) (a : List R) : ℕ → List R
  | 0 => lC N 1
  | k + 1 => lmul N (lpow N a k) a

/-- The first `n + 1` coefficients of the inverse of a series `a` with constant term the unit
`ui⁻¹`: `ψ₀ = ui`, `ψₘ = −ui ∑_{i<m} a_{i+1} ψ_{m−1−i}`. -/
def invList (a : List R) (ui : R) : ℕ → List R
  | 0 => [ui]
  | n + 1 =>
    invList a ui n ++
      [-(ui * ∑ i ∈ Finset.range (n + 1), lget a (i + 1) * lget (invList a ui n) (n - i))]

def linv (N : ℕ) (a : List R) (ui : R) : List R := invList a ui (N - 1)

theorem invList_length (a : List R) (ui : R) (n : ℕ) : (invList a ui n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [invList, List.length_append, ih, List.length_singleton]

theorem lget_append_left (L : List R) (x : R) {j : ℕ} (hj : j < L.length) :
    lget (L ++ [x]) j = lget L j := by
  unfold lget
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem lget_append_last (L : List R) (x : R) : lget (L ++ [x]) L.length = x := by
  unfold lget
  simp [List.getD_eq_getElem?_getD]

theorem invList_stable (a : List R) (ui : R) (n j : ℕ) (hj : j ≤ n) :
    ∀ d, lget (invList a ui (n + d)) j = lget (invList a ui n) j := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← ih, show n + (d + 1) = (n + d) + 1 by omega, invList,
      lget_append_left _ _ (by rw [invList_length]; omega)]

theorem invList_last (a : List R) (ui : R) (n : ℕ) :
    lget (invList a ui (n + 1)) (n + 1) =
      -(ui * ∑ i ∈ Finset.range (n + 1), lget a (i + 1) * lget (invList a ui n) (n - i)) := by
  have h := lget_append_last (invList a ui n)
    (-(ui * ∑ i ∈ Finset.range (n + 1), lget a (i + 1) * lget (invList a ui n) (n - i)))
  rw [invList_length] at h
  rw [invList]
  exact h

theorem invList_diag (a : List R) (ui : R) {n m : ℕ} (h : m ≤ n) :
    lget (invList a ui n) m = lget (invList a ui m) m := by
  have e := invList_stable a ui m m le_rfl (n - m)
  rwa [show m + (n - m) = n by omega] at e

theorem lget_map_range {N n : ℕ} (f : ℕ → R) (hn : n < N) :
    lget ((List.range N).map f) n = f n := by
  unfold lget
  simp [List.getD_eq_getElem?_getD, hn]

end Lists

/-! ## Lists represent series modulo `7ᵏ` -/

section Rep

variable {R : Type*} [CommRing R]

/-- `a` represents the first `N` coefficients of `f` modulo `7ᵏ` (through `ψ`). -/
def Rep (k N : ℕ) (ψ : R →+* Rk k) (a : List R) (f : PowerSeries O7) : Prop :=
  ∀ n < N, πk k (coeff n f) = ψ (lget a n)

variable {k N : ℕ} {ψ : R →+* Rk k}

theorem Rep_add {a b : List R} {f g : PowerSeries O7} (ha : Rep k N ψ a f) (hb : Rep k N ψ b g) :
    Rep k N ψ (ladd N a b) (f + g) := by
  intro n hn
  rw [ladd, lget_map_range _ hn, map_add, map_add, ha n hn, hb n hn, map_add]

theorem Rep_sub {a b : List R} {f g : PowerSeries O7} (ha : Rep k N ψ a f) (hb : Rep k N ψ b g) :
    Rep k N ψ (lsub N a b) (f - g) := by
  intro n hn
  rw [lsub, lget_map_range _ hn, map_sub, map_sub, ha n hn, hb n hn, map_sub]

theorem Rep_C (c : O7) (c' : R) (hc : πk k c = ψ c') : Rep k N ψ (lC N c') (C c) := by
  intro n hn
  rw [lC, lget_map_range _ hn, coeff_C]
  by_cases h : n = 0
  · rw [if_pos h, if_pos h, hc]
  · rw [if_neg h, if_neg h, map_zero, map_zero]

theorem Rep_one : Rep k N ψ (lC N 1) (1 : PowerSeries O7) := by
  have h := Rep_C (k := k) (N := N) (ψ := ψ) (1 : O7) (1 : R) (by rw [map_one, map_one])
  simpa only [map_one] using h

theorem Rep_X : Rep k N ψ (lX N) (X : PowerSeries O7) := by
  intro n hn
  rw [lX, lget_map_range _ hn, coeff_X]
  by_cases h : n = 1
  · rw [if_pos h, if_pos h, map_one, map_one]
  · rw [if_neg h, if_neg h, map_zero, map_zero]

theorem Rep_mul {a b : List R} {f g : PowerSeries O7} (ha : Rep k N ψ a f) (hb : Rep k N ψ b g) :
    Rep k N ψ (lmul N a b) (f * g) := by
  intro n hn
  rw [lmul, lget_map_range _ hn, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n + 1 := Finset.mem_range.mp hi
  rw [map_mul, map_mul, ha i (by omega), hb (n - i) (by omega)]

theorem Rep_pow {a : List R} {f : PowerSeries O7} (ha : Rep k N ψ a f) (m : ℕ) :
    Rep k N ψ (lpow N a m) (f ^ m) := by
  induction m with
  | zero => simpa [lpow] using (Rep_one (k := k) (N := N) (ψ := ψ))
  | succ m ih =>
    rw [lpow, pow_succ]
    exact Rep_mul ih ha

/-- **The inverse.** If `a` represents `φ`, `u` is the unit `φ(0)` and `ψ(ui) = πk (u⁻¹)`, then
`linv N a ui` represents `φ⁻¹`. -/
theorem Rep_inv {a : List R} {φ : PowerSeries O7} (ha : Rep k N ψ a φ) (u : O7ˣ)
    (hu : constantCoeff φ = (u : O7)) (ui : R) (hui : πk k (↑u⁻¹ : O7) = ψ ui) :
    Rep k N ψ (linv N a ui) (invOfUnit φ u) := by
  have hmul : φ * invOfUnit φ u = 1 := mul_invOfUnit φ u hu
  have h0 : coeff 0 φ = (u : O7) := by rw [coeff_zero_eq_constantCoeff_apply, hu]
  -- the recursion of the exact coefficients
  have rec0 : coeff 0 (invOfUnit φ u) = ↑u⁻¹ := by
    have h := congrArg (coeff 0) hmul
    rw [NahmDR.TCount.coeff_zero_mul', h0, coeff_one, if_pos rfl] at h
    calc coeff 0 (invOfUnit φ u) = ↑u⁻¹ * (↑u * coeff 0 (invOfUnit φ u)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ := by rw [h, mul_one]
  have recS : ∀ n, coeff (n + 1) (invOfUnit φ u) =
      -(↑u⁻¹ * ∑ i ∈ Finset.range (n + 1), coeff (i + 1) φ * coeff (n - i) (invOfUnit φ u)) := by
    intro n
    have h := congrArg (coeff (n + 1)) hmul
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_one, if_neg (by omega : n + 1 ≠ 0),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    have h' : ↑u * coeff (n + 1) (invOfUnit φ u) =
        -∑ i ∈ Finset.range (n + 1), coeff (i + 1) φ * coeff (n - i) (invOfUnit φ u) := by
      linear_combination h - coeff (n + 1) (invOfUnit φ u) * h0
    calc coeff (n + 1) (invOfUnit φ u) = ↑u⁻¹ * (↑u * coeff (n + 1) (invOfUnit φ u)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [h', mul_neg]
  -- strong induction on the list version
  have key : ∀ n, n < N → πk k (coeff n (invOfUnit φ u)) = ψ (lget (invList a ui n) n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      cases n with
      | zero =>
        rw [rec0, hui]
        rfl
      | succ n =>
        rw [recS, invList_last, map_neg, map_neg, map_mul, map_mul, hui, map_sum, map_sum]
        congr 2
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < n + 1 := Finset.mem_range.mp hi
        rw [map_mul, map_mul, ha (i + 1) (by omega), ih (n - i) (by omega) (by omega),
          invList_diag a ui (by omega : n - i ≤ n)]
  intro n hn
  rw [linv, invList_diag a ui (by omega : n ≤ N - 1)]
  exact key n hn

end Rep

end NahmDR.Mod14
