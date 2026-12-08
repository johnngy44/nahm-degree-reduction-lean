import NahmDR.T1Defs
import NahmDR.T1Lit5Data
import NahmDR.T1Data4
import NahmDR.T1Data5a
import NahmDR.T1Data5b
import NahmDR.T1Data5c
import NahmDR.T1Data5d
import NahmDR.T1Data5e
import NahmDR.Univ5Calc
import NahmDR.Univ5Data
import NahmDR.BPPsiData
import NahmDR.Wt22
import NahmDR.USubst

/-!
# Transport of the coefficients under `T₁` (Proposition 19.1)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 19.1,
Proposition 19.1, for the move `T₁`. For `a ≠ 0`, `X ≠ 0` and `D = hessDet a b d X Y ≠ 0` the
transformed datum

`a' = (a - 1)/a`, `b' = -b/a`, `d' = (ad - b²)/a`, `B' = 1/2 - B/a`, `C' = C - bB/a`,
`X' = -1 - 1/X`, `Y' = Y`

(`ta`, `tb`, `td`, `tB`, `tC`, `tX`) has `D' = -D/(aX)` (`hessDet_T1`) and

* `λⱼ' = λⱼ` for `j = 2, 3, 4, 5` (`lam_T1`),
* `λ₁' = λ₁ - B²/(2a) + 1/24` (`lam_T1_one`).

In the coordinates of the Nahm point, `X = x/(1 - x)` and `X' = -1 - 1/X` is `x' = 1/(1 - x)`.

The proof evaluates the checks of `T1Data4.lean` and `T1Data5a.lean` … `T1Data5e.lean` (on the
universal `Ψⱼ`, see `T1Defs.lean`) at the two chart points `cpt a X …` and `cpt a⁻¹ X⁻¹ …`:
`eval_substAll_seq` is the semantics of substitutions applied in order, `seqPt_facts` reads off
the values at the substituted variables when `seqOK` holds, and `eval_revT` is the reversal. The
universal `Ψⱼ` are the frozen `Ψⱼ` at these points by `Univ5.eval_Psi5` (`wO_UVal`, `wS_UVal`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NahmDR

namespace T1

open Calc QPoly Univ Univ5

/-! ## Substitutions applied in order -/

section Alg

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The point after the substitutions of `L`, applied in order (the first one innermost). -/
def seqPt (v : ℕ → R) : List (ℕ × QPoly) → ℕ → R
  | [] => v
  | (i, s) :: L => Function.update (seqPt v L) i (eval (seqPt v L) s)

/-- **Substitutions in order.** -/
theorem eval_substAll_seq (v : ℕ → R) :
    ∀ (L : List (ℕ × QPoly)) (p : QPoly), eval v (substAll L p) = eval (seqPt v L) p
  | [], _ => rfl
  | (i, s) :: L, p =>
    (eval_substAll_seq v L (substVar i s p)).trans (eval_substVar (seqPt v L) i s p)

/-- When no replacement contains a variable substituted after it (`seqOK`), every substituted
variable takes the value of its replacement at the original point, and the other variables keep
their values. -/
theorem seqPt_facts (v : ℕ → R) : ∀ L : List (ℕ × QPoly), seqOK L = true →
    (∀ i s, (i, s) ∈ L → seqPt v L i = eval v s) ∧
      (∀ k, (∀ s, (k, s) ∉ L) → seqPt v L k = v k)
  | [], _ => ⟨fun _ _ h => by simp at h, fun _ _ => rfl⟩
  | (i, s) :: L, h => by
    simp only [seqOK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := seqPt_facts v L h2
    have hL : ∀ k s', (k, s') ∈ L → k ≠ i ∧ ∀ t ∈ s, t.1.getD k 0 = 0 := by
      intro k s' hks
      have h3 := List.all_eq_true.mp h1 (k, s') hks
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h3
      exact h3
    have hs : eval (seqPt v L) s = eval v s := by
      refine eval_congr s fun t ht k hk => ?_
      exact ih2 k fun s' hs' => hk ((hL k s' hs').2 t ht)
    refine ⟨fun i' s' h' => ?_, fun k hk => ?_⟩
    · rcases List.mem_cons.mp h' with h' | h'
      · rw [Prod.mk.injEq] at h'
        rw [h'.1, h'.2]
        show Function.update (seqPt v L) i (eval (seqPt v L) s) i = eval v s
        rw [Function.update_self, hs]
      · have hne : i' ≠ i := (hL i' s' h').1
        show Function.update (seqPt v L) i (eval (seqPt v L) s) i' = eval v s'
        rw [Function.update_of_ne hne]
        exact ih1 i' s' h'
    · have hki : k ≠ i := by
        rintro rfl
        exact hk s (List.mem_cons.mpr (Or.inl rfl))
      show Function.update (seqPt v L) i (eval (seqPt v L) s) k = v k
      rw [Function.update_of_ne hki]
      exact ih2 k fun s' hs' => hk s' (List.mem_cons_of_mem _ hs')

/-- A difference that vanishes. -/
theorem eval_eq_of_sub (v : ℕ → R) {p q : QPoly} (h : sub p q = []) : eval v p = eval v q := by
  have e := congrArg (eval v) h
  rw [eval_sub, eval_nil] at e
  exact sub_eq_zero.mp e

/-- The reversal of one monomial. -/
theorem evalMon_revMon (v v' : ℕ → R) (N : ℕ) (h0 : v' 0 * v 0 = 1) (h1 : v' 1 * v 1 = 1)
    (hk : ∀ k, 2 ≤ k → v' k = v k) :
    ∀ m : Mon, revOKm N m = true → evalMon v' (revMon N m) = v' 0 ^ N * v' 1 ^ N * evalMon v m
  | [], h => by simp [revOKm] at h
  | [_], h => by simp [revOKm] at h
  | m0 :: m1 :: rest, h => by
    simp only [revOKm, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hm0, hm1⟩ := h
    have hrest : evalMonAux v' 2 rest = evalMonAux v 2 rest :=
      evalMonAux_congr rest 2 fun k _ => hk (2 + k) (by omega)
    have e0 : v' 0 ^ N = v' 0 ^ (N - m0) * v' 0 ^ m0 := by
      rw [← pow_add, Nat.sub_add_cancel hm0]
    have e1 : v' 1 ^ N = v' 1 ^ (N - m1) * v' 1 ^ m1 := by
      rw [← pow_add, Nat.sub_add_cancel hm1]
    have p0 : v' 0 ^ m0 * v 0 ^ m0 = 1 := by rw [← mul_pow, h0, one_pow]
    have p1 : v' 1 ^ m1 * v 1 ^ m1 = 1 := by rw [← mul_pow, h1, one_pow]
    show v' 0 ^ (N - m0) * (v' 1 ^ (N - m1) * evalMonAux v' 2 rest) =
      v' 0 ^ N * v' 1 ^ N * (v 0 ^ m0 * (v 1 ^ m1 * evalMonAux v 2 rest))
    rw [hrest, e0, e1]
    linear_combination
      (-(v' 0 ^ (N - m0) * v' 1 ^ (N - m1) * evalMonAux v 2 rest * (v' 1 ^ m1 * v 1 ^ m1))) * p0 +
      (-(v' 0 ^ (N - m0) * v' 1 ^ (N - m1) * evalMonAux v 2 rest)) * p1

/-- **The reversal**: at the point `v'` with `v'₀ = 1/v₀`, `v'₁ = 1/v₁`, `revT N p` takes the
value of `p` at `v`, times `v'₀^N v'₁^N`. -/
theorem eval_revT (v v' : ℕ → R) (N : ℕ) (h0 : v' 0 * v 0 = 1) (h1 : v' 1 * v 1 = 1)
    (hk : ∀ k, 2 ≤ k → v' k = v k) (p : QPoly) (hp : p.all (fun t => revOKm N t.1) = true) :
    eval v' (revT N p) = v' 0 ^ N * v' 1 ^ N * eval v p := by
  rw [revT, eval_normalize]
  induction p with
  | nil => simp
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [List.map_cons, eval_cons]
    rw [ih hp.2, evalMon_revMon v v' N h0 h1 hk m hp.1]
    ring

end Alg

/-! ## The chart -/

variable {F : Type*} [Field F] [CharZero F]

/-- The chart point: `0 ↦ z₀`, `1 ↦ z₁`, `3 ↦ d + Y`, `4 ↦ -b`, `6 ↦ B`, `7 ↦ C`,
`19 + k ↦ P_k(Y)`. -/
def cpt (z0 z1 b d B C Y : F) (i : ℕ) : F :=
  if i = 0 then z0 else if i = 1 then z1 else if i = 3 then d + Y else if i = 4 then -b else
    if i = 6 then B else if i = 7 then C else if 19 ≤ i ∧ i ≤ 29 then evalP (i - 19) Y else 0

theorem cpt_zero (z0 z1 b d B C Y : F) : cpt z0 z1 b d B C Y 0 = z0 := by simp [cpt]

theorem cpt_one (z0 z1 b d B C Y : F) : cpt z0 z1 b d B C Y 1 = z1 := by simp [cpt]

theorem cpt_three (z0 z1 b d B C Y : F) : cpt z0 z1 b d B C Y 3 = d + Y := by simp [cpt]

theorem cpt_four (z0 z1 b d B C Y : F) : cpt z0 z1 b d B C Y 4 = -b := by simp [cpt]

theorem cpt_six (z0 z1 b d B C Y : F) : cpt z0 z1 b d B C Y 6 = B := by simp [cpt]

theorem cpt_seven (z0 z1 b d B C Y : F) : cpt z0 z1 b d B C Y 7 = C := by simp [cpt]

theorem cpt_q (z0 z1 b d B C Y : F) {k : ℕ} (hk : k ≤ 10) :
    cpt z0 z1 b d B C Y (19 + k) = evalP k Y := by
  have h1 : 19 + k ≤ 29 := by omega
  have n0 : 19 + k ≠ 0 := by omega
  have n1 : 19 + k ≠ 1 := by omega
  have n3 : 19 + k ≠ 3 := by omega
  have n4 : 19 + k ≠ 4 := by omega
  have n6 : 19 + k ≠ 6 := by omega
  have n7 : 19 + k ≠ 7 := by omega
  simp [cpt, hk, h1, n0, n1, n3, n4, n6, n7]

theorem cpt_ge2 (z0 z1 z0' z1' b d B C Y : F) {k : ℕ} (hk : 2 ≤ k) :
    cpt z0' z1' b d B C Y k = cpt z0 z1 b d B C Y k := by
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  simp [cpt, h0, h1]

theorem eval_evalPQ (v : ℕ → F) (k : ℕ) (u : QPoly) :
    eval v (evalPQ nvT k u) = evalP k (eval v u) := by
  rw [evalPQ, eval_hornerQ, evalP_eq_hornerVal]

/-- The substituted variables of `origT`. -/
theorem mem_origT {k : ℕ} {s : QPoly} (h : (k, s) ∈ origT) : k = 5 ∨ (8 ≤ k ∧ k ≤ 18) := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp h
    have ha' := List.mem_range.mp ha
    have e : 8 + a = k := congrArg Prod.fst he
    right
    omega
  · have he := List.mem_singleton.mp h
    left
    exact congrArg Prod.fst he

/-- The substituted variables of `starT`. -/
theorem mem_starT {k : ℕ} {s : QPoly} (h : (k, s) ∈ starT) :
    k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ (8 ≤ k ∧ k ≤ 18) := by
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with h | h
      · have e : k = 4 := congrArg Prod.fst h
        omega
      rcases List.mem_cons.mp h with h | h
      · have e : k = 6 := congrArg Prod.fst h
        omega
      rcases List.mem_cons.mp h with h | h
      · have e : k = 7 := congrArg Prod.fst h
        omega
      · simp at h
    · obtain ⟨a, ha, he⟩ := List.mem_map.mp h
      have ha' := List.mem_range.mp ha
      have e : 8 + a = k := congrArg Prod.fst he
      omega
  · rcases List.mem_cons.mp h with h | h
    · have e : k = 5 := congrArg Prod.fst h
      omega
    rcases List.mem_cons.mp h with h | h
    · have e : k = 3 := congrArg Prod.fst h
      omega
    · simp at h

/-! ## The original point -/

/-- The point after the substitutions of the original side. -/
def uO (a b d B C X Y : F) : ℕ → F := seqPt (cpt a X b d B C Y) origT

/-- The universal variables at the original datum. -/
def wO (a b d B C X Y : F) : ℕ → F :=
  Function.update (uO a b d B C X Y) 2 (eval (uO a b d B C X Y) dSub)

theorem uO_mem (a b d B C X Y : F) {i : ℕ} {s : QPoly} (h : (i, s) ∈ origT) :
    uO a b d B C X Y i = eval (cpt a X b d B C Y) s :=
  (seqPt_facts _ origT seqOK_orig).1 i s h

theorem uO_out (a b d B C X Y : F) {k : ℕ} (hk : k ≠ 5) (hk' : k < 8 ∨ 18 < k) :
    uO a b d B C X Y k = cpt a X b d B C Y k :=
  (seqPt_facts _ origT seqOK_orig).2 k fun s hs => by
    rcases mem_origT hs with h | h <;> omega

theorem uO_five (a b d B C X Y : F) : uO a b d B C X Y 5 = a + X := by
  rw [uO_mem a b d B C X Y (show ((5 : ℕ), add (tv 0) (tv 1)) ∈ origT from
    List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))]
  simp only [tv, eval_add, eval_var, cpt_zero, cpt_one]

theorem uO_p (a b d B C X Y : F) {k : ℕ} (hk : k ≤ 10) :
    uO a b d B C X Y (8 + k) = evalP k X := by
  rw [uO_mem a b d B C X Y (show (8 + k, evalPQ nvT k (tv 1)) ∈ origT from
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩))),
    eval_evalPQ, tv, eval_var, cpt_one]

theorem wO_UVal (a b d B C X Y : F) : UVal5 (wO a b d B C X Y) a b d B C X Y := by
  have u3 : uO a b d B C X Y 3 = d + Y := by
    rw [uO_out a b d B C X Y (k := 3) (by norm_num) (by norm_num), cpt_three]
  have u4 : uO a b d B C X Y 4 = -b := by
    rw [uO_out a b d B C X Y (k := 4) (by norm_num) (by norm_num), cpt_four]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wO, Function.update_self]
    simp only [dSub, tv, eval_sub, eval_mul, eval_var]
    rw [uO_five, u3, u4, hessDet]
    ring
  · rw [wO, Function.update_of_ne (show (3 : ℕ) ≠ 2 by norm_num), u3]
  · rw [wO, Function.update_of_ne (show (4 : ℕ) ≠ 2 by norm_num), u4]
  · rw [wO, Function.update_of_ne (show (5 : ℕ) ≠ 2 by norm_num), uO_five]
  · rw [wO, Function.update_of_ne (show (6 : ℕ) ≠ 2 by norm_num),
      uO_out a b d B C X Y (k := 6) (by norm_num) (by norm_num), cpt_six]
  · rw [wO, Function.update_of_ne (show (7 : ℕ) ≠ 2 by norm_num),
      uO_out a b d B C X Y (k := 7) (by norm_num) (by norm_num), cpt_seven]
  · intro k hk
    rw [wO, Function.update_of_ne (show 8 + k ≠ 2 by omega), uO_p a b d B C X Y hk]
  · intro k hk
    rw [wO, Function.update_of_ne (show 19 + k ≠ 2 by omega),
      uO_out a b d B C X Y (k := 19 + k) (by omega) (by omega), cpt_q a X b d B C Y hk]

/-! ## The transformed point -/

/-- `a' = (a - 1)/a`. -/
def ta (a : F) : F := (a - 1) / a

/-- `b' = -b/a`. -/
def tb (a b : F) : F := -b / a

/-- `d' = (ad - b²)/a`. -/
def td (a b d : F) : F := (a * d - b ^ 2) / a

/-- `B' = 1/2 - B/a`. -/
def tB (a B : F) : F := 1 / 2 - B / a

/-- `C' = C - bB/a`. -/
def tC (a b B C : F) : F := C - b * B / a

/-- `X' = -1 - 1/X` (that is, `x' = 1/(1 - x)` for `X = x/(1 - x)`). -/
def tX (X : F) : F := -1 - X⁻¹

/-- **`D' = -D/(aX)`.** -/
theorem hessDet_T1 {a X : F} (ha : a ≠ 0) (hX : X ≠ 0) (b d Y : F) :
    hessDet (ta a) (tb a b) (td a b d) (tX X) Y = -(a⁻¹ * X⁻¹) * hessDet a b d X Y := by
  have hA : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hXX : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  simp only [hessDet, ta, tb, td, tX]
  linear_combination (Y * X⁻¹ + Y + a * d * a⁻¹ - b ^ 2 * a⁻¹ - d * a⁻¹) * hA +
    (Y * a⁻¹ + d * a⁻¹) * hXX

theorem hessDet_T1_ne {a X : F} (ha : a ≠ 0) (hX : X ≠ 0) {b d Y : F}
    (hD : hessDet a b d X Y ≠ 0) : hessDet (ta a) (tb a b) (td a b d) (tX X) Y ≠ 0 := by
  rw [hessDet_T1 ha hX]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero ha) (inv_ne_zero hX))) hD

/-- The point after the substitutions of the transformed side. -/
def uS (a b d B C X Y : F) : ℕ → F := seqPt (cpt a⁻¹ X⁻¹ b d B C Y) starT

/-- The universal variables at the transformed datum. -/
def wS (a b d B C X Y : F) : ℕ → F :=
  Function.update (uS a b d B C X Y) 2 (eval (uS a b d B C X Y) dSub)

theorem uS_mem (a b d B C X Y : F) {i : ℕ} {s : QPoly} (h : (i, s) ∈ starT) :
    uS a b d B C X Y i = eval (cpt a⁻¹ X⁻¹ b d B C Y) s :=
  (seqPt_facts _ starT seqOK_star).1 i s h

theorem uS_q (a b d B C X Y : F) {k : ℕ} (hk : k ≤ 10) :
    uS a b d B C X Y (19 + k) = evalP k Y := by
  have hn : ∀ s, (19 + k, s) ∉ starT := fun s hs => by
    rcases mem_starT hs with h | h | h | h | h | h <;> omega
  rw [uS, (seqPt_facts _ starT seqOK_star).2 (19 + k) hn]
  exact cpt_q _ _ b d B C Y hk

theorem uS_four (a b d B C X Y : F) : uS a b d B C X Y 4 = b * a⁻¹ := by
  rw [uS_mem a b d B C X Y (show ((4 : ℕ), neg (mul (tv 4) (tv 0))) ∈ starT from
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inl rfl))))))]
  simp only [tv, eval_neg, eval_mul, eval_var, cpt_four, cpt_zero]
  ring

theorem uS_six (a b d B C X Y : F) : uS a b d B C X Y 6 = 1 / 2 - B * a⁻¹ := by
  rw [uS_mem a b d B C X Y
    (show ((6 : ℕ), sub (const nvT (1 / 2)) (mul (tv 6) (tv 0))) ∈ starT from
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))]
  simp only [tv, eval_sub, eval_const, eval_mul, eval_var, cpt_six, cpt_zero, algebraMap_F]
  push_cast <;> ring

theorem uS_seven (a b d B C X Y : F) : uS a b d B C X Y 7 = C - b * B * a⁻¹ := by
  rw [uS_mem a b d B C X Y
    (show ((7 : ℕ), add (tv 7) (mul (mul (tv 4) (tv 6)) (tv 0))) ∈ starT from
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_cons.mpr
        (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))))]
  simp only [tv, eval_add, eval_mul, eval_var, cpt_seven, cpt_four, cpt_six, cpt_zero]
  ring

theorem uS_p (a b d B C X Y : F) {k : ℕ} (hk : k ≤ 10) :
    uS a b d B C X Y (8 + k) = evalP k (-1 - X⁻¹) := by
  rw [uS_mem a b d B C X Y (show (8 + k, evalPQ nvT k (sub (const nvT (-1)) (tv 1))) ∈ starT from
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)))))]
  rw [eval_evalPQ]
  congr 1
  simp only [tv, eval_sub, eval_const, eval_var, cpt_one, algebraMap_F]
  push_cast <;> ring

theorem uS_five (a b d B C X Y : F) : uS a b d B C X Y 5 = -(a⁻¹ + X⁻¹) := by
  rw [uS_mem a b d B C X Y (show ((5 : ℕ), neg (add (tv 0) (tv 1))) ∈ starT from
    List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))]
  simp only [tv, eval_neg, eval_add, eval_var, cpt_zero, cpt_one]

theorem uS_three (a b d B C X Y : F) : uS a b d B C X Y 3 = d + Y - b ^ 2 * a⁻¹ := by
  rw [uS_mem a b d B C X Y
    (show ((3 : ℕ), sub (tv 3) (mul (mul (tv 4) (tv 4)) (tv 0))) ∈ starT from
      List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))]
  simp only [tv, eval_sub, eval_mul, eval_var, cpt_three, cpt_four, cpt_zero]
  ring

theorem wS_UVal {a X : F} (ha : a ≠ 0) (b d B C Y : F) :
    UVal5 (wS a b d B C X Y) (ta a) (tb a b) (td a b d) (tB a B) (tC a b B C) (tX X) Y := by
  have hA : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wS, Function.update_self]
    simp only [dSub, tv, eval_sub, eval_mul, eval_var]
    rw [uS_five, uS_three, uS_four]
    simp only [hessDet, ta, tb, td, tX]
    linear_combination (-Y - a * d * a⁻¹ + b ^ 2 * a⁻¹ + d * X⁻¹ + d * a⁻¹) * hA
  · rw [wS, Function.update_of_ne (show (3 : ℕ) ≠ 2 by norm_num), uS_three, td]
    linear_combination (-d) * hA
  · rw [wS, Function.update_of_ne (show (4 : ℕ) ≠ 2 by norm_num), uS_four, tb]
    ring
  · rw [wS, Function.update_of_ne (show (5 : ℕ) ≠ 2 by norm_num), uS_five, ta, tX]
    linear_combination (-1 : F) * hA
  · rw [wS, Function.update_of_ne (show (6 : ℕ) ≠ 2 by norm_num), uS_six, tB]
    ring
  · rw [wS, Function.update_of_ne (show (7 : ℕ) ≠ 2 by norm_num), uS_seven, tC]
    ring
  · intro k hk
    rw [wS, Function.update_of_ne (show 8 + k ≠ 2 by omega), uS_p a b d B C X Y hk, tX]
  · intro k hk
    rw [wS, Function.update_of_ne (show 19 + k ≠ 2 by omega), uS_q a b d B C X Y hk]

/-! ## The checks at the two points -/

/-- **One check, evaluated** (`j ≥ 2`, any part of the universal `Ψⱼ`). -/
theorem t1_part {a X : F} (ha : a ≠ 0) (hX : X ≠ 0) {b d B C Y : F} {j : ℕ} {P : QPoly}
    (h : t1Chk j P = true) :
    eval (wS a b d B C X Y) P = (-1) ^ j * (a⁻¹ * X⁻¹) ^ (3 * j) * eval (wO a b d B C X Y) P := by
  simp only [t1Chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hrev, hsub⟩ := h
  have e := eval_eq_of_sub (cpt a⁻¹ X⁻¹ b d B C Y) hsub
  rw [eval_smul, eval_revT (cpt a X b d B C Y) (cpt a⁻¹ X⁻¹ b d B C Y) (3 * j)
      (by rw [cpt_zero, cpt_zero]; exact inv_mul_cancel₀ ha)
      (by rw [cpt_one, cpt_one]; exact inv_mul_cancel₀ hX)
      (fun k hk => cpt_ge2 a X a⁻¹ X⁻¹ b d B C Y hk) _ hrev,
    eval_substAll_seq, eval_substAll_seq, eval_substVar, eval_substVar, eval_normalize,
    eval_normalize, cpt_zero, cpt_one, algebraMap_F] at e
  push_cast at e
  unfold wS wO uS uO
  rw [e, mul_pow]
  ring

/-- `D'³ (1/24 - B²/(2a))` in the chart. -/
theorem eval_corr1 {a X : F} (ha : a ≠ 0) (b d B C Y : F) :
    eval (cpt a⁻¹ X⁻¹ b d B C Y) corr1 =
      hessDet (ta a) (tb a b) (td a b d) (tX X) Y ^ 3 * (1 / 24 - B ^ 2 / (2 * a)) := by
  have hA : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hd : eval (cpt a⁻¹ X⁻¹ b d B C Y) dStar = hessDet (ta a) (tb a b) (td a b d) (tX X) Y := by
    simp only [dStar, tv, eval_sub, eval_mul, eval_add, eval_var, cpt_zero, cpt_one, cpt_three,
      cpt_four]
    simp only [hessDet, ta, tb, td, tX]
    linear_combination (-Y - a * d * a⁻¹ + b ^ 2 * a⁻¹ + d * X⁻¹ + d * a⁻¹) * hA
  simp only [corr1, eval_mul, eval_pow, hd, eval_sub, eval_const, eval_smul, tv, eval_var,
    cpt_six, cpt_zero, algebraMap_F]
  push_cast <;> ring

/-- **The check for `Ψ₁`, evaluated.** -/
theorem t1_part1 {a X : F} (ha : a ≠ 0) (hX : X ≠ 0) {b d B C Y : F} {P : QPoly}
    (h : t1Chk1 P = true) :
    eval (wS a b d B C X Y) P = -(a⁻¹ * X⁻¹) ^ 3 * eval (wO a b d B C X Y) P +
      hessDet (ta a) (tb a b) (td a b d) (tX X) Y ^ 3 * (1 / 24 - B ^ 2 / (2 * a)) := by
  simp only [t1Chk1, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hrev, hsub⟩ := h
  have e := eval_eq_of_sub (cpt a⁻¹ X⁻¹ b d B C Y) hsub
  rw [eval_add, eval_neg, eval_corr1 ha, eval_revT (cpt a X b d B C Y) (cpt a⁻¹ X⁻¹ b d B C Y) 3
      (by rw [cpt_zero, cpt_zero]; exact inv_mul_cancel₀ ha)
      (by rw [cpt_one, cpt_one]; exact inv_mul_cancel₀ hX)
      (fun k hk => cpt_ge2 a X a⁻¹ X⁻¹ b d B C Y hk) _ hrev,
    eval_substAll_seq, eval_substAll_seq, eval_substVar, eval_substVar, eval_normalize,
    eval_normalize, cpt_zero, cpt_one] at e
  unfold wS wO uS uO
  rw [e, mul_pow]
  ring

/-! ## The universal `Ψⱼ` -/

/-- `BP.psiLit j` has the values of the universal `Ψⱼ`, `j ≤ 4`. -/
theorem eval_lit {j : ℕ} (hj : j ∈ [1, 2, 3, 4]) (w : ℕ → F) :
    eval w (BP.psiLit j) = eval w (get Psi5s j) := by
  have h := List.all_eq_true.mp BP.psiLit_ok j hj
  have h0 : normalize (sub (BP.psiLit j) (get Wt22.psi4s j)) = [] := List.isEmpty_iff.mp h
  have e := eval_normalize w (sub (BP.psiLit j) (get Wt22.psi4s j))
  rw [h0, eval_nil, eval_sub] at e
  rw [← Wt22.get_psi4s hj]
  exact (sub_eq_zero.mp e.symm)

/-- The five parts of `T1Lit5.lean` add up to the universal `Ψ₅`. -/
theorem eval_parts (w : ℕ → F) :
    eval w (get Psi5s 5) = eval w (psi5Part 1) + eval w (psi5Part 2) + eval w (psi5Part 3) +
      eval w (psi5Part 4) + eval w (psi5Part 5) := by
  have h0 := List.isEmpty_iff.mp psi5Parts_ok
  have e := eval_normalize w (sub (normalize (psi5Part 1 ++ psi5Part 2 ++ psi5Part 3 ++
    psi5Part 4 ++ psi5Part 5)) (get Psi5s 5))
  rw [h0, eval_nil, eval_sub, eval_normalize] at e
  rw [← sub_eq_zero.mp e.symm]
  simp only [eval_append]

/-! ## The transport -/

/-- **`Ψⱼ' = (-1)ʲ (aX)^{-3j} Ψⱼ` for `j = 2, 3, 4, 5`.** -/
theorem Psi_T1 {a b d B C X Y : F} (ha : a ≠ 0) (hX : X ≠ 0) (hD : hessDet a b d X Y ≠ 0)
    {j : ℕ} (hj : 2 ≤ j) (hj5 : j ≤ 5) :
    Psi (ta a) (tb a b) (td a b d) (tB a B) (tC a b B C) (tX X) Y j =
      (-1) ^ j * (a⁻¹ * X⁻¹) ^ (3 * j) * Psi a b d B C X Y j := by
  have hD' := hessDet_T1_ne ha hX hD
  have hvO := wO_UVal a b d B C X Y
  have hvS := wS_UVal ha b d B C Y (X := X)
  have hdeg := univ5_split.1
  have h4 := t1Chk_le4
  simp only [Bool.and_eq_true] at h4
  obtain ⟨⟨⟨-, h42⟩, h43⟩, h44⟩ := h4
  rcases (show j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl
  · have e := t1_part ha hX (b := b) (d := d) (B := B) (C := C) (Y := Y) h42
    rw [eval_lit (j := 2) (by simp), eval_lit (j := 2) (by simp),
      eval_Psi5 _ hvS hD' hdeg (j := 2) (by norm_num) (by norm_num),
      eval_Psi5 _ hvO hD hdeg (j := 2) (by norm_num) (by norm_num)] at e
    exact e
  · have e := t1_part ha hX (b := b) (d := d) (B := B) (C := C) (Y := Y) h43
    rw [eval_lit (j := 3) (by simp), eval_lit (j := 3) (by simp),
      eval_Psi5 _ hvS hD' hdeg (j := 3) (by norm_num) (by norm_num),
      eval_Psi5 _ hvO hD hdeg (j := 3) (by norm_num) (by norm_num)] at e
    exact e
  · have e := t1_part ha hX (b := b) (d := d) (B := B) (C := C) (Y := Y) h44
    rw [eval_lit (j := 4) (by simp), eval_lit (j := 4) (by simp),
      eval_Psi5 _ hvS hD' hdeg (j := 4) (by norm_num) (by norm_num),
      eval_Psi5 _ hvO hD hdeg (j := 4) (by norm_num) (by norm_num)] at e
    exact e
  · rw [← eval_Psi5 _ hvS hD' hdeg (j := 5) (by norm_num) (by norm_num),
      ← eval_Psi5 _ hvO hD hdeg (j := 5) (by norm_num) (by norm_num), eval_parts, eval_parts,
      t1_part ha hX t1Chk5_1, t1_part ha hX t1Chk5_2, t1_part ha hX t1Chk5_3,
      t1_part ha hX t1Chk5_4, t1_part ha hX t1Chk5_5]
    ring

/-- **`Ψ₁' = -(aX)⁻³ Ψ₁ + D'³ (1/24 - B²/(2a))`.** -/
theorem Psi_T1_one {a b d B C X Y : F} (ha : a ≠ 0) (hX : X ≠ 0) (hD : hessDet a b d X Y ≠ 0) :
    Psi (ta a) (tb a b) (td a b d) (tB a B) (tC a b B C) (tX X) Y 1 =
      -(a⁻¹ * X⁻¹) ^ 3 * Psi a b d B C X Y 1 +
        hessDet (ta a) (tb a b) (td a b d) (tX X) Y ^ 3 * (1 / 24 - B ^ 2 / (2 * a)) := by
  have hD' := hessDet_T1_ne ha hX hD
  have hvO := wO_UVal a b d B C X Y
  have hvS := wS_UVal ha b d B C Y (X := X)
  have hdeg := univ5_split.1
  have h4 := t1Chk_le4
  simp only [Bool.and_eq_true] at h4
  obtain ⟨⟨⟨h41, -⟩, -⟩, -⟩ := h4
  have e := t1_part1 ha hX (b := b) (d := d) (B := B) (C := C) (Y := Y) h41
  rw [eval_lit (j := 1) (by simp), eval_lit (j := 1) (by simp),
    eval_Psi5 _ hvS hD' hdeg (j := 1) (by norm_num) (by norm_num),
    eval_Psi5 _ hvO hD hdeg (j := 1) (by norm_num) (by norm_num)] at e
  exact e

/-- **Proposition 19.1 for `T₁`: `λⱼ' = λⱼ`, `j = 2, 3, 4, 5`.** -/
theorem lam_T1 {a b d B C X Y : F} (ha : a ≠ 0) (hX : X ≠ 0) (hD : hessDet a b d X Y ≠ 0)
    {j : ℕ} (hj : 2 ≤ j) (hj5 : j ≤ 5) :
    lam (ta a) (tb a b) (td a b d) (tB a B) (tC a b B C) (tX X) Y j = lam a b d B C X Y j := by
  have h := Psi_T1 (B := B) (C := C) ha hX hD hj hj5
  rw [Psi, Psi, hessDet_T1 ha hX] at h
  have hs : ((-1 : F)) ^ (3 * j) = (-1) ^ j := by
    rw [pow_mul]
    norm_num
  have e : (-(a⁻¹ * X⁻¹) * hessDet a b d X Y) ^ (3 * j) =
      (-1 : F) ^ j * (a⁻¹ * X⁻¹) ^ (3 * j) * hessDet a b d X Y ^ (3 * j) := by
    rw [mul_pow, neg_pow, hs]
  rw [e] at h
  have hK : (-1 : F) ^ j * (a⁻¹ * X⁻¹) ^ (3 * j) * hessDet a b d X Y ^ (3 * j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (mul_ne_zero (inv_ne_zero ha) (inv_ne_zero hX)))) (pow_ne_zero _ hD)
  refine mul_left_cancel₀ hK ?_
  rw [h]
  ring

/-- **Proposition 19.1 for `T₁`: `λ₁' = λ₁ - B²/(2a) + 1/24`.** -/
theorem lam_T1_one {a b d B C X Y : F} (ha : a ≠ 0) (hX : X ≠ 0) (hD : hessDet a b d X Y ≠ 0) :
    lam (ta a) (tb a b) (td a b d) (tB a B) (tC a b B C) (tX X) Y 1 =
      lam a b d B C X Y 1 - B ^ 2 / (2 * a) + 1 / 24 := by
  have h := Psi_T1_one (B := B) (C := C) ha hX hD
  have hD' := hessDet_T1_ne ha hX hD
  rw [Psi, Psi, show (3 * 1 : ℕ) = 3 from rfl] at h
  have e3 : hessDet (ta a) (tb a b) (td a b d) (tX X) Y ^ 3 =
      -(a⁻¹ * X⁻¹) ^ 3 * hessDet a b d X Y ^ 3 := by
    rw [hessDet_T1 ha hX]
    ring
  refine mul_left_cancel₀ (pow_ne_zero 3 hD') ?_
  rw [h, e3]
  ring

end T1

end NahmDR
