import Mathlib

/-!
# The residue graph at seven (Section 19.3 and Appendix B.2)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, version of
8 November 2026), Section 19.3 (p. 115) and Appendix B.2 (p. 236).

After the uniform normalization of Section 19.3, the matrix `A = (a b; b d)` is integral at 7. Its
residue `(a, b, d) ∈ 𝔽₇³` is moved by the legal moves `S, J` (always), `I` (when `Δ ≠ 0`) and `T`
(when `a ≠ 0`). A residue is *regular* when `b (a-1)(d-1)(Δ-a)(Δ-d)(Δ-a-d+1) · disc(q_A) ≠ 0`, with
the universal discriminant (B.1) of `q_A = c₃z³ + c₂z² + c₁z + c₀`. This file proves the table of
Appendix B.2:

| Set                                             | Count | Lean                       |
|-------------------------------------------------|-------|----------------------------|
| vertices                                        | 343   | `length_allV`              |
| regular vertices                                | 100   | `card_regular`             |
| vertices reaching a regular vertex              | 194   | `card_covered`, `reaches_iff` |
| uncovered: simple admissible roots              | 76    | `card_simple`              |
| uncovered: repeated admissible roots            | 22    | `card_repeated`            |
| ... of admissible polynomial degree two         | 16    | `card_repeated_deg_two`    |
| ... of admissible polynomial degree three       | 6     | `card_repeated_deg_three`  |
| uncovered: `b = 0`                              | 49    | `card_bzero`               |
| uncovered: `b ≠ 0`, `q = 0`: `(0,1,0), (1,6,1)` | 2     | `zeroCubic_eq`             |

and the reversibility of every legal edge (`T⁻¹ = J T J`, with a legal pivot).

**Representation.** An element of `𝔽₇` is its representative in `0, …, 6`, and all arithmetic is
reduced mod 7 (`add7`, `mul7`, `neg7`, `sub7`, `inv7 x = x⁵`). This keeps every finite check in
plain natural-number arithmetic, which Lean's kernel evaluates directly. (A first version over
`ZMod 7` exhausted memory during the kernel checks.)

**Method.** `Reaches v` is defined inductively: `v` is regular, or a legal move takes `v` to a vertex
that reaches. The list `coveredList` (194 residues, computed outside Lean) is a certificate: Lean
checks that each entry is regular or has a legal move into an earlier entry (so every entry
reaches), and that the complement is closed under legal moves and contains no regular vertex (so
nothing else reaches). All finite checks are `decide +kernel`; no `native_decide`.

**Strata.** Appendix B.2 classifies an uncovered residue with `b ≠ 0`, `q ≠ 0` by removing the
coordinate factors `z(bz+a)(bz+a-1)(dz+b)((d-1)z+b)` from `q` and testing the rest for a repeated
root by a gcd. Here the same test is stated by roots: a repeated admissible root is a `ρ ∈ 𝔽₇` with
`q(ρ) = q'(ρ) = 0` that is not a root of a coordinate factor. The two agree because a polynomial of
degree at most three over `𝔽₇` has its repeated roots in `𝔽₇`; a separate script checked that they
agree at all 343 residues. The admissible degree is `deg q` minus the multiplicities of the
coordinate roots.

Not formalized here: the 15 orbits of the complement, and the exact rational closure of
`{A₀, A₁}` (Section 19.3).
-/

namespace NahmDR.Graph7

/-! ## Arithmetic in `𝔽₇` on the representatives `0, …, 6` -/

def add7 (x y : ℕ) : ℕ := (x + y) % 7
def mul7 (x y : ℕ) : ℕ := x * y % 7
def neg7 (x : ℕ) : ℕ := (7 - x % 7) % 7
def sub7 (x y : ℕ) : ℕ := (x + neg7 y) % 7

/-- The inverse in `𝔽₇`, as `x⁵` (and `0 ↦ 0`). -/
def inv7 (x : ℕ) : ℕ := x ^ 5 % 7

theorem inv7_spec : ∀ x < 7, x ≠ 0 → mul7 x (inv7 x) = 1 := by decide +kernel

/-! ## Vertices and legal moves -/

/-- A matrix residue `(a, b, d)`, standing for `A = (a b; b d)` mod 7. -/
abbrev V := ℕ × ℕ × ℕ

/-- Entries are representatives `0, …, 6`. -/
abbrev valid (v : V) : Prop := v.1 < 7 ∧ v.2.1 < 7 ∧ v.2.2 < 7

/-- The 343 vertices. -/
def allV : List V :=
  (List.range 7).flatMap fun a => (List.range 7).flatMap fun b => (List.range 7).map fun d => (a, b, d)

theorem length_allV : allV.length = 343 := by decide +kernel

theorem mem_allV {v : V} (hv : valid v) : v ∈ allV := by
  obtain ⟨a, b, d⟩ := v
  obtain ⟨ha, hb, hd⟩ := hv
  simp only [allV, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨a, ha, b, hb, d, hd, rfl⟩

/-- `Δ = ad - b²`. -/
def det (v : V) : ℕ := sub7 (mul7 v.1 v.2.2) (mul7 v.2.1 v.2.1)

/-- `S(a, b, d) = (d, b, a)`. -/
def moveS (v : V) : V := (v.2.2, v.2.1, v.1)

/-- `J(a, b, d) = (1 - a, -b, 1 - d)`. -/
def moveJ (v : V) : V := (sub7 1 v.1, neg7 v.2.1, sub7 1 v.2.2)

/-- `I(a, b, d) = (d/Δ, -b/Δ, a/Δ)`, legal when `Δ ≠ 0`. -/
def moveI (v : V) : V :=
  (mul7 v.2.2 (inv7 (det v)), mul7 (neg7 v.2.1) (inv7 (det v)), mul7 v.1 (inv7 (det v)))

/-- `T(a, b, d) = (1 - a⁻¹, -b/a, Δ/a)`, legal when `a ≠ 0`. -/
def moveT (v : V) : V :=
  (sub7 1 (inv7 v.1), mul7 (neg7 v.2.1) (inv7 v.1), mul7 (det v) (inv7 v.1))

/-- The legal moves out of `v`. -/
def outs (v : V) : List V :=
  [moveS v, moveJ v] ++ (if det v ≠ 0 then [moveI v] else []) ++
    (if v.1 ≠ 0 then [moveT v] else [])

theorem outs_valid : ∀ v ∈ allV, ∀ w ∈ outs v, valid w := by decide +kernel

/-! ## The cubic `q_A` and regular residues -/

def c3 (v : V) : ℕ := mul7 v.2.2 (sub7 v.2.2 1)
def c2 (v : V) : ℕ := mul7 v.2.1 (sub7 (add7 v.2.1 (mul7 2 v.2.2)) 1)
def c1 (v : V) : ℕ := mul7 v.2.1 (add7 (sub7 (mul7 2 v.1) 1) v.2.1)
def c0 (v : V) : ℕ := mul7 v.1 (sub7 v.1 1)

/-- The universal discriminant (B.1) of `c₃z³ + c₂z² + c₁z + c₀`, keeping the formal degree three:
`c₂²c₁² + 18c₃c₂c₁c₀ − (4c₃c₁³ + 4c₂³c₀ + 27c₃²c₀²)` mod 7. -/
def disc (v : V) : ℕ :=
  sub7 (add7 (c2 v ^ 2 * c1 v ^ 2) (18 * c3 v * c2 v * c1 v * c0 v))
    (add7 (4 * c3 v * c1 v ^ 3) (add7 (4 * c2 v ^ 3 * c0 v) (27 * c3 v ^ 2 * c0 v ^ 2)))

/-- Regular residues: `b (a-1)(d-1)(Δ-a)(Δ-d)(Δ-a-d+1) D ≠ 0` mod 7. -/
abbrev regular (v : V) : Prop :=
  mul7 (mul7 (mul7 (mul7 (mul7 (mul7 v.2.1 (sub7 v.1 1)) (sub7 v.2.2 1)) (sub7 (det v) v.1))
    (sub7 (det v) v.2.2)) (add7 (sub7 (sub7 (det v) v.1) v.2.2) 1)) (disc v) ≠ 0

/-- `v` reaches a regular residue by a word of legal moves. -/
inductive Reaches : V → Prop
  | base {v : V} : regular v → Reaches v
  | step {v w : V} : w ∈ outs v → Reaches w → Reaches v

/-! ## The certificate -/

/-- The 194 residues that reach a regular one, in an order in which each is regular or has a
legal move into an earlier one. -/
def coveredList : List V := [
  (0, 2, 0), (0, 2, 5), (0, 2, 6), (0, 3, 0), (0, 3, 2), (0, 3, 3), (0, 3, 4), (0, 4, 0),
  (0, 4, 2), (0, 4, 4), (0, 5, 0), (0, 5, 2), (0, 5, 5), (0, 5, 6), (0, 6, 2), (0, 6, 3),
  (0, 6, 4), (0, 6, 5), (2, 1, 3), (2, 1, 4), (2, 1, 6), (2, 2, 2), (2, 3, 0), (2, 3, 4),
  (2, 3, 5), (2, 3, 6), (2, 4, 0), (2, 4, 4), (2, 4, 5), (2, 4, 6), (2, 5, 0), (2, 6, 0),
  (2, 6, 3), (2, 6, 4), (2, 6, 6), (3, 1, 2), (3, 1, 3), (3, 2, 4), (3, 2, 5), (3, 3, 0),
  (3, 3, 3), (3, 3, 5), (3, 3, 6), (3, 4, 5), (3, 4, 6), (3, 5, 4), (3, 5, 5), (3, 5, 6),
  (3, 6, 0), (3, 6, 2), (3, 6, 3), (4, 1, 2), (4, 2, 3), (4, 2, 4), (4, 2, 5), (4, 3, 0),
  (4, 3, 2), (4, 3, 6), (4, 4, 0), (4, 4, 2), (4, 4, 6), (4, 5, 3), (4, 5, 4), (4, 5, 5),
  (4, 6, 0), (4, 6, 2), (5, 1, 5), (5, 1, 6), (5, 2, 0), (5, 2, 3), (5, 2, 4), (5, 3, 2),
  (5, 3, 3), (5, 3, 6), (5, 4, 2), (5, 4, 3), (5, 4, 6), (5, 5, 0), (5, 5, 3), (5, 5, 4),
  (5, 5, 5), (5, 6, 0), (5, 6, 5), (5, 6, 6), (6, 1, 2), (6, 1, 5), (6, 2, 0), (6, 3, 2),
  (6, 3, 3), (6, 3, 4), (6, 3, 5), (6, 4, 2), (6, 4, 3), (6, 4, 4), (6, 4, 5), (6, 5, 0),
  (6, 5, 3), (6, 6, 2), (6, 6, 5), (6, 6, 6), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 1, 6),
  (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 6), (1, 3, 1), (1, 3, 2), (1, 3, 4),
  (1, 3, 6), (1, 4, 1), (1, 4, 2), (1, 4, 4), (1, 4, 5), (1, 4, 6), (1, 5, 1), (1, 5, 2),
  (1, 5, 3), (1, 5, 4), (2, 1, 2), (2, 2, 1), (2, 2, 4), (2, 2, 5), (2, 3, 1), (2, 3, 2),
  (2, 3, 3), (2, 4, 1), (2, 4, 2), (2, 4, 3), (2, 5, 1), (2, 5, 4), (3, 1, 1), (3, 1, 6),
  (3, 2, 1), (3, 2, 3), (3, 3, 2), (3, 4, 2), (3, 4, 4), (3, 5, 1), (3, 5, 2), (3, 6, 4),
  (3, 6, 6), (4, 1, 1), (4, 1, 5), (4, 1, 6), (4, 2, 1), (4, 2, 2), (4, 2, 6), (4, 3, 1),
  (4, 3, 5), (4, 4, 1), (4, 4, 3), (4, 5, 0), (4, 5, 1), (4, 5, 2), (4, 5, 6), (4, 6, 3),
  (4, 6, 6), (5, 1, 1), (5, 1, 2), (5, 1, 4), (5, 2, 2), (5, 2, 6), (5, 3, 4), (5, 4, 1),
  (5, 4, 5), (5, 6, 2), (6, 1, 1), (6, 1, 3), (6, 1, 4), (6, 2, 1), (6, 2, 4), (6, 2, 5),
  (6, 3, 0), (6, 3, 1), (6, 3, 6), (6, 4, 0), (6, 4, 1), (6, 4, 6), (6, 5, 4), (6, 5, 6),
  (6, 6, 3), (6, 6, 4), (0, 2, 4), (0, 3, 6), (0, 4, 6), (0, 5, 4), (2, 1, 5), (2, 5, 3),
  (2, 6, 5), (4, 2, 0)]

/-- Each vertex is regular or has a legal move into the vertices already seen. -/
def certOK : List V → List V → Bool
  | _, [] => true
  | seen, v :: rest =>
    (decide (regular v) || (outs v).any (fun w => decide (w ∈ seen))) && certOK (v :: seen) rest

theorem certOK_sound : ∀ (rest seen : List V), (∀ u ∈ seen, Reaches u) →
    certOK seen rest = true → ∀ v ∈ rest, Reaches v
  | [], _, _, _ => by simp
  | v :: rest, seen, hseen, h => by
    simp only [certOK, Bool.and_eq_true] at h
    obtain ⟨hv, hrest⟩ := h
    have hv' : Reaches v := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hv
      rcases hv with hreg | ⟨w, hw, hws⟩
      · exact Reaches.base hreg
      · exact Reaches.step hw (hseen w (by simpa using hws))
    have hseen' : ∀ u ∈ v :: seen, Reaches u := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hv'
      · exact hseen u hu
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hv'
    · exact certOK_sound rest (v :: seen) hseen' hrest u hu

theorem certOK_coveredList : certOK [] coveredList = true := by decide +kernel

/-- Outside the certificate there is no regular residue and no legal move back into it. -/
theorem uncovered_closed :
    ∀ v ∈ allV, v ∉ coveredList → ¬ regular v ∧ ∀ w ∈ outs v, w ∉ coveredList := by
  decide +kernel

theorem reaches_of_mem {v : V} (hv : v ∈ coveredList) : Reaches v :=
  certOK_sound coveredList [] (by simp) certOK_coveredList v hv

theorem mem_of_reaches : ∀ {v : V}, Reaches v → valid v → v ∈ coveredList := by
  intro v h
  induction h with
  | @base v hreg =>
    intro hv
    by_contra hc
    exact (uncovered_closed v (mem_allV hv) hc).1 hreg
  | @step v w hw _ ih =>
    intro hv
    by_contra hc
    exact (uncovered_closed v (mem_allV hv) hc).2 w hw
      (ih (outs_valid v (mem_allV hv) w hw))

/-- A residue reaches a regular residue exactly when it is in the certificate. -/
theorem reaches_iff {v : V} (hv : valid v) : Reaches v ↔ v ∈ coveredList :=
  ⟨fun h => mem_of_reaches h hv, reaches_of_mem⟩

/-! ## Reversibility of the legal moves -/

theorem moveS_moveS : ∀ v ∈ allV, moveS (moveS v) = v := by decide +kernel

theorem moveJ_moveJ : ∀ v ∈ allV, moveJ (moveJ v) = v := by decide +kernel

theorem moveI_moveI : ∀ v ∈ allV, det v ≠ 0 → det (moveI v) ≠ 0 ∧ moveI (moveI v) = v := by
  decide +kernel

/-- `T⁻¹ = J T J`, and the middle `T` is legal. -/
theorem moveT_inverse :
    ∀ v ∈ allV, v.1 ≠ 0 → (moveJ (moveT v)).1 ≠ 0 ∧ moveJ (moveT (moveJ (moveT v))) = v := by
  decide +kernel

/-! ## The strata of the complement -/

/-- `q_A(z)`. -/
def qEval (v : V) (z : ℕ) : ℕ := (c3 v * z ^ 3 + c2 v * z ^ 2 + c1 v * z + c0 v) % 7

/-- `q_A'(z)`. -/
def qDeriv (v : V) (z : ℕ) : ℕ := (3 * c3 v * z ^ 2 + 2 * c2 v * z + c1 v) % 7

/-- `q_A''(z)`. -/
def qDeriv2 (v : V) (z : ℕ) : ℕ := (6 * c3 v * z + 2 * c2 v) % 7

/-- The coordinate factors `z (bz + a)(bz + a - 1)(dz + b)((d - 1)z + b)` (with `-1 ≡ 6`). -/
def coordFactor (v : V) (z : ℕ) : ℕ :=
  z * (v.2.1 * z + v.1) * (v.2.1 * z + v.1 + 6) * (v.2.2 * z + v.2.1) * ((v.2.2 + 6) * z + v.2.1) % 7

/-- `q_A = 0` identically. -/
abbrev qZero (v : V) : Prop := c3 v = 0 ∧ c2 v = 0 ∧ c1 v = 0 ∧ c0 v = 0

/-- A repeated admissible root: a double root of `q_A` in `𝔽₇` that is not a coordinate root. -/
abbrev repeatedAdm (v : V) : Prop :=
  ∃ z < 7, coordFactor v z ≠ 0 ∧ qEval v z = 0 ∧ qDeriv v z = 0

/-- Multiplicity of `z` as a root of `q_A` (for `q_A ≠ 0`, degree at most three). -/
def mult (v : V) (z : ℕ) : ℕ :=
  if qEval v z ≠ 0 then 0 else if qDeriv v z ≠ 0 then 1 else if qDeriv2 v z ≠ 0 then 2 else 3

/-- The actual degree of `q_A`. -/
def qDeg (v : V) : ℕ :=
  if c3 v ≠ 0 then 3 else if c2 v ≠ 0 then 2 else if c1 v ≠ 0 then 1 else 0

/-- Degree of the admissible part: `deg q_A` minus the multiplicities of the coordinate roots. -/
def admDeg (v : V) : ℕ :=
  qDeg v - (((List.range 7).filter fun z => coordFactor v z = 0).map (mult v)).sum

abbrev bZeroStratum (v : V) : Prop := v.2.1 = 0
abbrev zeroCubicStratum (v : V) : Prop := v.2.1 ≠ 0 ∧ qZero v
abbrev repeatedStratum (v : V) : Prop := v.2.1 ≠ 0 ∧ ¬ qZero v ∧ repeatedAdm v
abbrev simpleStratum (v : V) : Prop := v.2.1 ≠ 0 ∧ ¬ qZero v ∧ ¬ repeatedAdm v

/-! ## The table of Appendix B.2 -/

theorem card_regular : (allV.filter fun v => decide (regular v)).length = 100 := by decide +kernel

theorem card_covered : (allV.filter fun v => decide (v ∈ coveredList)).length = 194 := by
  decide +kernel

theorem card_uncovered : (allV.filter fun v => decide (v ∉ coveredList)).length = 149 := by
  decide +kernel

theorem card_simple :
    (allV.filter fun v => decide (v ∉ coveredList ∧ simpleStratum v)).length = 76 := by
  decide +kernel

theorem card_repeated :
    (allV.filter fun v => decide (v ∉ coveredList ∧ repeatedStratum v)).length = 22 := by
  decide +kernel

theorem card_repeated_deg_two :
    (allV.filter fun v => decide (v ∉ coveredList ∧ repeatedStratum v ∧ admDeg v = 2)).length
      = 16 := by
  decide +kernel

theorem card_repeated_deg_three :
    (allV.filter fun v => decide (v ∉ coveredList ∧ repeatedStratum v ∧ admDeg v = 3)).length
      = 6 := by
  decide +kernel

theorem card_bzero :
    (allV.filter fun v => decide (v ∉ coveredList ∧ bZeroStratum v)).length = 49 := by
  decide +kernel

theorem zeroCubic_eq :
    allV.filter (fun v => decide (v ∉ coveredList ∧ zeroCubicStratum v)) = [(0, 1, 0), (1, 6, 1)] := by
  decide +kernel

/-- Every residue lies in exactly one of the four strata (by the definitions alone). -/
theorem strata_partition (v : V) :
    (bZeroStratum v ∨ zeroCubicStratum v ∨ repeatedStratum v ∨ simpleStratum v) ∧
    ¬ (bZeroStratum v ∧ zeroCubicStratum v) ∧ ¬ (bZeroStratum v ∧ repeatedStratum v) ∧
    ¬ (bZeroStratum v ∧ simpleStratum v) ∧ ¬ (zeroCubicStratum v ∧ repeatedStratum v) ∧
    ¬ (zeroCubicStratum v ∧ simpleStratum v) ∧ ¬ (repeatedStratum v ∧ simpleStratum v) := by
  unfold bZeroStratum zeroCubicStratum repeatedStratum simpleStratum
  generalize qZero v = Q
  generalize repeatedAdm v = R
  generalize v.2.1 = b
  tauto

/-- Every residue with `b = 0` is uncovered: `b = 0` is preserved by the moves and is not regular. -/
theorem bzero_uncovered : ∀ v ∈ allV, v.2.1 = 0 → v ∉ coveredList := by decide +kernel

end NahmDR.Graph7
