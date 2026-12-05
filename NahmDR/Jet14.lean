import Mathlib

/-!
# Second-order jets in five nilpotent symbols (Section 14, the census ring)

`J5 B` is `B[ε₀, …, ε₄]/(ε)³`: an element is `c + Σ lᵢ εᵢ + Σ_{i ≤ j} q_{ij} εᵢεⱼ`. If `343 = 0`
in `B`, evaluation at `εᵢ ↦ 7uᵢ` is a ring homomorphism `J5 B →+* B` (`ev`), since a product of
three symbols maps to a multiple of `343`. The census computes once in `J5 B`, with the second
digits of the five parameters as the symbols, instead of once for each of the `7⁵` values.
The ring structure is `CommRing.ofMinimalAxioms`; every field is plain data.
-/

namespace NahmDR.Jet14

/-- `c + Σ lᵢ εᵢ + Σ_{i ≤ j} q_{ij} εᵢεⱼ`. -/
@[ext]
structure J5 (B : Type*) where
  c : B
  l0 : B
  l1 : B
  l2 : B
  l3 : B
  l4 : B
  q00 : B
  q01 : B
  q02 : B
  q03 : B
  q04 : B
  q11 : B
  q12 : B
  q13 : B
  q14 : B
  q22 : B
  q23 : B
  q24 : B
  q33 : B
  q34 : B
  q44 : B

namespace J5

variable {B : Type*} [CommRing B]

instance : Zero (J5 B) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One (J5 B) := ⟨⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add (J5 B) := ⟨fun x y => ⟨x.c + y.c, x.l0 + y.l0, x.l1 + y.l1, x.l2 + y.l2, x.l3 + y.l3, x.l4 + y.l4, x.q00 + y.q00, x.q01 + y.q01, x.q02 + y.q02, x.q03 + y.q03, x.q04 + y.q04, x.q11 + y.q11, x.q12 + y.q12, x.q13 + y.q13, x.q14 + y.q14, x.q22 + y.q22, x.q23 + y.q23, x.q24 + y.q24, x.q33 + y.q33, x.q34 + y.q34, x.q44 + y.q44⟩⟩
instance : Neg (J5 B) := ⟨fun x => ⟨-x.c, -x.l0, -x.l1, -x.l2, -x.l3, -x.l4, -x.q00, -x.q01, -x.q02, -x.q03, -x.q04, -x.q11, -x.q12, -x.q13, -x.q14, -x.q22, -x.q23, -x.q24, -x.q33, -x.q34, -x.q44⟩⟩
instance : Mul (J5 B) := ⟨fun x y => ⟨x.c * y.c, x.c * y.l0 + y.c * x.l0, x.c * y.l1 + y.c * x.l1, x.c * y.l2 + y.c * x.l2, x.c * y.l3 + y.c * x.l3, x.c * y.l4 + y.c * x.l4, x.c * y.q00 + y.c * x.q00 + x.l0 * y.l0, x.c * y.q01 + y.c * x.q01 + x.l0 * y.l1 + x.l1 * y.l0, x.c * y.q02 + y.c * x.q02 + x.l0 * y.l2 + x.l2 * y.l0, x.c * y.q03 + y.c * x.q03 + x.l0 * y.l3 + x.l3 * y.l0, x.c * y.q04 + y.c * x.q04 + x.l0 * y.l4 + x.l4 * y.l0, x.c * y.q11 + y.c * x.q11 + x.l1 * y.l1, x.c * y.q12 + y.c * x.q12 + x.l1 * y.l2 + x.l2 * y.l1, x.c * y.q13 + y.c * x.q13 + x.l1 * y.l3 + x.l3 * y.l1, x.c * y.q14 + y.c * x.q14 + x.l1 * y.l4 + x.l4 * y.l1, x.c * y.q22 + y.c * x.q22 + x.l2 * y.l2, x.c * y.q23 + y.c * x.q23 + x.l2 * y.l3 + x.l3 * y.l2, x.c * y.q24 + y.c * x.q24 + x.l2 * y.l4 + x.l4 * y.l2, x.c * y.q33 + y.c * x.q33 + x.l3 * y.l3, x.c * y.q34 + y.c * x.q34 + x.l3 * y.l4 + x.l4 * y.l3, x.c * y.q44 + y.c * x.q44 + x.l4 * y.l4⟩⟩

@[simp] theorem zero_c : (0 : J5 B).c = 0 := rfl
@[simp] theorem one_c : (1 : J5 B).c = 1 := rfl
@[simp] theorem add_c (x y : J5 B) : (x + y).c = x.c + y.c := rfl
@[simp] theorem neg_c (x : J5 B) : (-x).c = -x.c := rfl
@[simp] theorem mul_c (x y : J5 B) : (x * y).c = x.c * y.c := rfl
@[simp] theorem zero_l0 : (0 : J5 B).l0 = 0 := rfl
@[simp] theorem one_l0 : (1 : J5 B).l0 = 0 := rfl
@[simp] theorem add_l0 (x y : J5 B) : (x + y).l0 = x.l0 + y.l0 := rfl
@[simp] theorem neg_l0 (x : J5 B) : (-x).l0 = -x.l0 := rfl
@[simp] theorem mul_l0 (x y : J5 B) : (x * y).l0 = x.c * y.l0 + y.c * x.l0 := rfl
@[simp] theorem zero_l1 : (0 : J5 B).l1 = 0 := rfl
@[simp] theorem one_l1 : (1 : J5 B).l1 = 0 := rfl
@[simp] theorem add_l1 (x y : J5 B) : (x + y).l1 = x.l1 + y.l1 := rfl
@[simp] theorem neg_l1 (x : J5 B) : (-x).l1 = -x.l1 := rfl
@[simp] theorem mul_l1 (x y : J5 B) : (x * y).l1 = x.c * y.l1 + y.c * x.l1 := rfl
@[simp] theorem zero_l2 : (0 : J5 B).l2 = 0 := rfl
@[simp] theorem one_l2 : (1 : J5 B).l2 = 0 := rfl
@[simp] theorem add_l2 (x y : J5 B) : (x + y).l2 = x.l2 + y.l2 := rfl
@[simp] theorem neg_l2 (x : J5 B) : (-x).l2 = -x.l2 := rfl
@[simp] theorem mul_l2 (x y : J5 B) : (x * y).l2 = x.c * y.l2 + y.c * x.l2 := rfl
@[simp] theorem zero_l3 : (0 : J5 B).l3 = 0 := rfl
@[simp] theorem one_l3 : (1 : J5 B).l3 = 0 := rfl
@[simp] theorem add_l3 (x y : J5 B) : (x + y).l3 = x.l3 + y.l3 := rfl
@[simp] theorem neg_l3 (x : J5 B) : (-x).l3 = -x.l3 := rfl
@[simp] theorem mul_l3 (x y : J5 B) : (x * y).l3 = x.c * y.l3 + y.c * x.l3 := rfl
@[simp] theorem zero_l4 : (0 : J5 B).l4 = 0 := rfl
@[simp] theorem one_l4 : (1 : J5 B).l4 = 0 := rfl
@[simp] theorem add_l4 (x y : J5 B) : (x + y).l4 = x.l4 + y.l4 := rfl
@[simp] theorem neg_l4 (x : J5 B) : (-x).l4 = -x.l4 := rfl
@[simp] theorem mul_l4 (x y : J5 B) : (x * y).l4 = x.c * y.l4 + y.c * x.l4 := rfl
@[simp] theorem zero_q00 : (0 : J5 B).q00 = 0 := rfl
@[simp] theorem one_q00 : (1 : J5 B).q00 = 0 := rfl
@[simp] theorem add_q00 (x y : J5 B) : (x + y).q00 = x.q00 + y.q00 := rfl
@[simp] theorem neg_q00 (x : J5 B) : (-x).q00 = -x.q00 := rfl
@[simp] theorem mul_q00 (x y : J5 B) : (x * y).q00 = x.c * y.q00 + y.c * x.q00 + x.l0 * y.l0 := rfl
@[simp] theorem zero_q01 : (0 : J5 B).q01 = 0 := rfl
@[simp] theorem one_q01 : (1 : J5 B).q01 = 0 := rfl
@[simp] theorem add_q01 (x y : J5 B) : (x + y).q01 = x.q01 + y.q01 := rfl
@[simp] theorem neg_q01 (x : J5 B) : (-x).q01 = -x.q01 := rfl
@[simp] theorem mul_q01 (x y : J5 B) : (x * y).q01 = x.c * y.q01 + y.c * x.q01 + x.l0 * y.l1 + x.l1 * y.l0 := rfl
@[simp] theorem zero_q02 : (0 : J5 B).q02 = 0 := rfl
@[simp] theorem one_q02 : (1 : J5 B).q02 = 0 := rfl
@[simp] theorem add_q02 (x y : J5 B) : (x + y).q02 = x.q02 + y.q02 := rfl
@[simp] theorem neg_q02 (x : J5 B) : (-x).q02 = -x.q02 := rfl
@[simp] theorem mul_q02 (x y : J5 B) : (x * y).q02 = x.c * y.q02 + y.c * x.q02 + x.l0 * y.l2 + x.l2 * y.l0 := rfl
@[simp] theorem zero_q03 : (0 : J5 B).q03 = 0 := rfl
@[simp] theorem one_q03 : (1 : J5 B).q03 = 0 := rfl
@[simp] theorem add_q03 (x y : J5 B) : (x + y).q03 = x.q03 + y.q03 := rfl
@[simp] theorem neg_q03 (x : J5 B) : (-x).q03 = -x.q03 := rfl
@[simp] theorem mul_q03 (x y : J5 B) : (x * y).q03 = x.c * y.q03 + y.c * x.q03 + x.l0 * y.l3 + x.l3 * y.l0 := rfl
@[simp] theorem zero_q04 : (0 : J5 B).q04 = 0 := rfl
@[simp] theorem one_q04 : (1 : J5 B).q04 = 0 := rfl
@[simp] theorem add_q04 (x y : J5 B) : (x + y).q04 = x.q04 + y.q04 := rfl
@[simp] theorem neg_q04 (x : J5 B) : (-x).q04 = -x.q04 := rfl
@[simp] theorem mul_q04 (x y : J5 B) : (x * y).q04 = x.c * y.q04 + y.c * x.q04 + x.l0 * y.l4 + x.l4 * y.l0 := rfl
@[simp] theorem zero_q11 : (0 : J5 B).q11 = 0 := rfl
@[simp] theorem one_q11 : (1 : J5 B).q11 = 0 := rfl
@[simp] theorem add_q11 (x y : J5 B) : (x + y).q11 = x.q11 + y.q11 := rfl
@[simp] theorem neg_q11 (x : J5 B) : (-x).q11 = -x.q11 := rfl
@[simp] theorem mul_q11 (x y : J5 B) : (x * y).q11 = x.c * y.q11 + y.c * x.q11 + x.l1 * y.l1 := rfl
@[simp] theorem zero_q12 : (0 : J5 B).q12 = 0 := rfl
@[simp] theorem one_q12 : (1 : J5 B).q12 = 0 := rfl
@[simp] theorem add_q12 (x y : J5 B) : (x + y).q12 = x.q12 + y.q12 := rfl
@[simp] theorem neg_q12 (x : J5 B) : (-x).q12 = -x.q12 := rfl
@[simp] theorem mul_q12 (x y : J5 B) : (x * y).q12 = x.c * y.q12 + y.c * x.q12 + x.l1 * y.l2 + x.l2 * y.l1 := rfl
@[simp] theorem zero_q13 : (0 : J5 B).q13 = 0 := rfl
@[simp] theorem one_q13 : (1 : J5 B).q13 = 0 := rfl
@[simp] theorem add_q13 (x y : J5 B) : (x + y).q13 = x.q13 + y.q13 := rfl
@[simp] theorem neg_q13 (x : J5 B) : (-x).q13 = -x.q13 := rfl
@[simp] theorem mul_q13 (x y : J5 B) : (x * y).q13 = x.c * y.q13 + y.c * x.q13 + x.l1 * y.l3 + x.l3 * y.l1 := rfl
@[simp] theorem zero_q14 : (0 : J5 B).q14 = 0 := rfl
@[simp] theorem one_q14 : (1 : J5 B).q14 = 0 := rfl
@[simp] theorem add_q14 (x y : J5 B) : (x + y).q14 = x.q14 + y.q14 := rfl
@[simp] theorem neg_q14 (x : J5 B) : (-x).q14 = -x.q14 := rfl
@[simp] theorem mul_q14 (x y : J5 B) : (x * y).q14 = x.c * y.q14 + y.c * x.q14 + x.l1 * y.l4 + x.l4 * y.l1 := rfl
@[simp] theorem zero_q22 : (0 : J5 B).q22 = 0 := rfl
@[simp] theorem one_q22 : (1 : J5 B).q22 = 0 := rfl
@[simp] theorem add_q22 (x y : J5 B) : (x + y).q22 = x.q22 + y.q22 := rfl
@[simp] theorem neg_q22 (x : J5 B) : (-x).q22 = -x.q22 := rfl
@[simp] theorem mul_q22 (x y : J5 B) : (x * y).q22 = x.c * y.q22 + y.c * x.q22 + x.l2 * y.l2 := rfl
@[simp] theorem zero_q23 : (0 : J5 B).q23 = 0 := rfl
@[simp] theorem one_q23 : (1 : J5 B).q23 = 0 := rfl
@[simp] theorem add_q23 (x y : J5 B) : (x + y).q23 = x.q23 + y.q23 := rfl
@[simp] theorem neg_q23 (x : J5 B) : (-x).q23 = -x.q23 := rfl
@[simp] theorem mul_q23 (x y : J5 B) : (x * y).q23 = x.c * y.q23 + y.c * x.q23 + x.l2 * y.l3 + x.l3 * y.l2 := rfl
@[simp] theorem zero_q24 : (0 : J5 B).q24 = 0 := rfl
@[simp] theorem one_q24 : (1 : J5 B).q24 = 0 := rfl
@[simp] theorem add_q24 (x y : J5 B) : (x + y).q24 = x.q24 + y.q24 := rfl
@[simp] theorem neg_q24 (x : J5 B) : (-x).q24 = -x.q24 := rfl
@[simp] theorem mul_q24 (x y : J5 B) : (x * y).q24 = x.c * y.q24 + y.c * x.q24 + x.l2 * y.l4 + x.l4 * y.l2 := rfl
@[simp] theorem zero_q33 : (0 : J5 B).q33 = 0 := rfl
@[simp] theorem one_q33 : (1 : J5 B).q33 = 0 := rfl
@[simp] theorem add_q33 (x y : J5 B) : (x + y).q33 = x.q33 + y.q33 := rfl
@[simp] theorem neg_q33 (x : J5 B) : (-x).q33 = -x.q33 := rfl
@[simp] theorem mul_q33 (x y : J5 B) : (x * y).q33 = x.c * y.q33 + y.c * x.q33 + x.l3 * y.l3 := rfl
@[simp] theorem zero_q34 : (0 : J5 B).q34 = 0 := rfl
@[simp] theorem one_q34 : (1 : J5 B).q34 = 0 := rfl
@[simp] theorem add_q34 (x y : J5 B) : (x + y).q34 = x.q34 + y.q34 := rfl
@[simp] theorem neg_q34 (x : J5 B) : (-x).q34 = -x.q34 := rfl
@[simp] theorem mul_q34 (x y : J5 B) : (x * y).q34 = x.c * y.q34 + y.c * x.q34 + x.l3 * y.l4 + x.l4 * y.l3 := rfl
@[simp] theorem zero_q44 : (0 : J5 B).q44 = 0 := rfl
@[simp] theorem one_q44 : (1 : J5 B).q44 = 0 := rfl
@[simp] theorem add_q44 (x y : J5 B) : (x + y).q44 = x.q44 + y.q44 := rfl
@[simp] theorem neg_q44 (x : J5 B) : (-x).q44 = -x.q44 := rfl
@[simp] theorem mul_q44 (x y : J5 B) : (x * y).q44 = x.c * y.q44 + y.c * x.q44 + x.l4 * y.l4 := rfl

instance instCommRing : CommRing (J5 B) :=
  CommRing.ofMinimalAxioms
    (fun a b c => by ext <;> simp only [add_c, add_l0, add_l1, add_l2, add_l3, add_l4,
      add_q00, add_q01, add_q02, add_q03, add_q04, add_q11, add_q12, add_q13, add_q14, add_q22, add_q23, add_q24, add_q33, add_q34, add_q44] <;> ring)
    (fun a => by ext <;> simp only [zero_c, zero_l0, zero_l1, zero_l2, zero_l3, zero_l4, zero_q00, zero_q01, zero_q02, zero_q03, zero_q04, zero_q11, zero_q12, zero_q13, zero_q14, zero_q22, zero_q23, zero_q24, zero_q33, zero_q34, zero_q44, one_c, one_l0, one_l1, one_l2, one_l3, one_l4, one_q00, one_q01, one_q02, one_q03, one_q04, one_q11, one_q12, one_q13, one_q14, one_q22, one_q23, one_q24, one_q33, one_q34, one_q44, add_c, add_l0, add_l1, add_l2, add_l3, add_l4, add_q00, add_q01, add_q02, add_q03, add_q04, add_q11, add_q12, add_q13, add_q14, add_q22, add_q23, add_q24, add_q33, add_q34, add_q44, neg_c, neg_l0, neg_l1, neg_l2, neg_l3, neg_l4, neg_q00, neg_q01, neg_q02, neg_q03, neg_q04, neg_q11, neg_q12, neg_q13, neg_q14, neg_q22, neg_q23, neg_q24, neg_q33, neg_q34, neg_q44, mul_c, mul_l0, mul_l1, mul_l2, mul_l3, mul_l4, mul_q00, mul_q01, mul_q02, mul_q03, mul_q04, mul_q11, mul_q12, mul_q13, mul_q14, mul_q22, mul_q23, mul_q24, mul_q33, mul_q34, mul_q44] <;> ring)
    (fun a => by ext <;> simp only [zero_c, zero_l0, zero_l1, zero_l2, zero_l3, zero_l4, zero_q00, zero_q01, zero_q02, zero_q03, zero_q04, zero_q11, zero_q12, zero_q13, zero_q14, zero_q22, zero_q23, zero_q24, zero_q33, zero_q34, zero_q44, one_c, one_l0, one_l1, one_l2, one_l3, one_l4, one_q00, one_q01, one_q02, one_q03, one_q04, one_q11, one_q12, one_q13, one_q14, one_q22, one_q23, one_q24, one_q33, one_q34, one_q44, add_c, add_l0, add_l1, add_l2, add_l3, add_l4, add_q00, add_q01, add_q02, add_q03, add_q04, add_q11, add_q12, add_q13, add_q14, add_q22, add_q23, add_q24, add_q33, add_q34, add_q44, neg_c, neg_l0, neg_l1, neg_l2, neg_l3, neg_l4, neg_q00, neg_q01, neg_q02, neg_q03, neg_q04, neg_q11, neg_q12, neg_q13, neg_q14, neg_q22, neg_q23, neg_q24, neg_q33, neg_q34, neg_q44, mul_c, mul_l0, mul_l1, mul_l2, mul_l3, mul_l4, mul_q00, mul_q01, mul_q02, mul_q03, mul_q04, mul_q11, mul_q12, mul_q13, mul_q14, mul_q22, mul_q23, mul_q24, mul_q33, mul_q34, mul_q44] <;> ring)
    (fun a b c => by ext <;> simp only [zero_c, zero_l0, zero_l1, zero_l2, zero_l3, zero_l4, zero_q00, zero_q01, zero_q02, zero_q03, zero_q04, zero_q11, zero_q12, zero_q13, zero_q14, zero_q22, zero_q23, zero_q24, zero_q33, zero_q34, zero_q44, one_c, one_l0, one_l1, one_l2, one_l3, one_l4, one_q00, one_q01, one_q02, one_q03, one_q04, one_q11, one_q12, one_q13, one_q14, one_q22, one_q23, one_q24, one_q33, one_q34, one_q44, add_c, add_l0, add_l1, add_l2, add_l3, add_l4, add_q00, add_q01, add_q02, add_q03, add_q04, add_q11, add_q12, add_q13, add_q14, add_q22, add_q23, add_q24, add_q33, add_q34, add_q44, neg_c, neg_l0, neg_l1, neg_l2, neg_l3, neg_l4, neg_q00, neg_q01, neg_q02, neg_q03, neg_q04, neg_q11, neg_q12, neg_q13, neg_q14, neg_q22, neg_q23, neg_q24, neg_q33, neg_q34, neg_q44, mul_c, mul_l0, mul_l1, mul_l2, mul_l3, mul_l4, mul_q00, mul_q01, mul_q02, mul_q03, mul_q04, mul_q11, mul_q12, mul_q13, mul_q14, mul_q22, mul_q23, mul_q24, mul_q33, mul_q34, mul_q44] <;> ring)
    (fun a b => by ext <;> simp only [zero_c, zero_l0, zero_l1, zero_l2, zero_l3, zero_l4, zero_q00, zero_q01, zero_q02, zero_q03, zero_q04, zero_q11, zero_q12, zero_q13, zero_q14, zero_q22, zero_q23, zero_q24, zero_q33, zero_q34, zero_q44, one_c, one_l0, one_l1, one_l2, one_l3, one_l4, one_q00, one_q01, one_q02, one_q03, one_q04, one_q11, one_q12, one_q13, one_q14, one_q22, one_q23, one_q24, one_q33, one_q34, one_q44, add_c, add_l0, add_l1, add_l2, add_l3, add_l4, add_q00, add_q01, add_q02, add_q03, add_q04, add_q11, add_q12, add_q13, add_q14, add_q22, add_q23, add_q24, add_q33, add_q34, add_q44, neg_c, neg_l0, neg_l1, neg_l2, neg_l3, neg_l4, neg_q00, neg_q01, neg_q02, neg_q03, neg_q04, neg_q11, neg_q12, neg_q13, neg_q14, neg_q22, neg_q23, neg_q24, neg_q33, neg_q34, neg_q44, mul_c, mul_l0, mul_l1, mul_l2, mul_l3, mul_l4, mul_q00, mul_q01, mul_q02, mul_q03, mul_q04, mul_q11, mul_q12, mul_q13, mul_q14, mul_q22, mul_q23, mul_q24, mul_q33, mul_q34, mul_q44] <;> ring)
    (fun a => by ext <;> simp only [zero_c, zero_l0, zero_l1, zero_l2, zero_l3, zero_l4, zero_q00, zero_q01, zero_q02, zero_q03, zero_q04, zero_q11, zero_q12, zero_q13, zero_q14, zero_q22, zero_q23, zero_q24, zero_q33, zero_q34, zero_q44, one_c, one_l0, one_l1, one_l2, one_l3, one_l4, one_q00, one_q01, one_q02, one_q03, one_q04, one_q11, one_q12, one_q13, one_q14, one_q22, one_q23, one_q24, one_q33, one_q34, one_q44, add_c, add_l0, add_l1, add_l2, add_l3, add_l4, add_q00, add_q01, add_q02, add_q03, add_q04, add_q11, add_q12, add_q13, add_q14, add_q22, add_q23, add_q24, add_q33, add_q34, add_q44, neg_c, neg_l0, neg_l1, neg_l2, neg_l3, neg_l4, neg_q00, neg_q01, neg_q02, neg_q03, neg_q04, neg_q11, neg_q12, neg_q13, neg_q14, neg_q22, neg_q23, neg_q24, neg_q33, neg_q34, neg_q44, mul_c, mul_l0, mul_l1, mul_l2, mul_l3, mul_l4, mul_q00, mul_q01, mul_q02, mul_q03, mul_q04, mul_q11, mul_q12, mul_q13, mul_q14, mul_q22, mul_q23, mul_q24, mul_q33, mul_q34, mul_q44] <;> ring)
    (fun a b c => by ext <;> simp only [zero_c, zero_l0, zero_l1, zero_l2, zero_l3, zero_l4, zero_q00, zero_q01, zero_q02, zero_q03, zero_q04, zero_q11, zero_q12, zero_q13, zero_q14, zero_q22, zero_q23, zero_q24, zero_q33, zero_q34, zero_q44, one_c, one_l0, one_l1, one_l2, one_l3, one_l4, one_q00, one_q01, one_q02, one_q03, one_q04, one_q11, one_q12, one_q13, one_q14, one_q22, one_q23, one_q24, one_q33, one_q34, one_q44, add_c, add_l0, add_l1, add_l2, add_l3, add_l4, add_q00, add_q01, add_q02, add_q03, add_q04, add_q11, add_q12, add_q13, add_q14, add_q22, add_q23, add_q24, add_q33, add_q34, add_q44, neg_c, neg_l0, neg_l1, neg_l2, neg_l3, neg_l4, neg_q00, neg_q01, neg_q02, neg_q03, neg_q04, neg_q11, neg_q12, neg_q13, neg_q14, neg_q22, neg_q23, neg_q24, neg_q33, neg_q34, neg_q44, mul_c, mul_l0, mul_l1, mul_l2, mul_l3, mul_l4, mul_q00, mul_q01, mul_q02, mul_q03, mul_q04, mul_q11, mul_q12, mul_q13, mul_q14, mul_q22, mul_q23, mul_q24, mul_q33, mul_q34, mul_q44] <;> ring)

section Ev

variable (u0 u1 u2 u3 u4 : B)

/-- Evaluation at `εᵢ ↦ 7uᵢ`. -/
def evF (x : J5 B) : B :=
  x.c + 7 * (x.l0 * u0 + x.l1 * u1 + x.l2 * u2 + x.l3 * u3 + x.l4 * u4) +
    49 * (x.q00 * u0 * u0 + x.q01 * u0 * u1 + x.q02 * u0 * u2 + x.q03 * u0 * u3 + x.q04 * u0 * u4 + x.q11 * u1 * u1 + x.q12 * u1 * u2 + x.q13 * u1 * u3 + x.q14 * u1 * u4 + x.q22 * u2 * u2 + x.q23 * u2 * u3 + x.q24 * u2 * u4 + x.q33 * u3 * u3 + x.q34 * u3 * u4 + x.q44 * u4 * u4)

/-- **Evaluation is a ring homomorphism** when `343 = 0`. -/
def ev (h : (343 : B) = 0) : J5 B →+* B where
  toFun := evF u0 u1 u2 u3 u4
  map_one' := by simp only [evF, one_c, one_l0, one_l1, one_l2, one_l3, one_l4, one_q00, one_q01, one_q02, one_q03, one_q04, one_q11, one_q12, one_q13, one_q14, one_q22, one_q23, one_q24, one_q33, one_q34, one_q44]; ring
  map_zero' := by simp only [evF, zero_c, zero_l0, zero_l1, zero_l2, zero_l3, zero_l4, zero_q00, zero_q01, zero_q02, zero_q03, zero_q04, zero_q11, zero_q12, zero_q13, zero_q14, zero_q22, zero_q23, zero_q24, zero_q33, zero_q34, zero_q44]; ring
  map_add' := fun x y => by simp only [evF, add_c, add_l0, add_l1, add_l2, add_l3, add_l4, add_q00, add_q01, add_q02, add_q03, add_q04, add_q11, add_q12, add_q13, add_q14, add_q22, add_q23, add_q24, add_q33, add_q34, add_q44]; ring
  map_mul' := fun x y => by
    simp only [evF, mul_c, mul_l0, mul_l1, mul_l2, mul_l3, mul_l4, mul_q00, mul_q01, mul_q02, mul_q03, mul_q04, mul_q11, mul_q12, mul_q13, mul_q14, mul_q22, mul_q23, mul_q24, mul_q33, mul_q34, mul_q44]
    linear_combination (-((x.l0 * u0 + x.l1 * u1 + x.l2 * u2 + x.l3 * u3 + x.l4 * u4) * (y.q00 * u0 * u0 + y.q01 * u0 * u1 + y.q02 * u0 * u2 + y.q03 * u0 * u3 + y.q04 * u0 * u4 + y.q11 * u1 * u1 + y.q12 * u1 * u2 + y.q13 * u1 * u3 + y.q14 * u1 * u4 + y.q22 * u2 * u2 + y.q23 * u2 * u3 + y.q24 * u2 * u4 + y.q33 * u3 * u3 + y.q34 * u3 * u4 + y.q44 * u4 * u4) + (x.q00 * u0 * u0 + x.q01 * u0 * u1 + x.q02 * u0 * u2 + x.q03 * u0 * u3 + x.q04 * u0 * u4 + x.q11 * u1 * u1 + x.q12 * u1 * u2 + x.q13 * u1 * u3 + x.q14 * u1 * u4 + x.q22 * u2 * u2 + x.q23 * u2 * u3 + x.q24 * u2 * u4 + x.q33 * u3 * u3 + x.q34 * u3 * u4 + x.q44 * u4 * u4) * (y.l0 * u0 + y.l1 * u1 + y.l2 * u2 + y.l3 * u3 + y.l4 * u4) +
      7 * (x.q00 * u0 * u0 + x.q01 * u0 * u1 + x.q02 * u0 * u2 + x.q03 * u0 * u3 + x.q04 * u0 * u4 + x.q11 * u1 * u1 + x.q12 * u1 * u2 + x.q13 * u1 * u3 + x.q14 * u1 * u4 + x.q22 * u2 * u2 + x.q23 * u2 * u3 + x.q24 * u2 * u4 + x.q33 * u3 * u3 + x.q34 * u3 * u4 + x.q44 * u4 * u4) * (y.q00 * u0 * u0 + y.q01 * u0 * u1 + y.q02 * u0 * u2 + y.q03 * u0 * u3 + y.q04 * u0 * u4 + y.q11 * u1 * u1 + y.q12 * u1 * u2 + y.q13 * u1 * u3 + y.q14 * u1 * u4 + y.q22 * u2 * u2 + y.q23 * u2 * u3 + y.q24 * u2 * u4 + y.q33 * u3 * u3 + y.q34 * u3 * u4 + y.q44 * u4 * u4))) * h

theorem ev_apply (h : (343 : B) = 0) (x : J5 B) : ev u0 u1 u2 u3 u4 h x = evF u0 u1 u2 u3 u4 x := rfl

end Ev

/-- The symbol `εᵢ`. -/
def eps (i : ℕ) : J5 B :=
  if i = 0 then ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else if i = 1 then ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else if i = 2 then ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else if i = 3 then ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- A constant. -/
def const (b : B) : J5 B := ⟨b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

end J5

end NahmDR.Jet14
