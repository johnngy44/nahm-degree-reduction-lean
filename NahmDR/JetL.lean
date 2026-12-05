import Mathlib

/-!
# First-order jets in five symbols modulo `49` (Lemma 14.14, the census ring)

`L5` is `(ℤ/49)[ε₀, …, ε₄]/(εᵢεⱼ)`: an element is `c + Σ lᵢ εᵢ`. Since `49 = 0`, evaluation at
`εᵢ ↦ 7uᵢ` is a ring homomorphism `L5 →+* ℤ/49` (`ev`). The determinant-unit census of
Proposition 14.15 computes `Ψ₂, Ψ₃, Ψ₄` once in `L5[θ]` with the second digits of the five
parameters as the symbols (Lemma 14.14: the equations modulo `49` are affine in these digits).
The ring structure is `CommRing.ofMinimalAxioms`; every field is plain data.
-/

namespace NahmDR.JetL

/-- `ℤ/49`. -/
abbrev Z49 : Type := ZMod (7 ^ 2)

/-- `c + Σ lᵢ εᵢ`. -/
@[ext]
structure L5 where
  c : Z49
  l0 : Z49
  l1 : Z49
  l2 : Z49
  l3 : Z49
  l4 : Z49
deriving DecidableEq

namespace L5

instance : Zero L5 := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : One L5 := ⟨⟨1, 0, 0, 0, 0, 0⟩⟩
instance : Add L5 :=
  ⟨fun x y => ⟨x.c + y.c, x.l0 + y.l0, x.l1 + y.l1, x.l2 + y.l2, x.l3 + y.l3, x.l4 + y.l4⟩⟩
instance : Neg L5 := ⟨fun x => ⟨-x.c, -x.l0, -x.l1, -x.l2, -x.l3, -x.l4⟩⟩
instance : Mul L5 :=
  ⟨fun x y => ⟨x.c * y.c, x.c * y.l0 + y.c * x.l0, x.c * y.l1 + y.c * x.l1,
    x.c * y.l2 + y.c * x.l2, x.c * y.l3 + y.c * x.l3, x.c * y.l4 + y.c * x.l4⟩⟩

@[simp] theorem zero_c : (0 : L5).c = 0 := rfl
@[simp] theorem zero_l0 : (0 : L5).l0 = 0 := rfl
@[simp] theorem zero_l1 : (0 : L5).l1 = 0 := rfl
@[simp] theorem zero_l2 : (0 : L5).l2 = 0 := rfl
@[simp] theorem zero_l3 : (0 : L5).l3 = 0 := rfl
@[simp] theorem zero_l4 : (0 : L5).l4 = 0 := rfl
@[simp] theorem one_c : (1 : L5).c = 1 := rfl
@[simp] theorem one_l0 : (1 : L5).l0 = 0 := rfl
@[simp] theorem one_l1 : (1 : L5).l1 = 0 := rfl
@[simp] theorem one_l2 : (1 : L5).l2 = 0 := rfl
@[simp] theorem one_l3 : (1 : L5).l3 = 0 := rfl
@[simp] theorem one_l4 : (1 : L5).l4 = 0 := rfl
@[simp] theorem add_c (x y : L5) : (x + y).c = x.c + y.c := rfl
@[simp] theorem add_l0 (x y : L5) : (x + y).l0 = x.l0 + y.l0 := rfl
@[simp] theorem add_l1 (x y : L5) : (x + y).l1 = x.l1 + y.l1 := rfl
@[simp] theorem add_l2 (x y : L5) : (x + y).l2 = x.l2 + y.l2 := rfl
@[simp] theorem add_l3 (x y : L5) : (x + y).l3 = x.l3 + y.l3 := rfl
@[simp] theorem add_l4 (x y : L5) : (x + y).l4 = x.l4 + y.l4 := rfl
@[simp] theorem neg_c (x : L5) : (-x).c = -x.c := rfl
@[simp] theorem neg_l0 (x : L5) : (-x).l0 = -x.l0 := rfl
@[simp] theorem neg_l1 (x : L5) : (-x).l1 = -x.l1 := rfl
@[simp] theorem neg_l2 (x : L5) : (-x).l2 = -x.l2 := rfl
@[simp] theorem neg_l3 (x : L5) : (-x).l3 = -x.l3 := rfl
@[simp] theorem neg_l4 (x : L5) : (-x).l4 = -x.l4 := rfl
@[simp] theorem mul_c (x y : L5) : (x * y).c = x.c * y.c := rfl
@[simp] theorem mul_l0 (x y : L5) : (x * y).l0 = x.c * y.l0 + y.c * x.l0 := rfl
@[simp] theorem mul_l1 (x y : L5) : (x * y).l1 = x.c * y.l1 + y.c * x.l1 := rfl
@[simp] theorem mul_l2 (x y : L5) : (x * y).l2 = x.c * y.l2 + y.c * x.l2 := rfl
@[simp] theorem mul_l3 (x y : L5) : (x * y).l3 = x.c * y.l3 + y.c * x.l3 := rfl
@[simp] theorem mul_l4 (x y : L5) : (x * y).l4 = x.c * y.l4 + y.c * x.l4 := rfl

instance instCommRing : CommRing L5 :=
  CommRing.ofMinimalAxioms
    (fun a b c => by
      ext <;> simp only [add_c, add_l0, add_l1, add_l2, add_l3, add_l4] <;> ring)
    (fun a => by
      ext <;> simp only [zero_c, zero_l0, zero_l1, zero_l2, zero_l3, zero_l4, add_c, add_l0,
        add_l1, add_l2, add_l3, add_l4] <;> ring)
    (fun a => by
      ext <;> simp only [zero_c, zero_l0, zero_l1, zero_l2, zero_l3, zero_l4, add_c, add_l0,
        add_l1, add_l2, add_l3, add_l4, neg_c, neg_l0, neg_l1, neg_l2, neg_l3, neg_l4] <;> ring)
    (fun a b c => by
      ext <;> simp only [mul_c, mul_l0, mul_l1, mul_l2, mul_l3, mul_l4] <;> ring)
    (fun a b => by
      ext <;> simp only [mul_c, mul_l0, mul_l1, mul_l2, mul_l3, mul_l4] <;> ring)
    (fun a => by
      ext <;> simp only [one_c, one_l0, one_l1, one_l2, one_l3, one_l4, mul_c, mul_l0, mul_l1,
        mul_l2, mul_l3, mul_l4] <;> ring)
    (fun a b c => by
      ext <;> simp only [add_c, add_l0, add_l1, add_l2, add_l3, add_l4, mul_c, mul_l0, mul_l1,
        mul_l2, mul_l3, mul_l4] <;> ring)

theorem h49 : (49 : Z49) = 0 := by
  rw [show (49 : Z49) = ((7 ^ 2 : ℕ) : Z49) by norm_num]
  exact ZMod.natCast_self (7 ^ 2)

section Ev

variable (u0 u1 u2 u3 u4 : Z49)

/-- Evaluation at `εᵢ ↦ 7uᵢ`. -/
def evF (x : L5) : Z49 :=
  x.c + 7 * (x.l0 * u0 + x.l1 * u1 + x.l2 * u2 + x.l3 * u3 + x.l4 * u4)

/-- **Evaluation is a ring homomorphism** (`49 = 0`). -/
def ev : L5 →+* Z49 where
  toFun := evF u0 u1 u2 u3 u4
  map_one' := by
    simp only [evF, one_c, one_l0, one_l1, one_l2, one_l3, one_l4]
    ring
  map_zero' := by
    simp only [evF, zero_c, zero_l0, zero_l1, zero_l2, zero_l3, zero_l4]
    ring
  map_add' := fun x y => by
    simp only [evF, add_c, add_l0, add_l1, add_l2, add_l3, add_l4]
    ring
  map_mul' := fun x y => by
    simp only [evF, mul_c, mul_l0, mul_l1, mul_l2, mul_l3, mul_l4]
    linear_combination (-((x.l0 * u0 + x.l1 * u1 + x.l2 * u2 + x.l3 * u3 + x.l4 * u4) *
      (y.l0 * u0 + y.l1 * u1 + y.l2 * u2 + y.l3 * u3 + y.l4 * u4))) * h49

theorem ev_apply (x : L5) : ev u0 u1 u2 u3 u4 x = evF u0 u1 u2 u3 u4 x := rfl

end Ev

/-- The symbol `εᵢ`. -/
def eps (i : ℕ) : L5 :=
  if i = 0 then ⟨0, 1, 0, 0, 0, 0⟩ else if i = 1 then ⟨0, 0, 1, 0, 0, 0⟩ else
    if i = 2 then ⟨0, 0, 0, 1, 0, 0⟩ else if i = 3 then ⟨0, 0, 0, 0, 1, 0⟩ else ⟨0, 0, 0, 0, 0, 1⟩

/-- A constant. -/
def const (b : Z49) : L5 := ⟨b, 0, 0, 0, 0, 0⟩

theorem evF_const (u0 u1 u2 u3 u4 b : Z49) : evF u0 u1 u2 u3 u4 (const b) = b := by
  simp only [evF, const]
  ring

theorem evF_eps0 (u0 u1 u2 u3 u4 : Z49) : evF u0 u1 u2 u3 u4 (eps 0) = 7 * u0 := by
  have e : eps 0 = ⟨0, 1, 0, 0, 0, 0⟩ := rfl
  rw [e]
  simp only [evF]
  ring

theorem evF_eps1 (u0 u1 u2 u3 u4 : Z49) : evF u0 u1 u2 u3 u4 (eps 1) = 7 * u1 := by
  have e : eps 1 = ⟨0, 0, 1, 0, 0, 0⟩ := rfl
  rw [e]
  simp only [evF]
  ring

theorem evF_eps2 (u0 u1 u2 u3 u4 : Z49) : evF u0 u1 u2 u3 u4 (eps 2) = 7 * u2 := by
  have e : eps 2 = ⟨0, 0, 0, 1, 0, 0⟩ := rfl
  rw [e]
  simp only [evF]
  ring

theorem evF_eps3 (u0 u1 u2 u3 u4 : Z49) : evF u0 u1 u2 u3 u4 (eps 3) = 7 * u3 := by
  have e : eps 3 = ⟨0, 0, 0, 0, 1, 0⟩ := rfl
  rw [e]
  simp only [evF]
  ring

theorem evF_eps4 (u0 u1 u2 u3 u4 : Z49) : evF u0 u1 u2 u3 u4 (eps 4) = 7 * u4 := by
  have e : eps 4 = ⟨0, 0, 0, 0, 0, 1⟩ := rfl
  rw [e]
  simp only [evF]
  ring

/-- The first-order inverse `(c + l)⁻¹ = c⁻¹ − c⁻²l` (meaningful when `c` is a unit). -/
def inv (x : L5) : L5 :=
  let ci := x.c⁻¹
  ⟨ci, -(ci * ci * x.l0), -(ci * ci * x.l1), -(ci * ci * x.l2), -(ci * ci * x.l3),
    -(ci * ci * x.l4)⟩

end L5

end NahmDR.JetL
