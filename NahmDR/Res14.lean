import NahmDR.Mod14
import NahmDR.UFlat
import NahmDR.Div14
import NahmDR.Cubic22
import NahmDR.BPPsi

/-!
# Residues of jets at a centre, computed in a finite ring (Section 14)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
The jet census (`Cen14JDefs`) computes the residues modulo `7` of the chart jets at a centre in a
finite ring `S`: `𝔽₇`, `𝔽₇[θ]/(θ² - tθ - n)` (`QuadraticAlgebra`) or `𝔽₇[θ]/(θ³ - c₂θ² - c₁θ - c₀)`
(`Cub`). This file holds the computable part of the census and the bridge to `ℂ₇`.

* `Cub`: the cubic ring (`CommRing.ofMinimalAxioms`), `cκ : 𝔽₇ → Cub`, `qκ : 𝔽₇ → 𝔽₇[θ]`.
* Split data `JD`: a polynomial in the chart variables written as `Σ B^i C^j Σ H^k P_{ijk}(a, b, d)`
  (blocks `((i, j), [(k, P_{ijk})])`, `P_{ijk}` in the variables `0, 1, 2`); `jsum` is the
  polynomial, `splitChk T G` the compiled check `T = jsum G` (with lengths and integrality);
  `rtab`, `btab`, `bval`: its residue at `(a, b, d)`, then at the centre `θ`, then at `(B, C)`.
* `Rg ψ j c`: `c ∈ ℂ₇` is integral and its residue modulo `7` (in `Rk 1`) is `ψ j`; closed under
  the ring operations, inverses (`Rg.inv`), `‖c‖ = 1` for an invertible residue
  (`Rg.norm_eq_one`), `‖c‖ ≤ 1/7` for a zero residue (`Rg.norm_le_seventh`).
* `Rg_evalS`, `Rg_evalZ`, `Rg_jv`: a `7`-integral polynomial at a point with known residues, and
  the census value of split data (`jvalC`, `splitChk_eval`).
* `qhom1`, `chom`: the homs `𝔽₇[θ] → Rk 1`, `Cub → Rk 1` at a root `η` in `Rk 1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open NahmDR.QPoly NahmDR.Mod14 NahmDR.Strassmann NahmDR.Univ

namespace NahmDR.Res14

/-- `𝔽₇`, as the coefficient ring of `Mod14` (`ZMod (7 ^ 1)`). -/
abbrev F7 : Type := ZMod (7 ^ 1)

/-- Homs `𝔽₇ → S` with the instance path of `CommRing S` (as `Brg14Q.QHom`). -/
abbrev KH (S : Type) [CommRing S] : Type := F7 →+* S

/-! ## The cubic residue ring (computable) -/

/-- `𝔽₇[θ]/(θ³ - c₂θ² - c₁θ - c₀)`: the element `x₀ + x₁θ + x₂θ²`. -/
@[ext]
structure Cub (c0 c1 c2 : F7) where
  x0 : F7
  x1 : F7
  x2 : F7
deriving DecidableEq

namespace Cub

variable {c0 c1 c2 : F7}

instance : Zero (Cub c0 c1 c2) := ⟨⟨0, 0, 0⟩⟩
instance : One (Cub c0 c1 c2) := ⟨⟨1, 0, 0⟩⟩
instance : Add (Cub c0 c1 c2) := ⟨fun x y => ⟨x.x0 + y.x0, x.x1 + y.x1, x.x2 + y.x2⟩⟩
instance : Neg (Cub c0 c1 c2) := ⟨fun x => ⟨-x.x0, -x.x1, -x.x2⟩⟩

/-- The product: `θ³ = c₀ + c₁θ + c₂θ²`, `θ⁴ = c₂c₀ + (c₀ + c₂c₁)θ + (c₁ + c₂²)θ²`. -/
instance : Mul (Cub c0 c1 c2) := ⟨fun x y =>
  ⟨x.x0 * y.x0 + (x.x1 * y.x2 + x.x2 * y.x1) * c0 + x.x2 * y.x2 * (c2 * c0),
    x.x0 * y.x1 + x.x1 * y.x0 + (x.x1 * y.x2 + x.x2 * y.x1) * c1 +
      x.x2 * y.x2 * (c0 + c2 * c1),
    x.x0 * y.x2 + x.x1 * y.x1 + x.x2 * y.x0 + (x.x1 * y.x2 + x.x2 * y.x1) * c2 +
      x.x2 * y.x2 * (c1 + c2 * c2)⟩⟩

theorem zero_x0 : (0 : Cub c0 c1 c2).x0 = 0 := rfl
theorem zero_x1 : (0 : Cub c0 c1 c2).x1 = 0 := rfl
theorem zero_x2 : (0 : Cub c0 c1 c2).x2 = 0 := rfl
theorem one_x0 : (1 : Cub c0 c1 c2).x0 = 1 := rfl
theorem one_x1 : (1 : Cub c0 c1 c2).x1 = 0 := rfl
theorem one_x2 : (1 : Cub c0 c1 c2).x2 = 0 := rfl
theorem add_x0 (x y : Cub c0 c1 c2) : (x + y).x0 = x.x0 + y.x0 := rfl
theorem add_x1 (x y : Cub c0 c1 c2) : (x + y).x1 = x.x1 + y.x1 := rfl
theorem add_x2 (x y : Cub c0 c1 c2) : (x + y).x2 = x.x2 + y.x2 := rfl
theorem neg_x0 (x : Cub c0 c1 c2) : (-x).x0 = -x.x0 := rfl
theorem neg_x1 (x : Cub c0 c1 c2) : (-x).x1 = -x.x1 := rfl
theorem neg_x2 (x : Cub c0 c1 c2) : (-x).x2 = -x.x2 := rfl
theorem mul_x0 (x y : Cub c0 c1 c2) :
    (x * y).x0 = x.x0 * y.x0 + (x.x1 * y.x2 + x.x2 * y.x1) * c0 + x.x2 * y.x2 * (c2 * c0) := rfl
theorem mul_x1 (x y : Cub c0 c1 c2) :
    (x * y).x1 = x.x0 * y.x1 + x.x1 * y.x0 + (x.x1 * y.x2 + x.x2 * y.x1) * c1 +
      x.x2 * y.x2 * (c0 + c2 * c1) := rfl
theorem mul_x2 (x y : Cub c0 c1 c2) :
    (x * y).x2 = x.x0 * y.x2 + x.x1 * y.x1 + x.x2 * y.x0 + (x.x1 * y.x2 + x.x2 * y.x1) * c2 +
      x.x2 * y.x2 * (c1 + c2 * c2) := rfl

/-- `Cub` is a commutative ring. -/
instance instCommRing : CommRing (Cub c0 c1 c2) :=
  CommRing.ofMinimalAxioms
    (fun a b c => by
      ext <;> simp only [add_x0, add_x1, add_x2] <;> ring)
    (fun a => by
      ext <;> simp only [add_x0, add_x1, add_x2, zero_x0, zero_x1, zero_x2] <;> ring)
    (fun a => by
      ext <;> simp only [add_x0, add_x1, add_x2, neg_x0, neg_x1, neg_x2, zero_x0, zero_x1,
        zero_x2] <;> ring)
    (fun a b c => by
      ext <;> simp only [mul_x0, mul_x1, mul_x2] <;> ring)
    (fun a b => by
      ext <;> simp only [mul_x0, mul_x1, mul_x2] <;> ring)
    (fun a => by
      ext <;> simp only [mul_x0, mul_x1, mul_x2, one_x0, one_x1, one_x2] <;> ring)
    (fun a b c => by
      ext <;> simp only [mul_x0, mul_x1, mul_x2, add_x0, add_x1, add_x2] <;> ring)

end Cub

/-- `𝔽₇ → Cub`. -/
def cκ {c0 c1 c2 : F7} : KH (Cub c0 c1 c2) where
  toFun x := ⟨x, 0, 0⟩
  map_one' := by ext <;> rfl
  map_mul' x y := by
    ext
    · show x * y = x * y + (0 * 0 + 0 * 0) * c0 + 0 * 0 * (c2 * c0)
      ring
    · show (0 : F7) = x * 0 + 0 * y + (0 * 0 + 0 * 0) * c1 + 0 * 0 * (c0 + c2 * c1)
      ring
    · show (0 : F7) = x * 0 + 0 * 0 + 0 * y + (0 * 0 + 0 * 0) * c2 + 0 * 0 * (c1 + c2 * c2)
      ring
  map_zero' := by ext <;> rfl
  map_add' x y := by
    ext
    · rfl
    · show (0 : F7) = 0 + 0
      ring
    · show (0 : F7) = 0 + 0
      ring

/-- `θ ∈ Cub`. -/
def cθ {c0 c1 c2 : F7} : Cub c0 c1 c2 := ⟨0, 1, 0⟩

/-- `𝔽₇[θ]`, `θ² = n + tθ`. -/
abbrev QA (n t : F7) : Type := QuadraticAlgebra F7 n t

/-- `𝔽₇ → 𝔽₇[θ]`. -/
def qκ {n t : F7} : KH (QA n t) where
  toFun x := ⟨x, 0⟩
  map_one' := by ext <;> rfl
  map_mul' x y := by
    ext
    · show x * y = x * y + n * 0 * 0
      ring
    · show (0 : F7) = x * 0 + 0 * y + t * 0 * 0
      ring
  map_zero' := by ext <;> rfl
  map_add' x y := by
    ext
    · rfl
    · show (0 : F7) = 0 + 0
      ring

/-- `θ ∈ 𝔽₇[θ]`. -/
def qθ {n t : F7} : QA n t := ⟨0, 1⟩

/-! ## Fast powers (used only for candidate inverses, whose correctness is checked) -/

/-- `acc · xⁿ` by squaring (`fuel` bounds the number of rounds). -/
def fpowAux {S : Type*} [Mul S] : ℕ → S → ℕ → S → S
  | 0, _, _, acc => acc
  | f + 1, x, n, acc =>
    if n = 0 then acc else fpowAux f (x * x) (n / 2) (if n % 2 = 1 then acc * x else acc)

/-- `x^(q - 2)`, the inverse of a nonzero `x` in a field with `q` elements. -/
def finv {S : Type*} [Mul S] [One S] (q : ℕ) (x : S) : S := fpowAux 12 x (q - 2) 1

/-! ## Split data (computable) -/

/-- A polynomial with coefficients reduced modulo `7`. -/
abbrev ZP : Type := List (Mon × F7)

/-- Reduce the coefficients. -/
def toZP (P : QPoly) : ZP := P.map fun t => (t.1, qmod 1 t.2)

/-- The value of a reduced polynomial at residues. -/
def evalZ (v : ℕ → F7) : ZP → F7
  | [] => 0
  | (m, c) :: p => c * evalMonZ v 0 m + evalZ v p

/-- Split data: blocks `((i, j), [(k, P)])` standing for `Σ B^i C^j Σ H^k P(a, b, d)`. -/
abbrev JD : Type := List ((ℕ × ℕ) × List (ℕ × QPoly))

/-- Split data with reduced coefficients. -/
abbrev JZ : Type := List ((ℕ × ℕ) × List (ℕ × ZP))

def toJZ (G : JD) : JZ := G.map fun blk => (blk.1, blk.2.map fun inr => (inr.1, toZP inr.2))

/-- The residues of the coefficient polynomials at `(a, b, d)`. -/
def rtab (Z : JZ) (v : ℕ → F7) : List ((ℕ × ℕ) × List (ℕ × F7)) :=
  Z.map fun blk => (blk.1, blk.2.map fun inr => (inr.1, evalZ v inr.2))

/-- Then at the centre `θ ∈ S`. -/
def btab {S : Type*} [CommRing S] (κ : F7 →+* S) (θ : S)
    (R : List ((ℕ × ℕ) × List (ℕ × F7))) : List ((ℕ × ℕ) × S) :=
  R.map fun blk => (blk.1, (blk.2.map fun inr => θ ^ inr.1 * κ inr.2).sum)

/-- Then at the shift residues `(B, C)`. -/
def bval {S : Type*} [CommRing S] (κ : F7 →+* S) (B C : F7) (T : List ((ℕ × ℕ) × S)) : S :=
  (T.map fun blk => κ (B ^ blk.1.1 * C ^ blk.1.2) * blk.2).sum

/-- The residues `(a₀, b₀, d₀)` as a point (variables `0, 1, 2`). -/
def pt3 (a0 b0 d0 : F7) (i : ℕ) : F7 := if i = 0 then a0 else if i = 1 then b0 else
  if i = 2 then d0 else 0

/-- `B^i C^j H^k` (variables `33, 34, 35`). -/
def bchMon (i j k : ℕ) : QPoly := [(List.replicate 33 0 ++ [i, j, k], 1)]

/-- A polynomial in the variables `0, 1, 2` moved to `30, 31, 32`. -/
def sh30 (P : QPoly) : QPoly := P.map fun t => (List.replicate 30 0 ++ t.1, t.2)

/-- One block of `jsum`. -/
def jsumIn (i j : ℕ) : List (ℕ × QPoly) → QPoly → QPoly
  | [], acc => acc
  | inr :: L, acc => add (mul (bchMon i j inr.1) (sh30 inr.2)) (jsumIn i j L acc)

/-- The polynomial of split data, in the chart variables. -/
def jsum : JD → QPoly
  | [] => []
  | blk :: G => jsumIn blk.1.1 blk.1.2 blk.2 (jsum G)

/-- The data are short (`a, b, d` only) and `7`-integral. -/
def dataOK (G : JD) : Bool :=
  G.all fun blk => blk.2.all fun inr => inr.2.all fun t =>
    decide (t.1.length ≤ 3) && decide (¬ 7 ∣ t.2.den)

/-- **The compiled check** that split data represent `T`. -/
def splitChk (T : QPoly) (G : JD) : Bool :=
  (normalize (Div14.padM 40 (sub T (jsum G)))).isEmpty && dataOK G

/-! ## Parsing split data -/

/-- A monomial `e₀,e₁,e₂`. -/
def parseMon3 (s : String) : Mon := (s.splitOn ",").map String.toNat!

def parseTerm3 (s : String) : Mon × ℚ :=
  match s.splitOn ":" with
  | [m, c] => (parseMon3 m, BP.parseCoef c)
  | _ => ([], 0)

def parsePoly3 (s : String) : QPoly := ((s.splitOn ";").filter (· ≠ "")).map parseTerm3

/-- `k#terms`. -/
def parseInner (s : String) : ℕ × QPoly :=
  match s.splitOn "#" with
  | [k, body] => (k.toNat!, parsePoly3 body)
  | _ => (0, [])

/-- `i,j@inner&inner…`. -/
def parseBlock (s : String) : (ℕ × ℕ) × List (ℕ × QPoly) :=
  match s.splitOn "@" with
  | [ij, body] =>
    match ij.splitOn "," with
    | [i, j] => ((i.toNat!, j.toNat!), ((body.splitOn "&").filter (· ≠ "")).map parseInner)
    | _ => ((0, 0), [])
  | _ => ((0, 0), [])

/-- Blocks separated by `|`. -/
def parseJ (s : String) : JD := ((s.splitOn "|").filter (· ≠ "")).map parseBlock

end NahmDR.Res14

/-! ## The bridge to `ℂ₇` -/

noncomputable section

namespace NahmDR.Res14

open NahmDR.QPoly NahmDR.Mod14 NahmDR.Strassmann NahmDR.FlatExtra NahmDR.Univ

/-- `c ∈ ℂ₇` is integral and its residue modulo `7` is `ψ j`. -/
def Rg {A : Type*} [CommRing A] (ψ : A →+* Rk 1) (j : A) (c : C7) : Prop :=
  ∃ z : O7, (z : C7) = c ∧ πk 1 z = ψ j

namespace Rg

variable {A : Type*} [CommRing A] {ψ : A →+* Rk 1}

theorem add {j j' : A} {c c' : C7} (h : Rg ψ j c) (h' : Rg ψ j' c') :
    Rg ψ (j + j') (c + c') := by
  obtain ⟨z, hz, hπ⟩ := h
  obtain ⟨z', hz', hπ'⟩ := h'
  exact ⟨z + z', by rw [AddMemClass.coe_add, hz, hz'], by rw [map_add, map_add, hπ, hπ']⟩

theorem sub {j j' : A} {c c' : C7} (h : Rg ψ j c) (h' : Rg ψ j' c') :
    Rg ψ (j - j') (c - c') := by
  obtain ⟨z, hz, hπ⟩ := h
  obtain ⟨z', hz', hπ'⟩ := h'
  exact ⟨z - z', by rw [AddSubgroupClass.coe_sub, hz, hz'], by rw [map_sub, map_sub, hπ, hπ']⟩

theorem mul {j j' : A} {c c' : C7} (h : Rg ψ j c) (h' : Rg ψ j' c') :
    Rg ψ (j * j') (c * c') := by
  obtain ⟨z, hz, hπ⟩ := h
  obtain ⟨z', hz', hπ'⟩ := h'
  exact ⟨z * z', by rw [MulMemClass.coe_mul, hz, hz'], by rw [map_mul, map_mul, hπ, hπ']⟩

theorem neg {j : A} {c : C7} (h : Rg ψ j c) : Rg ψ (-j) (-c) := by
  obtain ⟨z, hz, hπ⟩ := h
  exact ⟨-z, by rw [NegMemClass.coe_neg, hz], by rw [map_neg, map_neg, hπ]⟩

theorem pow {j : A} {c : C7} (h : Rg ψ j c) (n : ℕ) : Rg ψ (j ^ n) (c ^ n) := by
  obtain ⟨z, hz, hπ⟩ := h
  exact ⟨z ^ n, by rw [SubmonoidClass.coe_pow, hz], by rw [map_pow, map_pow, hπ]⟩

theorem one : Rg ψ 1 1 := ⟨1, OneMemClass.coe_one _, by rw [map_one, map_one]⟩

theorem zero : Rg ψ 0 0 := ⟨0, ZeroMemClass.coe_zero _, by rw [map_zero, map_zero]⟩

theorem congr_val {j : A} {c c' : C7} (h : Rg ψ j c) (e : c = c') : Rg ψ j c' := e ▸ h

theorem congr_res {j j' : A} {c : C7} (h : Rg ψ j c) (e : j = j') : Rg ψ j' c := e ▸ h

/-- Transport along a hom compatible with the reductions. -/
theorem map {B : Type*} [CommRing B] {ψ' : B →+* Rk 1} (κ : A →+* B)
    (hκ : ∀ x, ψ' (κ x) = ψ x) {j : A} {c : C7} (h : Rg ψ j c) : Rg ψ' (κ j) c := by
  obtain ⟨z, hz, hπ⟩ := h
  exact ⟨z, hz, by rw [hπ, hκ]⟩

/-- A residue that is invertible belongs to a value of norm one. -/
theorem norm_eq_one {j ji : A} {c : C7} (h : Rg ψ j c) (hji : j * ji = 1) : ‖c‖ = 1 := by
  obtain ⟨z, hz, hπ⟩ := h
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (ψ ji)
  have hw' : πk 1 w = ψ ji := hw
  have h1 : πk 1 (z * w) = πk 1 1 := by
    rw [map_mul, hπ, hw', ← map_mul, hji, map_one, map_one]
  rw [πk_eq, MulMemClass.coe_mul, OneMemClass.coe_one] at h1
  have hlt : ‖(z : C7) * (w : C7) - 1‖ < ‖(1 : C7)‖ := by
    rw [norm_one]
    exact lt_of_le_of_lt h1 (by norm_num)
  have hzw : ‖(z : C7) * (w : C7)‖ = 1 := by
    have e := nadd_of_lt hlt
    have e2 : (1 : C7) + ((z : C7) * (w : C7) - 1) = (z : C7) * (w : C7) := by ring
    rw [e2, norm_one] at e
    exact e
  have nz : ‖(z : C7)‖ ≤ 1 := mem_O7.mp z.2
  have nw : ‖(w : C7)‖ ≤ 1 := mem_O7.mp w.2
  rw [norm_mul] at hzw
  have hle : ‖(z : C7)‖ * ‖(w : C7)‖ ≤ ‖(z : C7)‖ := mul_le_of_le_one_right (norm_nonneg _) nw
  rw [← hz]
  exact le_antisymm nz (by linarith)

/-- A zero residue belongs to a value of norm at most `1/7`. -/
theorem norm_le_seventh {j : A} {c : C7} (h : Rg ψ j c) (hj : j = 0) : ‖c‖ ≤ 7⁻¹ := by
  obtain ⟨z, hz, hπ⟩ := h
  rw [hj, map_zero] at hπ
  have h1 := πk_eq_zero.mp hπ
  rw [pow_one] at h1
  rw [← hz]
  exact h1

/-- **Inverses.** -/
theorem inv {j ji : A} {c : C7} (h : Rg ψ j c) (hji : j * ji = 1) : Rg ψ ji c⁻¹ := by
  have hc1 : ‖c‖ = 1 := h.norm_eq_one hji
  obtain ⟨z, hz, hπ⟩ := h
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc1
    exact zero_ne_one hc1
  obtain ⟨zi, hzi⟩ : ∃ zi : O7, (zi : C7) = c⁻¹ :=
    ⟨⟨c⁻¹, mem_O7.mpr (by rw [norm_inv, hc1, inv_one])⟩, rfl⟩
  have e1 : zi * z = 1 := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, hzi, hz, OneMemClass.coe_one]
    exact inv_mul_cancel₀ hc0
  refine ⟨zi, hzi, ?_⟩
  have h2 : πk 1 zi * ψ j = 1 := by rw [← hπ, ← map_mul, e1, map_one]
  have h3 : ψ j * ψ ji = 1 := by rw [← map_mul, hji, map_one]
  calc πk 1 zi = πk 1 zi * (ψ j * ψ ji) := by rw [h3, mul_one]
    _ = (πk 1 zi * ψ j) * ψ ji := by ring
    _ = ψ ji := by rw [h2, one_mul]

/-- The value lies in the closed unit disc. -/
theorem norm_le {j : A} {c : C7} (h : Rg ψ j c) : ‖c‖ ≤ 1 := by
  obtain ⟨z, hz, -⟩ := h
  rw [← hz]
  exact mem_O7.mp z.2

/-- Sums over a list. -/
theorem list_sum {ι : Type*} (f : ι → A) (g : ι → C7) :
    ∀ L : List ι, (∀ x ∈ L, Rg ψ (f x) (g x)) → Rg ψ (L.map f).sum (L.map g).sum
  | [], _ => by simpa using (zero : Rg ψ 0 0)
  | x :: L, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact (h x (by simp)).add (list_sum f g L fun y hy => h y (List.mem_cons_of_mem _ hy))

end Rg

/-- A `7`-integral rational. -/
theorem Rg_rat {c : ℚ} (hc : Nat.Coprime 7 c.den) : Rg (ιk 1) (qmod 1 c) (algebraMap ℚ C7 c) :=
  ⟨qO c hc, by rw [coe_qO, eq_ratCast], πk_qO 1 c hc⟩

/-- A natural number. -/
theorem Rg_nat (n : ℕ) : Rg (ιk 1) (n : F7) (n : C7) :=
  ⟨(n : O7), by simp, by rw [map_natCast, map_natCast]⟩

/-! ## Polynomials at points with known residues -/

/-- The value at residues in `S` (coefficients through `κ ∘ qmod 1`). -/
def evalS {S : Type*} [CommRing S] (κ : F7 →+* S) (v : ℕ → S) : QPoly → S
  | [] => 0
  | (m, c) :: p => κ (qmod 1 c) * evalMonZ v 0 m + evalS κ v p

theorem Rg_evalMonZ {S : Type*} [CommRing S] {ψ : S →+* Rk 1} {v : ℕ → S} {w : ℕ → C7} :
    ∀ (m : Mon) (i : ℕ), (∀ k, m.getD k 0 ≠ 0 → Rg ψ (v (i + k)) (w (i + k))) →
      Rg ψ (evalMonZ v i m) (evalMonAux w i m)
  | [], i, _ => by
    show Rg ψ 1 1
    exact Rg.one
  | e :: es, i, h => by
    have ih := Rg_evalMonZ es (i + 1) fun k hk => by
      have h1 : (e :: es).getD (k + 1) 0 = es.getD k 0 := rfl
      have h2 := h (k + 1) (by rw [h1]; exact hk)
      rwa [show i + (k + 1) = i + 1 + k by omega] at h2
    show Rg ψ (v i ^ e * evalMonZ v (i + 1) es) (w i ^ e * evalMonAux w (i + 1) es)
    by_cases he : e = 0
    · rw [he, pow_zero, pow_zero, one_mul, one_mul]
      exact ih
    · have h0 : (e :: es).getD 0 0 = e := rfl
      have h3 := h 0 (by rw [h0]; exact he)
      rw [Nat.add_zero] at h3
      exact (h3.pow e).mul ih

/-- **A `7`-integral polynomial at a point with known residues.** -/
theorem Rg_evalS {S : Type*} [CommRing S] {ψ : S →+* Rk 1} (κ : F7 →+* S)
    (hκ : ∀ x, ψ (κ x) = ιk 1 x) {v : ℕ → S} {w : ℕ → C7} :
    ∀ P : QPoly, (∀ t ∈ P, Nat.Coprime 7 t.2.den) →
      (∀ t ∈ P, ∀ k, t.1.getD k 0 ≠ 0 → Rg ψ (v k) (w k)) →
      Rg ψ (evalS κ v P) (eval w P)
  | [], _, _ => by
    show Rg ψ 0 0
    exact Rg.zero
  | (m, c) :: p, hc, hv => by
    show Rg ψ (κ (qmod 1 c) * evalMonZ v 0 m + evalS κ v p)
      (algebraMap ℚ C7 c * evalMon w m + eval w p)
    refine (Rg.mul ?_ ?_).add (Rg_evalS κ hκ p (fun t ht => hc t (List.mem_cons_of_mem _ ht))
      fun t ht => hv t (List.mem_cons_of_mem _ ht))
    · exact Rg.map κ hκ (Rg_rat (hc (m, c) (by simp)))
    · refine Rg_evalMonZ m 0 fun k hk => ?_
      rw [Nat.zero_add]
      exact hv (m, c) (by simp) k hk

theorem evalZ_toZP (v : ℕ → F7) : ∀ P : QPoly, evalZ v (toZP P) = evalS (RingHom.id F7) v P
  | [] => rfl
  | (m, c) :: p => by
    show qmod 1 c * evalMonZ v 0 m + evalZ v (toZP p) =
      (RingHom.id F7) (qmod 1 c) * evalMonZ v 0 m + evalS (RingHom.id F7) v p
    rw [evalZ_toZP v p, RingHom.id_apply]

theorem getD_ge {l : Mon} {k : ℕ} (hk : l.length ≤ k) : l.getD k 0 = 0 :=
  List.getD_eq_default _ _ hk

/-- **A short `7`-integral polynomial at `(a, b, d)`.** -/
theorem Rg_evalZ {v : ℕ → F7} {u : ℕ → C7} (hv : ∀ i < 3, Rg (ιk 1) (v i) (u i)) (P : QPoly)
    (hP : ∀ t ∈ P, t.1.length ≤ 3 ∧ ¬ 7 ∣ t.2.den) :
    Rg (ιk 1) (evalZ v (toZP P)) (eval u P) := by
  rw [evalZ_toZP]
  refine Rg_evalS (RingHom.id F7) (fun x => rfl) P
    (fun t ht => (Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr (hP t ht).2) ?_
  intro t ht k hk
  by_cases hk3 : k < 3
  · exact hv k hk3
  · exact absurd (getD_ge (by have := (hP t ht).1; omega)) hk

/-! ## Split data at a point -/

/-- The value of split data at a point of `ℂ₇`. -/
def jvalC (G : JD) (B C H : C7) (u : ℕ → C7) : C7 :=
  (G.map fun blk => B ^ blk.1.1 * C ^ blk.1.2 *
    (blk.2.map fun inr => H ^ inr.1 * eval u inr.2).sum).sum

theorem eval_bchMon (w : ℕ → C7) (i j k : ℕ) :
    eval w (bchMon i j k) = w 33 ^ i * w 34 ^ j * w 35 ^ k := by
  have e : evalMon w (List.replicate 33 0 ++ [i, j, k]) = w 33 ^ i * (w 34 ^ j * (w 35 ^ k * 1)) := by
    rw [evalMon, evalMonAux_replicate_zero, Nat.zero_add]
    rfl
  rw [bchMon, eval_cons, eval_nil, e, map_one]
  ring

theorem evalMonAux_shift (w : ℕ → C7) (n : ℕ) : ∀ (m : Mon) (i : ℕ),
    evalMonAux w (n + i) m = evalMonAux (fun l => w (l + n)) i m
  | [], _ => rfl
  | e :: es, i => by
    have ih := evalMonAux_shift w n es (i + 1)
    show w (n + i) ^ e * evalMonAux w (n + i + 1) es =
      w (i + n) ^ e * evalMonAux (fun l => w (l + n)) (i + 1) es
    rw [← ih, show n + i + 1 = n + (i + 1) by omega, Nat.add_comm n i]

theorem eval_sh30 (w : ℕ → C7) : ∀ P : QPoly, eval w (sh30 P) = eval (fun l => w (l + 30)) P
  | [] => rfl
  | (m, c) :: p => by
    show algebraMap ℚ C7 c * evalMon w (List.replicate 30 0 ++ m) + eval w (sh30 p) =
      algebraMap ℚ C7 c * evalMon (fun l => w (l + 30)) m + eval (fun l => w (l + 30)) p
    rw [eval_sh30 w p, evalMon, evalMon, evalMonAux_replicate_zero, ← evalMonAux_shift w 30 m 0,
      Nat.zero_add]

theorem eval_jsumIn (w : ℕ → C7) (i j : ℕ) : ∀ (L : List (ℕ × QPoly)) (acc : QPoly),
    eval w (jsumIn i j L acc) = w 33 ^ i * w 34 ^ j *
      (L.map fun inr => w 35 ^ inr.1 * eval (fun l => w (l + 30)) inr.2).sum + eval w acc
  | [], acc => by simp [jsumIn]
  | inr :: L, acc => by
    rw [jsumIn, eval_add, eval_mul, eval_bchMon, eval_sh30, eval_jsumIn w i j L acc,
      List.map_cons, List.sum_cons]
    ring

theorem eval_jsum (w : ℕ → C7) : ∀ G : JD,
    eval w (jsum G) = jvalC G (w 33) (w 34) (w 35) (fun l => w (l + 30))
  | [] => by simp [jsum, jvalC]
  | blk :: G => by
    rw [jsum, eval_jsumIn, eval_jsum w G]
    simp only [jvalC, List.map_cons, List.sum_cons]

theorem eval_of_chk {n : ℕ} {p q : QPoly}
    (h : (normalize (Div14.padM n (sub p q))).isEmpty = true) (v : ℕ → C7) :
    eval v p = eval v q := by
  have h0 : normalize (Div14.padM n (sub p q)) = [] := List.isEmpty_iff.mp h
  have e := eval_normalize v (Div14.padM n (sub p q))
  rw [h0, eval_nil, Div14.eval_padM, eval_sub] at e
  exact sub_eq_zero.mp e.symm

/-- **The value of a checked polynomial** is the value of its split data. -/
theorem splitChk_eval {T : QPoly} {G : JD} (h : splitChk T G = true) (w : ℕ → C7) :
    eval w T = jvalC G (w 33) (w 34) (w 35) (fun l => w (l + 30)) := by
  unfold splitChk at h
  rw [Bool.and_eq_true] at h
  exact (eval_of_chk h.1 w).trans (eval_jsum w G)

theorem dataOK_spec {G : JD} (h : dataOK G = true) :
    ∀ blk ∈ G, ∀ inr ∈ blk.2, ∀ t ∈ inr.2, t.1.length ≤ 3 ∧ ¬ 7 ∣ t.2.den := by
  intro blk hb inr hi t ht
  have h2 := List.all_eq_true.mp h blk hb
  have h3 := List.all_eq_true.mp h2 inr hi
  have h4 := List.all_eq_true.mp h3 t ht
  rw [Bool.and_eq_true] at h4
  exact ⟨of_decide_eq_true h4.1, of_decide_eq_true h4.2⟩

theorem splitChk_data {T : QPoly} {G : JD} (h : splitChk T G = true) :
    ∀ blk ∈ G, ∀ inr ∈ blk.2, ∀ t ∈ inr.2, t.1.length ≤ 3 ∧ ¬ 7 ∣ t.2.den := by
  unfold splitChk at h
  rw [Bool.and_eq_true] at h
  exact dataOK_spec h.2

theorem bval_cons {S : Type*} [CommRing S] (κ : F7 →+* S) (θ : S) (v : ℕ → F7) (B0 C0 : F7)
    (blk : (ℕ × ℕ) × List (ℕ × QPoly)) (G : JD) :
    bval κ B0 C0 (btab κ θ (rtab (toJZ (blk :: G)) v)) =
      κ (B0 ^ blk.1.1 * C0 ^ blk.1.2) *
          (blk.2.map fun inr => θ ^ inr.1 * κ (evalZ v (toZP inr.2))).sum +
        bval κ B0 C0 (btab κ θ (rtab (toJZ G) v)) := by
  simp only [bval, btab, rtab, toJZ, List.map_cons, List.sum_cons, List.map_map,
    Function.comp_def]

theorem jvalC_cons (blk : (ℕ × ℕ) × List (ℕ × QPoly)) (G : JD) (B C H : C7) (u : ℕ → C7) :
    jvalC (blk :: G) B C H u = B ^ blk.1.1 * C ^ blk.1.2 *
      (blk.2.map fun inr => H ^ inr.1 * eval u inr.2).sum + jvalC G B C H u := by
  simp only [jvalC, List.map_cons, List.sum_cons]

/-- **The census value of split data.** -/
theorem Rg_jv {S : Type*} [CommRing S] {ψ : S →+* Rk 1} (κ : F7 →+* S)
    (hκ : ∀ x, ψ (κ x) = ιk 1 x) {v : ℕ → F7} {u : ℕ → C7}
    (hv : ∀ i < 3, Rg (ιk 1) (v i) (u i)) {θ : S} {H : C7} (hθ : Rg ψ θ H) {B0 C0 : F7}
    {B C : C7} (hB : Rg (ιk 1) B0 B) (hC : Rg (ιk 1) C0 C) : ∀ G : JD,
    (∀ blk ∈ G, ∀ inr ∈ blk.2, ∀ t ∈ inr.2, t.1.length ≤ 3 ∧ ¬ 7 ∣ t.2.den) →
    Rg ψ (bval κ B0 C0 (btab κ θ (rtab (toJZ G) v))) (jvalC G B C H u)
  | [], _ => by
    show Rg ψ 0 0
    exact Rg.zero
  | blk :: G, hG => by
    rw [bval_cons, jvalC_cons]
    refine (Rg.mul (Rg.map κ hκ ((hB.pow _).mul (hC.pow _))) ?_).add
      (Rg_jv κ hκ hv hθ hB hC G fun b hb => hG b (List.mem_cons_of_mem _ hb))
    refine Rg.list_sum (fun inr => θ ^ inr.1 * κ (evalZ v (toZP inr.2)))
      (fun inr => H ^ inr.1 * eval u inr.2) blk.2 fun inr hinr => ?_
    exact (hθ.pow _).mul (Rg.map κ hκ (Rg_evalZ hv inr.2 fun t ht =>
      hG blk (by simp) inr hinr t ht))

/-! ## The homs out of the residue rings -/

/-- Homs `S → Rk 1` with the instance path of `CommRing S`. -/
abbrev RH (S : Type) [CommRing S] : Type := S →+* Rk 1

/-- `x + yθ ↦ φ x + φ y η`. -/
def qfun1 {n t : F7} (φ : F7 →+* Rk 1) (η : Rk 1) (z : QA n t) : Rk 1 := φ z.re + φ z.im * η

section QFun

variable {n t : F7} (φ : F7 →+* Rk 1) (η : Rk 1)

theorem qfun1_one : qfun1 φ η (1 : QA n t) = 1 := by
  unfold qfun1
  rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero, zero_mul, add_zero]

theorem qfun1_zero : qfun1 φ η (0 : QA n t) = 0 := by
  unfold qfun1
  rw [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero, zero_mul, add_zero]

theorem qfun1_add (z w : QA n t) : qfun1 φ η (z + w) = qfun1 φ η z + qfun1 φ η w := by
  unfold qfun1
  rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add, map_add]
  ring

theorem qfun1_mul (hη : η * η = φ n + φ t * η) (z w : QA n t) :
    qfun1 φ η (z * w) = qfun1 φ η z * qfun1 φ η w := by
  unfold qfun1
  rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  simp only [map_add, map_mul]
  linear_combination (-(φ z.im * φ w.im)) * hη

end QFun

/-- `𝔽₇[θ] → Rk 1` at a root `η` of `θ² = n + tθ`. -/
def qhom1 {n t : F7} (φ : F7 →+* Rk 1) (η : Rk 1) (hη : η * η = φ n + φ t * η) :
    RH (QA n t) where
  toFun := qfun1 φ η
  map_one' := qfun1_one φ η
  map_mul' := qfun1_mul φ η hη
  map_zero' := qfun1_zero φ η
  map_add' := qfun1_add φ η

theorem qhom1_κ {n t : F7} (φ : F7 →+* Rk 1) (η : Rk 1) (hη : η * η = φ n + φ t * η) (x : F7) :
    qhom1 φ η hη (qκ x) = φ x := by
  show φ x + φ 0 * η = φ x
  rw [map_zero, zero_mul, add_zero]

theorem qhom1_θ {n t : F7} (φ : F7 →+* Rk 1) (η : Rk 1) (hη : η * η = φ n + φ t * η) :
    qhom1 φ η hη qθ = η := by
  show φ 0 + φ 1 * η = η
  rw [map_zero, map_one, one_mul, zero_add]

/-- `x₀ + x₁θ + x₂θ² ↦ φ x₀ + φ x₁ η + φ x₂ η²`. -/
def cfun {c0 c1 c2 : F7} (φ : F7 →+* Rk 1) (η : Rk 1) (x : Cub c0 c1 c2) : Rk 1 :=
  φ x.x0 + φ x.x1 * η + φ x.x2 * η ^ 2

theorem cfun_mul {c0 c1 c2 : F7} (φ : F7 →+* Rk 1) (η : Rk 1)
    (hη : η ^ 3 = φ c0 + φ c1 * η + φ c2 * η ^ 2) (x y : Cub c0 c1 c2) :
    cfun φ η (x * y) = cfun φ η x * cfun φ η y := by
  show φ (x.x0 * y.x0 + (x.x1 * y.x2 + x.x2 * y.x1) * c0 + x.x2 * y.x2 * (c2 * c0)) +
      φ (x.x0 * y.x1 + x.x1 * y.x0 + (x.x1 * y.x2 + x.x2 * y.x1) * c1 +
        x.x2 * y.x2 * (c0 + c2 * c1)) * η +
      φ (x.x0 * y.x2 + x.x1 * y.x1 + x.x2 * y.x0 + (x.x1 * y.x2 + x.x2 * y.x1) * c2 +
        x.x2 * y.x2 * (c1 + c2 * c2)) * η ^ 2 =
    (φ x.x0 + φ x.x1 * η + φ x.x2 * η ^ 2) * (φ y.x0 + φ y.x1 * η + φ y.x2 * η ^ 2)
  simp only [map_add, map_mul]
  linear_combination
    (-(φ x.x1 * φ y.x2 + φ x.x2 * φ y.x1 + φ x.x2 * φ y.x2 * (η + φ c2))) * hη

theorem cfun_one {c0 c1 c2 : F7} (φ : F7 →+* Rk 1) (η : Rk 1) :
    cfun φ η (1 : Cub c0 c1 c2) = 1 := by
  show φ 1 + φ 0 * η + φ 0 * η ^ 2 = 1
  rw [map_one, map_zero, zero_mul, zero_mul, add_zero, add_zero]

theorem cfun_zero {c0 c1 c2 : F7} (φ : F7 →+* Rk 1) (η : Rk 1) :
    cfun φ η (0 : Cub c0 c1 c2) = 0 := by
  show φ 0 + φ 0 * η + φ 0 * η ^ 2 = 0
  rw [map_zero, zero_mul, zero_mul, add_zero, add_zero]

theorem cfun_add {c0 c1 c2 : F7} (φ : F7 →+* Rk 1) (η : Rk 1) (x y : Cub c0 c1 c2) :
    cfun φ η (x + y) = cfun φ η x + cfun φ η y := by
  show φ (x.x0 + y.x0) + φ (x.x1 + y.x1) * η + φ (x.x2 + y.x2) * η ^ 2 =
    (φ x.x0 + φ x.x1 * η + φ x.x2 * η ^ 2) + (φ y.x0 + φ y.x1 * η + φ y.x2 * η ^ 2)
  rw [map_add, map_add, map_add]
  ring

/-- `Cub → Rk 1` at a root `η` of `θ³ = c₀ + c₁θ + c₂θ²`. -/
def chom {c0 c1 c2 : F7} (φ : F7 →+* Rk 1) (η : Rk 1)
    (hη : η ^ 3 = φ c0 + φ c1 * η + φ c2 * η ^ 2) : RH (Cub c0 c1 c2) where
  toFun := cfun φ η
  map_one' := cfun_one φ η
  map_mul' := cfun_mul φ η hη
  map_zero' := cfun_zero φ η
  map_add' := cfun_add φ η

theorem chom_κ {c0 c1 c2 : F7} (φ : F7 →+* Rk 1) (η : Rk 1)
    (hη : η ^ 3 = φ c0 + φ c1 * η + φ c2 * η ^ 2) (x : F7) :
    chom φ η hη (cκ x) = φ x := by
  show φ x + φ 0 * η + φ 0 * η ^ 2 = φ x
  rw [map_zero, zero_mul, zero_mul, add_zero, add_zero]

theorem chom_θ {c0 c1 c2 : F7} (φ : F7 →+* Rk 1) (η : Rk 1)
    (hη : η ^ 3 = φ c0 + φ c1 * η + φ c2 * η ^ 2) :
    chom φ η hη cθ = η := by
  show φ 0 + φ 1 * η + φ 0 * η ^ 2 = η
  rw [map_zero, map_one]
  ring

end NahmDR.Res14
