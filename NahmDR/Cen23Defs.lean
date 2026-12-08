import NahmDR.Cen22Defs

/-!
# The leading census of Lemma 23.8 (row R2): the fibres and their derivations

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 23.8.
The leading equations at a determinant-unit place with a shift pole are those of Lemma 22.3
(`Cen22Defs.lean`): `E₀ = Q_{1,2} - ρ D`, `Q_{2,3}`, `Q_{3,4}`. The matrix residues are now the
147 residues `M23` of Section 23.7 (all `(a, 0, d)` and the listed pairs for `b ≠ 0`); none of
them is regular in the sense of Section 22.

The builder of `Cen22Defs.lean` is reused, with two more steps for the lines of `E₀` on which
`D` vanishes identically modulo `7` (only for `b = 0`, where `D = (a + X)(d + Y)`):

* `vertFinal23`: on the line `X = x₁` with `D ≡ (X - x₁) H`, the step `H · (X - x₁) ≡ D` makes
  the unit `D` small, so the fibre has no point there;
* in `build23`, the line `Y = y₁` with `D ≡ (Y - y₁) H` gives first the unit `Y - y₁`
  (`H · (Y - y₁) - D ≡ 0`), then `X - x₁` small from `E₀ = α₁ (X - x₁)(Y - y₁)`.

The builder is not trusted; only the check `fibCheckP23` (by `Deriv7.run`) enters the proofs.
Python prototype: `tools/cen23/census23b.py` (7721 fibres without a point, 430 with one point,
81 curve fibres; 8232 fibres in all).
-/

namespace NahmDR

namespace Cen23

open QPoly Deriv7 FPoly Cen22

/-! ## The matrix residues and the curve fibres -/

/-- The 147 matrix residues `(a, b, d)` of Section 23.7. -/
def M23 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (0, 0, 6), (0, 1, 1),
  (0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 1, 6), (0, 2, 1), (0, 2, 2), (0, 2, 3),
  (0, 3, 1), (0, 3, 5), (0, 4, 1), (0, 4, 3), (0, 4, 5), (0, 5, 1), (0, 5, 3), (0, 6, 0),
  (0, 6, 1), (0, 6, 6), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 0, 4), (1, 0, 5),
  (1, 0, 6), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 0), (1, 2, 5), (1, 3, 0), (1, 3, 3),
  (1, 3, 5), (1, 4, 0), (1, 4, 3), (1, 5, 0), (1, 5, 5), (1, 5, 6), (1, 6, 0), (1, 6, 2),
  (1, 6, 3), (1, 6, 4), (1, 6, 5), (1, 6, 6), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3),
  (2, 0, 4), (2, 0, 5), (2, 0, 6), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 3), (2, 2, 6),
  (2, 5, 2), (2, 5, 5), (2, 5, 6), (2, 6, 1), (2, 6, 2), (3, 0, 0), (3, 0, 1), (3, 0, 2),
  (3, 0, 3), (3, 0, 4), (3, 0, 5), (3, 0, 6), (3, 1, 0), (3, 1, 4), (3, 1, 5), (3, 2, 0),
  (3, 2, 2), (3, 2, 6), (3, 3, 1), (3, 3, 4), (3, 4, 0), (3, 4, 1), (3, 4, 3), (3, 5, 0),
  (3, 5, 3), (3, 6, 1), (3, 6, 5), (4, 0, 0), (4, 0, 1), (4, 0, 2), (4, 0, 3), (4, 0, 4),
  (4, 0, 5), (4, 0, 6), (4, 1, 0), (4, 1, 3), (4, 1, 4), (4, 3, 3), (4, 3, 4), (4, 4, 4),
  (4, 4, 5), (4, 6, 1), (4, 6, 4), (4, 6, 5), (5, 0, 0), (5, 0, 1), (5, 0, 2), (5, 0, 3),
  (5, 0, 4), (5, 0, 5), (5, 0, 6), (5, 1, 0), (5, 1, 3), (5, 2, 1), (5, 2, 5), (5, 3, 0),
  (5, 3, 1), (5, 3, 5), (5, 4, 0), (5, 4, 4), (5, 5, 1), (5, 5, 2), (5, 5, 6), (5, 6, 1),
  (5, 6, 3), (5, 6, 4), (6, 0, 0), (6, 0, 1), (6, 0, 2), (6, 0, 3), (6, 0, 4), (6, 0, 5),
  (6, 0, 6), (6, 1, 0), (6, 1, 6), (6, 2, 2), (6, 2, 3), (6, 2, 6), (6, 5, 1), (6, 5, 2),
  (6, 5, 5), (6, 6, 0), (6, 6, 1)]

/-- Membership in `M23`. -/
def inM (a b d : ℕ) : Bool := decide ((a, b, d) ∈ M23)

/-- The 81 curve fibres `[a, b, d, u, v, ρ]` of the leading census. -/
def curveFibs23 : List (List ℕ) :=
  [[0, 0, 0, 1, 6, 3], [0, 0, 1, 1, 1, 0], [0, 1, 1, 0, 1, 4], [0, 1, 2, 0, 1, 2], [0, 1, 3, 0, 1, 6], [0, 1, 3, 1, 1, 0],
  [0, 1, 4, 0, 1, 1], [0, 1, 4, 1, 5, 3], [0, 1, 5, 0, 1, 5], [0, 1, 6, 0, 1, 3], [0, 6, 1, 1, 0, 3], [0, 6, 6, 1, 1, 0],
  [1, 0, 0, 1, 1, 0], [1, 0, 1, 1, 6, 4], [1, 1, 0, 1, 0, 4], [1, 1, 2, 1, 1, 0], [1, 6, 0, 0, 1, 3], [1, 6, 2, 0, 1, 4],
  [1, 6, 3, 0, 1, 2], [1, 6, 4, 0, 1, 6], [1, 6, 4, 1, 5, 4], [1, 6, 5, 0, 1, 1], [1, 6, 5, 1, 1, 0], [1, 6, 6, 0, 1, 5],
  [2, 0, 2, 1, 1, 4], [2, 0, 4, 1, 3, 2], [2, 0, 6, 1, 1, 0], [2, 1, 0, 1, 0, 2], [2, 1, 1, 1, 1, 0], [2, 2, 3, 1, 1, 0],
  [2, 2, 3, 1, 3, 4], [2, 5, 2, 1, 1, 0], [2, 5, 2, 1, 6, 4], [2, 6, 1, 1, 0, 4], [2, 6, 2, 1, 6, 2], [3, 0, 5, 1, 1, 0],
  [3, 0, 5, 1, 2, 6], [3, 0, 5, 1, 4, 2], [3, 1, 0, 1, 0, 6], [3, 1, 0, 1, 1, 0], [3, 2, 2, 1, 1, 0], [3, 2, 2, 1, 5, 2],
  [3, 3, 4, 1, 1, 0], [3, 4, 3, 1, 1, 6], [3, 4, 3, 1, 6, 2], [3, 5, 3, 1, 6, 6], [3, 6, 1, 1, 0, 2], [4, 0, 2, 1, 5, 1],
  [4, 0, 4, 1, 1, 0], [4, 0, 6, 1, 5, 6], [4, 1, 0, 1, 0, 1], [4, 1, 0, 1, 3, 6], [4, 3, 3, 1, 1, 0], [4, 3, 4, 1, 6, 6],
  [4, 4, 4, 1, 6, 1], [4, 4, 5, 1, 1, 0], [4, 6, 1, 1, 0, 6], [4, 6, 1, 1, 3, 1], [5, 0, 3, 1, 1, 0], [5, 0, 3, 1, 2, 1],
  [5, 0, 3, 1, 4, 5], [5, 1, 0, 1, 0, 5], [5, 2, 5, 1, 6, 1], [5, 3, 5, 1, 1, 1], [5, 3, 5, 1, 6, 5], [5, 4, 4, 1, 1, 0],
  [5, 5, 6, 1, 1, 0], [5, 5, 6, 1, 5, 5], [5, 6, 1, 1, 0, 1], [5, 6, 1, 1, 1, 0], [6, 0, 2, 1, 1, 0], [6, 0, 4, 1, 3, 5],
  [6, 0, 6, 1, 1, 3], [6, 1, 0, 1, 0, 3], [6, 1, 6, 1, 6, 5], [6, 2, 6, 1, 1, 0], [6, 2, 6, 1, 6, 3], [6, 5, 5, 1, 1, 0],
  [6, 5, 5, 1, 3, 3], [6, 6, 0, 1, 1, 0], [6, 6, 1, 1, 0, 5]]

/-- A curve fibre. -/
def isCurve23 (f : Fib) : Bool := decide ([f.a, f.b, f.d, f.u, f.v, f.rho] ∈ curveFibs23)

/-! ## The builder -/

/-- With `X - x₁` the fourth small polynomial: the line `X = x₁` has no point. Besides the cases
of `vertFinal`, the line on which `D ≡ 0`. -/
def vertFinal23 (F2 F3 Dp : QPoly) (x1 : ℕ) : Option Step :=
  if x1 ≠ 0 ∧ x1 ≠ 6 ∧ fzero (toFP 1 (Univ.substVar 0 (cN x1) Dp)) = true then
    some (sStep [[], [], [], divLin 0 x1 Dp] 1 [0, 0, 0, 0, 1] one 1)
  else vertFinal F2 F3 Dp x1

/-- Finish with the line `X = x₁`. -/
def withVert23 (pre : List Step) (F2 F3 Dp : QPoly) (x1 : ℕ) : Built :=
  match vertFinal23 F2 F3 Dp x1 with
  | some st => ⟨pre ++ [st], none, false, true⟩
  | none => ⟨[], none, false, false⟩

/-- The derivation of a fibre (the builder of `Cen22.build` with the two `D ≡ 0` steps). -/
def build23 (f : Fib) (F2 F3 Dp : QPoly) : Built :=
  let a : ZMod 7 := f.a
  let b : ZMod 7 := f.b
  let d : ZMod 7 := f.d
  let u : ZMod 7 := f.u
  let v : ZMod 7 := f.v
  let rho : ZMod 7 := f.rho
  let al0 := 4 * u * u - rho * a
  let al1 := -rho
  let be0 := 4 * d * u * u - b * u * v + 4 * a * v * v - rho * (a * d - b * b)
  let be1 := 4 * v * v - rho * d
  let res := al0 * be1 - al1 * be0
  if al0 = 0 ∧ al1 = 0 then
    if be1 = 0 then
      (if be0 = 0 then ⟨[], none, false, false⟩
      else ⟨[sStep [one] be0.val [] one 1], none, false, true⟩)
    else
      let x1 := (-be0 * finv be1).val
      withVert23 [sStep [one] be1.val [] (linVar nvB 0 x1) 1] F2 F3 Dp x1
  else if al1 = 0 then genBuild f F2 F3 al0 al1 be0 be1 (finv al0) 0
  else if res ≠ 0 then
    genBuild f F2 F3 al0 al1 be0 be1 (be1 * finv res) (-al1 * finv res)
  else
    let x1 := (-al0 * finv al1).val
    let y1 := (-be1 * finv al1).val
    let L1 := linVar nvB 0 x1
    if y1 = 0 then withVert23 [sStep [one] al1.val [0, 0, 1, 0, 0] L1 1] F2 F3 Dp x1
    else if y1 = 6 then withVert23 [sStep [one] al1.val [0, 0, 0, 1, 0] L1 1] F2 F3 Dp x1
    else if fzero (toFP 0 (Univ.substVar 1 (cN y1) Dp)) = true then
      withVert23 [uStep [] 1 [0, 0, 0, 0, 1] (divLin 1 y1 Dp) (linVar nvB 1 y1),
        sStep [one] al1.val [0, 0, 0, 0, 0, 1] L1 1] F2 F3 Dp x1
    else
      let ld := lineData F2 F3 Dp 1 y1
      if ld.ok then
        let Pb := ofFP 0 ld.P
        let Qb := ofFP 0 ld.Q
        let Uu := mul (mul (pow nvB vX (ld.es.getD 0 0)) (pow nvB (add vX one) (ld.es.getD 1 0)))
          (pow nvB Dp (ld.es.getD 2 0))
        let Mp := divLin 1 y1 (sub (add (mul Pb F2) (mul Qb F3)) (smul (ld.c : ℚ) Uu))
        let aL := mul (zv al1) L1
        withVert23 [sStep [neg Mp, mul aL Pb, mul aL Qb] ((al1 * (ld.c : ZMod 7)).val)
          [ld.es.getD 0 0, ld.es.getD 1 0, 0, 0, ld.es.getD 2 0] L1 1] F2 F3 Dp x1
      else ⟨[], none, false, false⟩

/-- The derivation of a fibre from the chart polynomials. -/
def buildW23 (c : CP) (f : Fib) : Built :=
  build23 f (red7 (sh (specF f c.F2))) (red7 (sh (specF f c.F3))) (red7 (sh (specF f c.D)))

/-- The derivation of a fibre from its polynomials `Q_{2,3}, Q_{3,4}, D`. -/
def buildP23 (F2 F3 D : QPoly) (f : Fib) : Built := build23 f (red7 F2) (red7 F3) (red7 D)

/-- **The check of a fibre**, from its polynomials `E₀, Q_{2,3}, Q_{3,4}, D`. -/
def fibCheckP23 (E0 F2 F3 D : QPoly) (f : Fib) : Bool :=
  shOK E0 && shOK F2 && shOK F3 && shOK D &&
    fibCheckB (buildP23 (sh F2) (sh F3) (sh D) f) [sh E0, sh F2, sh F3]
      [vX, add vX one, vY, add vY one, sh D]

/-- The check of a fibre, from the chart polynomials. -/
def fibCheckW23 (c : CP) (f : Fib) : Bool :=
  fibCheckP23 (specF f c.E0) (specF f c.F2) (specF f c.F3) (specF f c.D) f

/-! ## The census -/

/-- The eight directions and the seven values of `ρ` of one matrix residue. -/
def census23UV (E F2 F3 D : QPoly) (a b d u v : ℕ) : Bool :=
  (List.range 7).all fun (rho : ℕ) =>
    isCurve23 ⟨a, b, d, u, v, rho⟩ ||
      fibCheckP23 (specR rho E) (specR rho F2) (specR rho F3) (specR rho D) ⟨a, b, d, u, v, rho⟩

/-- The census for one matrix residue. -/
def census23ABD (E F2 F3 D : QPoly) (a b d : ℕ) : Bool :=
  dirs.all fun (uv : ℕ × ℕ) =>
    census23UV (specUV uv.1 uv.2 E) (specUV uv.1 uv.2 F2) (specUV uv.1 uv.2 F3)
      (specUV uv.1 uv.2 D) a b d uv.1 uv.2

/-- The census for the residues of `M23` with first entry `a`. -/
def census23A (c : CP) (a : ℕ) : Bool :=
  (List.range 7).all fun (b : ℕ) => (List.range 7).all fun (d : ℕ) =>
    !inM a b d ||
      census23ABD (specABD a b d c.E0) (specABD a b d c.F2) (specABD a b d c.F3)
        (specABD a b d c.D) a b d

/-- **The leading census of Lemma 23.8**: all 8232 fibres. -/
def census23All : Bool := (List.range 7).all fun (a : ℕ) => census23A cp0 a

/-! ## Inspection (not part of the proofs) -/

/-- The status of a fibre, as in `Cen22.fibStatus`. -/
def fibStatus23 (c : CP) (f : Fib) : ℕ :=
  let bt := buildW23 c f
  if (shOK (specF f c.E0) && shOK (specF f c.F2) && shOK (specF f c.F3) &&
      shOK (specF f c.D)) = false then 6
  else if bt.ok = false then 3
  else if bt.curve then 2
  else
    (match run nvB bt.steps (S0W c f) (U0W c f) with
    | none => 4
    | some SU => if endOK bt.pt SU.1 then (if bt.pt.isSome then 1 else 0) else 5)

/-- The fibres of `M23` with first entry `a`. -/
def fibs23Of (a : ℕ) : List Fib :=
  (List.range 7).flatMap fun (b : ℕ) => (List.range 7).flatMap fun (d : ℕ) =>
    if inM a b d then
      (((List.range 7).map fun (v : ℕ) => ((1 : ℕ), v)) ++ [((0 : ℕ), (1 : ℕ))]).flatMap
        fun (uv : ℕ × ℕ) => (List.range 7).map fun (rho : ℕ) => (⟨a, b, d, uv.1, uv.2, rho⟩ : Fib)
    else []

/-- The numbers of fibres of each status `0, …, 6` (curve fibres counted as status `2` only if the
builder says so; `isCurve23` is not consulted), and the first fibres of status `≥ 3`. -/
def stats23Of (c : CP) (fs : List Fib) : List ℕ × List (List ℕ) :=
  let sts := fs.map fun f => (fibStatus23 c f, f)
  let counts := (List.range 7).map fun k => (sts.filter fun x => decide (x.1 = k)).length
  let bad := ((sts.filter fun x => decide (3 ≤ x.1)).take 12).map fun x =>
    [x.1, x.2.a, x.2.b, x.2.d, x.2.u, x.2.v, x.2.rho]
  (counts, bad)

end Cen23

end NahmDR
