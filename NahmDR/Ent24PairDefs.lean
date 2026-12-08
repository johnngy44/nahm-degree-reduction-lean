import NahmDR.Ent24ElimData
import NahmDR.Cen22Defs

/-!
# The entry table for a shift pole: the pairs of directions, definitions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.3.
The matrix is `(tp, 1 + tq; 1 + tq, tg)` and `(p, q, g) ≡ (α, β, γ)` modulo `7`, one of the
`57` normalized directions; the shift has a pole, `τ = 1/C` and `τB ≡ u ∈ 𝔽₇`. A *pair* is
`(α, β, γ; u)`: there are `57 · 7 = 399` of them (the eighth shift direction is the swap
`x ↔ y`). With `T = t/D` and `S = (XY − 1)/D`, the residues of `(X, T, S)` at a place with
`‖t‖ ≤ ‖D‖ < 1` satisfy the reduced equations `R′₂, R′₃, R′₄` at

  `A₁ = αT`,  `A₂ = βT`,  `A₃ = γT`,  `A₄ = S`,  `U = u`

and the determinant relation `S X + T (α − 2βX + γX²) ≡ X` (`Ent24Soft.lean`). In the layout of
ten variables, `S = x₃`, `X = x₆`, and `T` is put at the unused place `x₄`.

* **`T` small** (`‖t‖ < ‖D‖`). Then `S ≡ 1` and the three equations become
  `c₂(X, U) = A`, `c₃(X, U)`, `c₄(X, U)`, the coefficients of `S`, `S²`, `S³`. For all
  directions at once, `shG₂ c₂ + shG₃ c₃ + shG₄ c₄ ≡ X³ (X + 1)²` (`shChk`): no such place.
* **`T` a unit** (`‖t‖ = ‖D‖`). For each pair a derivation in the format of `Deriv7.lean`,
  in two branches.
  - `A(X, u)` a unit (`mainB`): `Φ₃ = T F₃(X)` and `Φ₄ = T F₄(X)` vanish (`Ent24Elim.lean`), and
    `gcd(F₃, F₄)` is computed in `𝔽₇[X]`. It is `0` (a flat pair, then `R′₂ = A S` gives
    `S ≡ 0`), or a unit, or `(X − x₀)^e` up to units; in the last case `Δ̃ ≡ A X` gives `T`
    and the determinant relation gives `S`, unless `A(x₀) = 0` or `Δ(x₀) = 0`.
  - `A(X, u)` small (`degB`): `R′₂` gives `b(X) ≡ 0` for `β̃ = T b(X)`, linear in `X`. Then
    `gcd(A, b)` is a unit, or `X ≡ x₀`; on the line `X = x₀` the determinant relation gives
    `S = σ(T)`, and the gcd of `R′₃`, `R′₄` in `𝔽₇[T]` is computed. For the flat pairs `b = 0`:
    the line is taken from `A` itself if `A` has a root in `𝔽₇`; for the three flat pairs with
    `A` irreducible (`u = 1, 3, 5`), `S ≡ fa · A + fb · R′₃ + fc · (S X + T L − X)` is a literal
    certificate (`flatCert`).

The outcome of a pair (`pairOut`) is `0` (no residue point), `1` (the flat curve `S ≡ 0`) or
`2` (one rational residue point `(x₀, T₀, S₀)`); `prOK` checks the derivations of both branches
with `Deriv7.run`: each ends with the constant `1` or with the polynomials of the outcome
(`needOf`). The builders are not trusted. They follow `tools/ent24/mirror.py`, which finds
`284` pairs without point, the `7` flat pairs and `108` pairs with a point (`96` with `A` a
unit and `12` with `A` small).
-/

namespace NahmDR

namespace Ent24

open Calc QPoly Univ Univ5 Deriv7 Soft24 BP

/-! ## Helpers for the builders (not trusted) -/

/-- `m = xᵢᵏ`. -/
def isMon (m : Mon) (i k : ℕ) : Bool :=
  (List.range nvA).all fun j => m.getD j 0 == (if j = i then k else 0)

/-- The residue of the coefficient of `xᵢᵏ`. -/
def cfA (p : QPoly) (i k : ℕ) : ZMod 7 :=
  p.foldl (fun acc t => if isMon t.1 i k then acc + ((Cen22.q7 t.2 : ℕ) : ZMod 7) else acc)
    (0 : ZMod 7)

/-- The monomial `xᵢᵏ` in ten variables. -/
def monA (i k : ℕ) : Mon := (List.range nvA).map fun j => if j = i then k else 0

/-- The polynomial in the variable `i` with the given coefficient list. -/
def ofA (i : ℕ) (l : FPoly.FP) : QPoly :=
  normalize ((List.range l.length).filterMap fun k =>
    if (l.getD k 0).val = 0 then none else some (monA i k, (((l.getD k 0).val : ℕ) : ℚ)))

/-- `H` with `N − N|_{xᵢ = c} ≡ (xᵢ − c) H`, for a polynomial `c` without `xᵢ`. -/
def divP (i : ℕ) (c N : QPoly) : QPoly :=
  Cen22.red7 (normalize (N.foldl (fun acc t =>
    add acc ((List.range (t.1.getD i 0)).foldl (fun inner j =>
      add inner (mul [(t.1.set i j, t.2)] (pow nvA c (t.1.getD i 0 - 1 - j)))) ([] : QPoly)))
    ([] : QPoly)))

/-- The first root in `𝔽₇`, or `0`. -/
def root7 (h : FPoly.FP) : ℕ :=
  ((List.range 7).filter fun (x : ℕ) => decide (Cen22.fev h (x : ZMod 7) = 0)).headD 0

/-! ## The forms of a pair -/

/-- The specialization to a pair: `A₁ = αT`, `A₂ = βT`, `A₃ = γT`, `U = u`, with `T = x₄`. -/
def spP (α β γ u : ℕ) (f : QPoly) : QPoly :=
  substVar 0 (mul (cA (α : ℚ)) (xA 4)) (substVar 1 (mul (cA (β : ℚ)) (xA 4))
    (substVar 2 (mul (cA (γ : ℚ)) (xA 4)) (substVar 7 (cA (u : ℚ)) f)))

/-- The determinant relation `S X + Λ − X`. -/
def hGP : QPoly := sub (add (mul (xA 3) (xA 6)) lamP) (xA 6)

/-- The small polynomials of the branch "`A` a unit". -/
def mainS (α β γ u : ℕ) : List QPoly :=
  [spP α β γ u Phi3, spP α β γ u Phi4, spP α β γ u (sub dtP (mul aP (xA 6))),
    spP α β γ u hGP, spP α β γ u (add (mul aP (xA 3)) (mul (add (xA 6) (cA 1)) btP))]

/-- The units of the branch "`A` a unit": `X`, `X + 1`, `T`, `A`, `X − u`. -/
def mainU (α β γ u : ℕ) : List QPoly :=
  [xA 6, add (xA 6) (cA 1), xA 4, spP α β γ u aP, spP α β γ u softF]

/-- The small polynomials of the branch "`A` small". -/
def degS (α β γ u : ℕ) : List QPoly :=
  [spP α β γ u aP, spP α β γ u (Rr 2), spP α β γ u (Rr 3), spP α β γ u (Rr 4),
    spP α β γ u hGP]

/-- The units of the branch "`A` small": `X`, `X + 1`, `T`, `X − u`. -/
def degU (α β γ u : ℕ) : List QPoly := [xA 6, add (xA 6) (cA 1), xA 4, spP α β γ u softF]

/-! ## The derivations -/

/-- The result of a builder: the steps and the outcome. `kind = 0`: no residue point;
`1`: the flat curve `S ≡ 0`; `2`: the point `(X, T, S) ≡ (x, t, s)`; `3`: no derivation. -/
structure Bld where
  steps : List Step
  kind : ℕ
  x : ℕ
  t : ℕ
  s : ℕ

/-- The branch "`A` a unit" after `X ≡ x₀` (the step `s1`). -/
def mainPt (M : List QPoly) (Au : FPoly.FP) (s1 : Step) (x0 : ℕ) : Bld :=
  let z : ZMod 7 := (x0 : ZMod 7)
  let cx := cA (x0 : ℚ)
  if Cen22.fev Au z = 0 then
    ⟨[s1, Cen22.sStep [[], [], [], [], [], ofA 6 (FPoly.fdivmod Au [-z, 1]).1] 1
      [0, 0, 0, 1, 0] (const nvA 1) 1], 0, 0, 0, 0⟩
  else
    let D0 := substVar 6 cx (M.getD 2 [])
    let dl := cfA D0 4 1
    let c0 := cfA D0 4 0
    let g5 := neg (divP 6 cx (M.getD 2 []))
    if dl = 0 then
      ⟨[s1, Cen22.sStep [[], [], cA 1, [], [], g5] c0.val [] (const nvA 1) 1], 0, 0, 0, 0⟩
    else
      let T0 := (-c0 * FPoly.finv dl).val
      let H0 := substVar 6 cx (M.getD 3 [])
      let H1 := substVar 4 (cA (T0 : ℚ)) H0
      let cs := cfA H1 3 1
      let c1 := cfA H1 3 0
      let S0 := (-c1 * FPoly.finv cs).val
      ⟨[s1, Cen22.sStep [[], [], cA 1, [], [], g5] dl.val [] (linVar nvA 4 T0) 1,
        Cen22.sStep [[], [], [], cA 1, [], neg (divP 6 cx (M.getD 3 [])),
          neg (divP 4 (cA (T0 : ℚ)) H0)] cs.val [] (linVar nvA 3 S0) 1], 2, x0, T0, S0⟩

/-- The derivation of the branch "`A` a unit". -/
def mainB (α β γ u : ℕ) : Bld :=
  let M := mainS α β γ u
  let F3 := Cen22.toFP 6 (M.getD 0 [])
  let F4 := Cen22.toFP 6 (M.getD 1 [])
  let Au := Cen22.toFP 6 (spP α β γ u aP)
  if FPoly.fzero F3 && FPoly.fzero F4 then
    ⟨[Cen22.sStep [[], [], [], [], cA 1] 1 [0, 0, 0, 1, 0] (linVar nvA 3 0) 1], 1, 0, 0, 0⟩
  else
    let xg := FPoly.fxgcd F3 F4
    let t0 := Cen22.stripF xg.1 [0, 1]
    let t1 := Cen22.stripF t0.2 [1, 1]
    let t2 := Cen22.stripF t1.2 Au
    let t3 := Cen22.stripF t2.2 [-(u : ZMod 7), 1]
    let h := FPoly.ftrim t3.2
    let gs := [ofA 6 xg.2.1, ofA 6 xg.2.2]
    let es := [t0.1, t1.1, 1, t2.1, t3.1]
    if h.length = 1 then
      ⟨[Cen22.sStep gs (h.getD 0 0).val es (const nvA 1) 1], 0, 0, 0, 0⟩
    else
      let m := h.length - 1
      let c := FPoly.flead h
      let x0 := root7 h
      if FPoly.feq h (FPoly.fsmul c (FPoly.fpow [-(x0 : ZMod 7), 1] m)) then
        mainPt M Au (Cen22.sStep gs c.val es (linVar nvA 6 x0) m) x0
      else ⟨[], 3, 0, 0, 0⟩

/-- The line `X = x₀` in the branch "`A` small": `N` is the initial small list, `pre` the steps
so far, and `X − x₀` has the index `iX` in the current small list. -/
def fibreB (N : List QPoly) (pre : List Step) (x0 iX : ℕ) : Bld :=
  let cx := cA (x0 : ℚ)
  let H0 := substVar 6 cx (N.getD 4 [])
  let cs := cfA H0 3 1
  let cl := cfA H0 4 1
  let c1 := cfA H0 3 0
  let k : ZMod 7 := -cl * FPoly.finv cs
  let sig := add (cA (((-c1 * FPoly.finv cs).val : ℕ) : ℚ)) (mul (cA ((k.val : ℕ) : ℚ)) (xA 4))
  let rS := sub (xA 3) sig
  let sSig := Cen22.sStep ((List.range (iX + 1)).map fun j =>
    if j = 4 then cA 1 else if j = iX then neg (divP 6 cx (N.getD 4 [])) else ([] : QPoly))
    cs.val [] rS 1
  let A3 := substVar 6 cx (N.getD 2 [])
  let A4 := substVar 6 cx (N.getD 3 [])
  let P3 := Cen22.red7 (normalize (substVar 3 sig A3))
  let P4 := Cen22.red7 (normalize (substVar 3 sig A4))
  let s3 := Cen22.sStep ((List.range (iX + 2)).map fun j =>
    if j = 2 then cA 1 else if j = iX then neg (divP 6 cx (N.getD 2 []))
    else if j = iX + 1 then neg (divP 3 sig A3) else ([] : QPoly)) 1 [] P3 1
  let s4 := Cen22.sStep ((List.range (iX + 3)).map fun j =>
    if j = 3 then cA 1 else if j = iX then neg (divP 6 cx (N.getD 3 []))
    else if j = iX + 1 then neg (divP 3 sig A4) else ([] : QPoly)) 1 [] P4 1
  let xg := FPoly.fxgcd (Cen22.toFP 4 P3) (Cen22.toFP 4 P4)
  let t0 := Cen22.stripF xg.1 [0, 1]
  let h := FPoly.ftrim t0.2
  let gs := ((List.range (iX + 4)).map fun j =>
    if j = iX + 2 then ofA 4 xg.2.1 else if j = iX + 3 then ofA 4 xg.2.2 else ([] : QPoly))
  let es := [0, 0, t0.1, 0]
  if h.length = 1 then
    ⟨pre ++ [sSig, s3, s4, Cen22.sStep gs (h.getD 0 0).val es (const nvA 1) 1], 0, 0, 0, 0⟩
  else
    let m := h.length - 1
    let c := FPoly.flead h
    let T0 := root7 h
    if FPoly.feq h (FPoly.fsmul c (FPoly.fpow [-(T0 : ZMod 7), 1] m)) then
      let S0 := (-c1 * FPoly.finv cs + k * (T0 : ZMod 7)).val
      ⟨pre ++ [sSig, s3, s4, Cen22.sStep gs c.val es (linVar nvA 4 T0) m,
        Cen22.sStep ((List.range (iX + 5)).map fun j =>
          if j = iX + 1 then cA 1 else if j = iX + 4 then cA ((k.val : ℕ) : ℚ)
          else ([] : QPoly)) 1 [] (linVar nvA 3 S0) 1], 2, x0, T0, S0⟩
    else ⟨[], 3, 0, 0, 0⟩

/-- From `gs · S ≡ X^{e₀} (X + 1)^{e₁} (X − u)^{e₃} g(X)`: no point, or the line `X = x₀`. -/
def degRoot (N : List QPoly) (pre : List Step) (gs : List QPoly) (es : List ℕ) (g : FPoly.FP)
    (iX : ℕ) : Bld :=
  let h := FPoly.ftrim g
  if h.length = 1 then
    ⟨pre ++ [Cen22.sStep gs (h.getD 0 0).val es (const nvA 1) 1], 0, 0, 0, 0⟩
  else
    let m := h.length - 1
    let c := FPoly.flead h
    let x0 := root7 h
    if FPoly.feq h (FPoly.fsmul c (FPoly.fpow [-(x0 : ZMod 7), 1] m)) then
      fibreB N (pre ++ [Cen22.sStep gs c.val es (linVar nvA 6 x0) m]) x0 iX
    else ⟨[], 3, 0, 0, 0⟩

/-! ## The flat pairs with `A` irreducible -/

/-- The cofactor of `A` for the flat pair `(1, 1, 1, 1)` (12 terms). -/
def fc1a : QPoly := [
  ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0], 3), ([0, 0, 0, 0, 1, 0, 0, 0, 0, 0], 4),
  ([0, 0, 0, 0, 1, 0, 1, 0, 0, 0], 6), ([0, 0, 0, 0, 1, 0, 2, 0, 0, 0], 4),
  ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0], 1), ([0, 0, 0, 1, 1, 0, 1, 0, 0, 0], 5),
  ([0, 0, 0, 1, 1, 0, 2, 0, 0, 0], 2), ([0, 0, 0, 1, 1, 0, 3, 0, 0, 0], 6),
  ([0, 0, 0, 1, 1, 0, 4, 0, 0, 0], 4), ([0, 0, 0, 1, 1, 0, 5, 0, 0, 0], 4),
  ([0, 0, 0, 2, 0, 0, 3, 0, 0, 0], 6), ([0, 0, 0, 2, 0, 0, 4, 0, 0, 0], 6)]

/-- The cofactor of `R′₃` for the flat pair `(1, 1, 1, 1)`. -/
def fc1b : QPoly := [
  ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0], 5)]

/-- The cofactor of the determinant relation for the flat pair `(1, 1, 1, 1)`. -/
def fc1c : QPoly := [
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 3), ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0], 5),
  ([0, 0, 0, 0, 0, 0, 2, 0, 0, 0], 3), ([0, 0, 0, 1, 0, 0, 1, 0, 0, 0], 6),
  ([0, 0, 0, 1, 0, 0, 2, 0, 0, 0], 3)]

/-- The cofactor of `A` for the flat pair `(1, 5, 4, 3)` (11 terms). -/
def fc3a : QPoly := [
  ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0], 5), ([0, 0, 0, 1, 1, 0, 0, 0, 0, 0], 4),
  ([0, 0, 0, 1, 1, 0, 1, 0, 0, 0], 4), ([0, 0, 0, 1, 1, 0, 2, 0, 0, 0], 6),
  ([0, 0, 0, 1, 1, 0, 3, 0, 0, 0], 4), ([0, 0, 0, 1, 1, 0, 4, 0, 0, 0], 4),
  ([0, 0, 0, 1, 1, 0, 5, 0, 0, 0], 6), ([0, 0, 0, 2, 0, 0, 1, 0, 0, 0], 1),
  ([0, 0, 0, 2, 0, 0, 2, 0, 0, 0], 5), ([0, 0, 0, 2, 0, 0, 3, 0, 0, 0], 1),
  ([0, 0, 0, 2, 0, 0, 4, 0, 0, 0], 4)]

/-- The cofactor of `R′₃` for the flat pair `(1, 5, 4, 3)`. -/
def fc3b : QPoly := [
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 1), ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0], 1)]

/-- The cofactor of the determinant relation for the flat pair `(1, 5, 4, 3)`. -/
def fc3c : QPoly := [
  ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0], 5), ([0, 0, 0, 1, 0, 0, 1, 0, 0, 0], 5)]

/-- The cofactor of `A` for the flat pair `(1, 3, 2, 5)` (15 terms). -/
def fc5a : QPoly := [
  ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0], 1), ([0, 0, 0, 0, 1, 0, 0, 0, 0, 0], 6),
  ([0, 0, 0, 0, 1, 0, 1, 0, 0, 0], 6), ([0, 0, 0, 0, 1, 0, 2, 0, 0, 0], 5),
  ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0], 3), ([0, 0, 0, 1, 0, 0, 1, 0, 0, 0], 5),
  ([0, 0, 0, 1, 1, 0, 0, 0, 0, 0], 4), ([0, 0, 0, 1, 1, 0, 1, 0, 0, 0], 6),
  ([0, 0, 0, 1, 1, 0, 2, 0, 0, 0], 1), ([0, 0, 0, 1, 1, 0, 3, 0, 0, 0], 1),
  ([0, 0, 0, 1, 1, 0, 4, 0, 0, 0], 2), ([0, 0, 0, 1, 1, 0, 5, 0, 0, 0], 5),
  ([0, 0, 0, 2, 0, 0, 2, 0, 0, 0], 6), ([0, 0, 0, 2, 0, 0, 3, 0, 0, 0], 1),
  ([0, 0, 0, 2, 0, 0, 4, 0, 0, 0], 2)]

/-- The cofactor of `R′₃` for the flat pair `(1, 3, 2, 5)`. -/
def fc5b : QPoly := [
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 5), ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0], 4)]

/-- The cofactor of the determinant relation for the flat pair `(1, 3, 2, 5)`. -/
def fc5c : QPoly := [
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 5), ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0], 5),
  ([0, 0, 0, 0, 0, 0, 2, 0, 0, 0], 1), ([0, 0, 0, 1, 0, 0, 0, 0, 0, 0], 3),
  ([0, 0, 0, 1, 0, 0, 1, 0, 0, 0], 5), ([0, 0, 0, 1, 0, 0, 2, 0, 0, 0], 6)]

/-- The literal certificates `S ≡ fa · A + fb · R′₃ + fc · (S X + T L − X)` of the three flat
pairs with `A` irreducible (computed with Singular, `tools/ent24/flat49.py`). -/
def flatCert (α β γ u : ℕ) : Option Step :=
  if α = 1 ∧ β = 1 ∧ γ = 1 ∧ u = 1 then
    some (Cen22.sStep [fc1a, [], fc1b, [], fc1c] 1 [] (linVar nvA 3 0) 1)
  else if α = 1 ∧ β = 5 ∧ γ = 4 ∧ u = 3 then
    some (Cen22.sStep [fc3a, [], fc3b, [], fc3c] 1 [] (linVar nvA 3 0) 1)
  else if α = 1 ∧ β = 3 ∧ γ = 2 ∧ u = 5 then
    some (Cen22.sStep [fc5a, [], fc5b, [], fc5c] 1 [] (linVar nvA 3 0) 1)
  else none

/-- The derivation of the branch "`A` small". -/
def degB (α β γ u : ℕ) : Bld :=
  let N := degS α β γ u
  let Au := Cen22.toFP 6 (N.getD 0 [])
  let b := Cen22.toFP 6 (spP α β γ u btP)
  let uu : FPoly.FP := [-(u : ZMod 7), 1]
  if FPoly.fzero b then
    (match flatCert α β γ u with
    | some st => ⟨[st], 1, 0, 0, 0⟩
    | none =>
      let t0 := Cen22.stripF Au [0, 1]
      let t1 := Cen22.stripF t0.2 [1, 1]
      let t2 := Cen22.stripF t1.2 uu
      degRoot N [] [cA 1] [t0.1, t1.1, 0, t2.1] t2.2 5)
  else
    let xg := FPoly.fxgcd Au b
    let t0 := Cen22.stripF xg.1 [0, 1]
    let t1 := Cen22.stripF t0.2 [1, 1]
    let t2 := Cen22.stripF t1.2 uu
    degRoot N [Cen22.sStep [neg (xA 3), cA 1] 1 [0, 1, 1, 0] (ofA 6 b) 1]
      [ofA 6 xg.2.1, [], [], [], [], ofA 6 xg.2.2] [t0.1, t1.1, 0, t2.1] t2.2 6

/-! ## The check of a pair -/

/-- The outcome of a pair: `(kind, x₀, T₀, S₀)`. -/
def pairOut (α β γ u : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if (mainB α β γ u).kind = 0 then
    ((degB α β γ u).kind, (degB α β γ u).x, (degB α β γ u).t, (degB α β γ u).s)
  else ((mainB α β γ u).kind, (mainB α β γ u).x, (mainB α β γ u).t, (mainB α β γ u).s)

/-- The polynomials that are small for an outcome: `S` on the flat curve; `X − x₀`, `T − T₀`,
`S − S₀` at a point; the constant `1` if there is no residue point. -/
def needOf (o : ℕ × ℕ × ℕ × ℕ) : List QPoly :=
  if o.1 = 1 then [linVar nvA 3 0]
  else if o.1 = 2 then [linVar nvA 6 o.2.1, linVar nvA 4 o.2.2.1, linVar nvA 3 o.2.2.2]
  else [const nvA 1]

/-- The check of a derivation: it is accepted by `Deriv7.run` and ends with the constant `1`
or with all the polynomials of `need`. -/
def chkA (steps : List Step) (S U need : List QPoly) : Bool :=
  match run nvA steps S U with
  | none => false
  | some SU => decide (const nvA 1 ∈ SU.1) || need.all fun q => decide (q ∈ SU.1)

/-- **The check of a pair**: both branches end with the constant `1` or with the outcome. -/
def prOK (α β γ u : ℕ) : Bool :=
  chkA (mainB α β γ u).steps (mainS α β γ u) (mainU α β γ u) (needOf (pairOut α β γ u)) &&
    chkA (degB α β γ u).steps (degS α β γ u) (degU α β γ u) (needOf (pairOut α β γ u))

/-- The `57` normalized directions `(1 : β : γ)`, `(0 : 1 : γ)`, `(0 : 0 : 1)`. -/
def dirs57 : List (ℕ × ℕ × ℕ) :=
  ((List.range 7).flatMap fun b => (List.range 7).map fun g => (1, b, g)) ++
    ((List.range 7).map fun g => (0, 1, g)) ++ [(0, 0, 1)]

/-- The check of all `399` pairs. -/
def prChk : Bool := dirs57.all fun d => (List.range 7).all fun u => prOK d.1 d.2.1 d.2.2 u

/-- The pairs that are not checked (for inspection; it is empty). -/
def prBad : List (ℕ × ℕ × ℕ × ℕ) :=
  dirs57.flatMap fun d => ((List.range 7).filter fun u => !prOK d.1 d.2.1 d.2.2 u).map fun u =>
    (d.1, d.2.1, d.2.2, u)

/-- The number of pairs with the outcome `k` (for inspection: `284`, `7`, `108` for
`k = 0, 1, 2`). -/
def prCount (k : ℕ) : ℕ :=
  (dirs57.map fun d =>
    ((List.range 7).filter fun u => (pairOut d.1 d.2.1 d.2.2 u).1 == k).length).sum

/-! ## The shallow row: `T` small -/

/-- The cofactor of `c_2` in the shallow identity (28 terms). -/
def shG2 : QPoly := [
  ([0, 0, 0, 0, 0, 0, 1, 1, 0, 0], 2), ([0, 0, 0, 0, 0, 0, 1, 2, 0, 0], 3),
  ([0, 0, 0, 0, 0, 0, 1, 3, 0, 0], 4), ([0, 0, 0, 0, 0, 0, 1, 4, 0, 0], 4),
  ([0, 0, 0, 0, 0, 0, 1, 6, 0, 0], 2), ([0, 0, 0, 0, 0, 0, 2, 2, 0, 0], 1),
  ([0, 0, 0, 0, 0, 0, 2, 3, 0, 0], 4), ([0, 0, 0, 0, 0, 0, 2, 4, 0, 0], 1),
  ([0, 0, 0, 0, 0, 0, 2, 6, 0, 0], 6), ([0, 0, 0, 0, 0, 0, 3, 0, 0, 0], 1),
  ([0, 0, 0, 0, 0, 0, 3, 2, 0, 0], 5), ([0, 0, 0, 0, 0, 0, 3, 3, 0, 0], 1),
  ([0, 0, 0, 0, 0, 0, 3, 4, 0, 0], 5), ([0, 0, 0, 0, 0, 0, 3, 5, 0, 0], 3),
  ([0, 0, 0, 0, 0, 0, 3, 6, 0, 0], 6), ([0, 0, 0, 0, 0, 0, 4, 1, 0, 0], 5),
  ([0, 0, 0, 0, 0, 0, 4, 2, 0, 0], 4), ([0, 0, 0, 0, 0, 0, 4, 3, 0, 0], 5),
  ([0, 0, 0, 0, 0, 0, 4, 4, 0, 0], 2), ([0, 0, 0, 0, 0, 0, 4, 5, 0, 0], 2),
  ([0, 0, 0, 0, 0, 0, 5, 0, 0, 0], 2), ([0, 0, 0, 0, 0, 0, 5, 1, 0, 0], 5),
  ([0, 0, 0, 0, 0, 0, 5, 2, 0, 0], 3), ([0, 0, 0, 0, 0, 0, 5, 3, 0, 0], 1),
  ([0, 0, 0, 0, 0, 0, 6, 0, 0, 0], 1), ([0, 0, 0, 0, 0, 0, 6, 1, 0, 0], 6),
  ([0, 0, 0, 0, 0, 0, 6, 2, 0, 0], 5), ([0, 0, 0, 0, 0, 0, 6, 3, 0, 0], 4)]

/-- The cofactor of `c_3` in the shallow identity (11 terms). -/
def shG3 : QPoly := [
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 4), ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0], 6),
  ([0, 0, 0, 0, 0, 0, 0, 2, 0, 0], 1), ([0, 0, 0, 0, 0, 0, 0, 3, 0, 0], 1),
  ([0, 0, 0, 0, 0, 0, 0, 5, 0, 0], 4), ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0], 3),
  ([0, 0, 0, 0, 0, 0, 1, 1, 0, 0], 1), ([0, 0, 0, 0, 0, 0, 1, 2, 0, 0], 2),
  ([0, 0, 0, 0, 0, 0, 1, 3, 0, 0], 5), ([0, 0, 0, 0, 0, 0, 1, 4, 0, 0], 6),
  ([0, 0, 0, 0, 0, 0, 1, 5, 0, 0], 1)]

/-- The cofactor of `c_4` in the shallow identity (4 terms). -/
def shG4 : QPoly := [
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 6), ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0], 1),
  ([0, 0, 0, 0, 0, 0, 0, 2, 0, 0], 2), ([0, 0, 0, 0, 0, 0, 0, 3, 0, 0], 3)]

/-- `cⱼ(X, U)`: the form `R′ⱼ` at `A₁ = A₂ = A₃ = 0`, `S = 1`. -/
def shC (j : ℕ) : QPoly :=
  substVar 0 [] (substVar 1 [] (substVar 2 [] (substVar 3 (cA 1) (Rr j))))

/-- `shG₂ c₂ + shG₃ c₃ + shG₄ c₄ ≡ X³ (X + 1)²` modulo `7`, as a derivation of the constant `1`
(the cofactors are computed with Singular, `tools/ent24/shallow.py`). -/
def shChk : Bool :=
  chkA [Cen22.sStep [shG2, shG3, shG4] 1 [3, 2] (const nvA 1) 1] [shC 2, shC 3, shC 4]
    [xA 6, add (xA 6) (cA 1)] [const nvA 1]

/-- The forms `R′ⱼ` do not contain the variable `x₄`. -/
def freeChk : Bool :=
  [2, 3, 4].all fun j => smallOK (normalize (sub (substVar 4 [] (Rr j)) (Rr j)))

end Ent24

end NahmDR
