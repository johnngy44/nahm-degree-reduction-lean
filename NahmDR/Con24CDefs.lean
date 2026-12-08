import NahmDR.Con24LDefs

/-!
# The conic census: the definitions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 17. For each
of the `57 · 7³ = 19551` residue data `(α, β, γ; B, C; ρ)` (direction, shifts, `ρ = t r`), the
residue polynomials `P̂₁, …, P̂₄ ∈ 𝔽₇[h]` are read off the literals (`Con24LDefs.litP`). Except at
the `24` flat data (`flat24`, where all `P̂ⱼ` vanish), a certificate shows:

* `∑ Aⱼ P̂ⱼ = g = hᵃ (h + 1)ᵇ w gp` with `w v = hLᶜ`, `hL = α − 2βh + γh²` (`h L(h)`), `gp ≠ 0`
  and `deg gp ≤ 2` if `ρ = 0`, `≤ 4` otherwise. At a conic place `h ≠ 0`, `h + 1 ≠ 0` and
  `hL(h) ≠ 0` modulo `7`, so the residue of `h` is a root of `gp`.
* `s gp + u Ĵ = c ≠ 0` (unless `gp` is constant), where `Ĵ = (h∂ₕG₁)(∂_δG₂) − (h∂ₕG₂)(∂_δG₁)`
  on the diagonal (`Con24LDefs.litQ`): the minor of `conic_unique` is a unit at two places over
  a root, so the places over a root are unique.

The certificates are computed by untrusted code (`mkCertC`) and checked by `certChk`, `bezChk`.
The literals are specialised in two stages (direction, then shifts and `ρ`), so that every
inner sum is evaluated once per direction.
-/

namespace NahmDR

namespace Con24

open FPoly

/-! ## Specialisation -/

/-- A row with the inner parts evaluated. -/
abbrev CMid := List (ℕ × ℕ × ℕ × ZMod 7)

/-- Evaluate the inner parts of a row at a direction. -/
def dirRow (a b g : ZMod 7) (row : NMid) : CMid :=
  row.map fun t => (t.1, t.2.1, t.2.2.1, evIn a b g t.2.2.2)

/-- Evaluate the inner parts at a direction. -/
def dirC (a b g : ZMod 7) (N : Nest) : List CMid := N.map (dirRow a b g)

/-- The value of an evaluated row at the shifts and `ρ`. -/
def evC (B C r : ZMod 7) : CMid → ZMod 7
  | [] => 0
  | t :: l => B ^ t.1 * (C ^ t.2.1 * r ^ t.2.2.1) * t.2.2.2 + evC B C r l

/-- The coefficient list in `h`. -/
def fpC (B C r : ZMod 7) (L : List CMid) : FP := L.map (evC B C r)

/-- `hL = α − 2βh + γh²`. -/
def hLF (a b g : ZMod 7) : FP := [a, -(b + b), g]

/-! ## Certificates (untrusted) -/

/-- Split off the largest power of `X`. -/
def stripX0 : ℕ → FP → ℕ × FP
  | 0, p => (0, ftrim p)
  | n + 1, p =>
    match ftrim p with
    | a :: l =>
      if a = 0 then
        let r := stripX0 n l
        (r.1 + 1, r.2)
      else (0, a :: l)
    | [] => (0, [])

/-- Split off the common factors with `hL` as often as possible: `(g, w, c)`. -/
def stripL (hL : FP) : ℕ → FP → FP → ℕ → FP × FP × ℕ
  | 0, g, w, c => (g, w, c)
  | n + 1, g, w, c =>
    let d := ftrim (fxgcd g hL).1
    if d.length ≤ 1 then (g, w, c) else stripL hL n (fdivmod g d).1 (fmul w d) (c + 1)

/-- A certificate: `∑ Aⱼ Pⱼ = g = Xᵃ (X + 1)ᵇ w gp`, `w v = hLᶜ`. -/
structure Cert where
  As : List FP
  g : FP
  a : ℕ
  b : ℕ
  w : FP
  v : FP
  c : ℕ
  gp : FP

/-- The certificate for four polynomials. -/
def mkCertC (Ps : List FP) (hL : FP) : Cert :=
  let r1 := fxgcd (Ps.getD 0 []) (Ps.getD 1 [])
  let r2 := fxgcd r1.1 (Ps.getD 2 [])
  let r3 := fxgcd r2.1 (Ps.getD 3 [])
  let As := [fmul r3.2.1 (fmul r2.2.1 r1.2.1), fmul r3.2.1 (fmul r2.2.1 r1.2.2),
    fmul r3.2.1 r2.2.2, r3.2.2]
  let sa := stripX0 (r3.1.length + 1) r3.1
  let sb := fstripX1 (sa.2.length + 1) sa.2
  let sl := stripL hL (sb.2.length + 1) sb.2 [1] 0
  { As := As, g := r3.1, a := sa.1, b := sb.1, w := sl.2.1,
    v := (fdivmod (fpow hL sl.2.2) sl.2.1).1, c := sl.2.2, gp := sl.1 }

/-! ## The checks -/

/-- `∑ Aⱼ Pⱼ = g`, `Xᵃ (X + 1)ᵇ w gp = g`, `w v = hLᶜ`, `gp ≠ 0`, `deg gp ≤ n`. -/
def certChk (Ps : List FP) (hL : FP) (n : ℕ) (k : Cert) : Bool :=
  feq (combo k.As Ps) k.g &&
    (feq (fmul (fpow [0, 1] k.a) (fmul (fpow [1, 1] k.b) (fmul k.w k.gp))) k.g &&
    (feq (fmul k.w k.v) (fpow hL k.c) && (!fzero k.gp && decide (k.gp.length ≤ n + 1))))

/-- `s gp + u J = c` with a constant `c ≠ 0`. -/
def bezChk (gp J : FP) : Bool :=
  let r := fxgcd gp J
  let c := (ftrim r.1).headD 0
  decide (c ≠ 0) && feq (fadd (fmul r.2.1 gp) (fmul r.2.2 J)) [c]

/-- `Ĵ = Q₀ Q₃ − Q₂ Q₁` for `[Q₀, Q₁, Q₂, Q₃] = [h∂ₕG₁, ∂_δG₁, h∂ₕG₂, ∂_δG₂]`. -/
def jmF (Qs : List FP) : FP :=
  fsub (fmul (Qs.getD 0 []) (Qs.getD 3 [])) (fmul (Qs.getD 2 []) (Qs.getD 1 []))

/-- The degree bound: `2` if `ρ = 0`, `4` otherwise. -/
def bnd (r : ZMod 7) : ℕ := if r = 0 then 2 else 4

/-- The residue polynomials at the shifts and `ρ`. -/
def psOf (L : List (List CMid)) (B C r : ZMod 7) : List FP := L.map (fpC B C r)

/-- The certificate of one datum is valid. -/
def entryOK (CP CQ : List (List CMid)) (hL : FP) (B C r : ZMod 7) : Bool :=
  let Ps := psOf CP B C r
  let k := mkCertC Ps hL
  certChk Ps hL (bnd r) k && (decide (k.gp.length ≤ 1) || bezChk k.gp (jmF (psOf CQ B C r)))

/-- The `24` flat data `(α, β, γ, B, C, ρ)`, where `P̂₁ = ⋯ = P̂₄ = 0`. -/
def flat24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 1, 1, 0, 0), (0, 0, 1, 1, 1, 4), (0, 0, 1, 1, 2, 2), (0, 0, 1, 1, 3, 1),
    (0, 0, 1, 1, 4, 1), (0, 0, 1, 1, 5, 2), (0, 0, 1, 1, 6, 4), (0, 0, 1, 2, 3, 1),
    (1, 0, 0, 0, 1, 0), (1, 0, 0, 1, 1, 4), (1, 0, 0, 2, 1, 2), (1, 0, 0, 3, 1, 1),
    (1, 0, 0, 3, 2, 1), (1, 0, 0, 4, 1, 1), (1, 0, 0, 5, 1, 2), (1, 0, 0, 6, 1, 4),
    (1, 6, 1, 0, 0, 0), (1, 6, 1, 1, 6, 4), (1, 6, 1, 2, 5, 2), (1, 6, 1, 3, 3, 1),
    (1, 6, 1, 3, 4, 1), (1, 6, 1, 4, 3, 1), (1, 6, 1, 5, 2, 2), (1, 6, 1, 6, 1, 4)]

/-- The census of one direction. -/
def censusDir (d : ℕ × ℕ × ℕ) : Bool :=
  let CP := litP.map (dirC (d.1 : ZMod 7) (d.2.1 : ZMod 7) (d.2.2 : ZMod 7))
  let CQ := litQ.map (dirC (d.1 : ZMod 7) (d.2.1 : ZMod 7) (d.2.2 : ZMod 7))
  let hL := hLF (d.1 : ZMod 7) (d.2.1 : ZMod 7) (d.2.2 : ZMod 7)
  (List.range 7).all fun B => (List.range 7).all fun C => (List.range 7).all fun r =>
    entryOK CP CQ hL (B : ZMod 7) (C : ZMod 7) (r : ZMod 7) ||
      decide ((d.1, d.2.1, d.2.2, B, C, r) ∈ flat24)

/-- **The conic census.** -/
def censusOK : Bool := Ent24.dirs57.all censusDir

/-- The data whose certificate fails, outside `flat24` (for inspection; it is empty). -/
def censusBad : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  Ent24.dirs57.flatMap fun d =>
    let CP := litP.map (dirC (d.1 : ZMod 7) (d.2.1 : ZMod 7) (d.2.2 : ZMod 7))
    let CQ := litQ.map (dirC (d.1 : ZMod 7) (d.2.1 : ZMod 7) (d.2.2 : ZMod 7))
    let hL := hLF (d.1 : ZMod 7) (d.2.1 : ZMod 7) (d.2.2 : ZMod 7)
    ((List.range 343).filter fun i =>
      !(entryOK CP CQ hL ((i / 49 : ℕ) : ZMod 7) ((i / 7 % 7 : ℕ) : ZMod 7)
          ((i % 7 : ℕ) : ZMod 7) ||
        decide ((d.1, d.2.1, d.2.2, i / 49, i / 7 % 7, i % 7) ∈ flat24))).map fun i =>
      (d.1, d.2.1, d.2.2, i / 49, i / 7 % 7, i % 7)

end Con24

end NahmDR
