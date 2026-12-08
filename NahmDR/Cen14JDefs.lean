import NahmDR.Res14
import NahmDR.Cen14JStr

/-!
# The jet census at the regular centres (Section 14): definitions

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 14.
At every regular matrix residue `(a₀, b₀, d₀)` and every admissible monic factor `φ` of `q̄`
(a centre, of degree `1`, `2` or `3`) the census computes, in the residue ring
`S = 𝔽₇[θ]/(φ)` (`𝔽₇`, `QA n t`, `Cub c₀ c₁ c₂`), for every shift residue `(B, C)`:

* the residues of the eighteen census jets (`JV`: `ρ₂₀, ρ₃₀, ρ₀₁, ρ₁₁` of `h³R`,
  `j₂₀, j₃₀, j₀₁, j₁₁` of `h⁴J₂`, `M₂ = j₀₀/7`, `α₁₀` of `h²A_G`, `k₂₀, k₃₀, k₀₁, k₁₁` of
  `h⁶J₃`, `M₃ = (k₀₀ - qG₃)/7`, `G₃`, `v₂₀, v₀₁` of `h⁴V_G`);
* `cfgOK`: the facts (F1)–(F6) (`ρ₂₀, ρ₀₁, M₂, M₃` units, `G₃ ≡ 0`, `K₂ ≡ 0`), the negation of
  the conclusion of Proposition 14.7 (`H₂` a unit, or `H₃ ≡ 0`, or `T₃ ≡ 0`, or
  `M₂T₃ - M₃H₃` a unit) and the dichotomy `H₂ ≡ 0` or `H₂` a unit;
* `cfgMask`: for each residue `r' ∈ {1, …, 6}` of `7r`, whether the resultant of `Q(ζ)` and
  `P(ζ) = M₃r'D₂² + ζc(ζ)` (Proposition 14.8) is a unit (the centre is not in the support);
* `centreOK`: `q̄(θ) = 0` and `q̄'(θ)` a unit; `fieldOK`: every nonzero element of `S` is a unit.

`covOK`: at each configuration (shift residue, `r'`) at most one entry of a matrix is *open* (not
non-Eisenstein, not killed by `T₂`/`Tr`, and in the support), and it is a rational centre.
-/

set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open NahmDR.QPoly NahmDR.Res14 NahmDR.Mod14 NahmDR.Univ

namespace NahmDR.Cen14J

/-! ## The census polynomials -/

def gR20 : JD := parseJ sR20
def gR30 : JD := parseJ sR30
def gR01 : JD := parseJ sR01
def gR11 : JD := parseJ sR11
def gJ20 : JD := parseJ sJ20
def gJ30 : JD := parseJ sJ30
def gJ01 : JD := parseJ sJ01
def gJ11 : JD := parseJ sJ11
def gM2 : JD := parseJ sM2
def gA10 : JD := parseJ sA10
def gK20 : JD := parseJ sK20
def gK30 : JD := parseJ sK30
def gK01 : JD := parseJ sK01
def gK11 : JD := parseJ sK11
def gM3 : JD := parseJ sM3
def gG3 : JD := parseJ sG3
def gV20 : JD := parseJ sV20
def gV01 : JD := parseJ sV01

/-- `G₃` (Lemma 14.3) and `∂G₃/∂H`, in the chart variables. -/
def G3P : QPoly := Div14.parsePoly37 g3Str
def G3HP : QPoly := Div14.parsePoly37 g3HStr

def zR20 : JZ := toJZ gR20
def zR30 : JZ := toJZ gR30
def zR01 : JZ := toJZ gR01
def zR11 : JZ := toJZ gR11
def zJ20 : JZ := toJZ gJ20
def zJ30 : JZ := toJZ gJ30
def zJ01 : JZ := toJZ gJ01
def zJ11 : JZ := toJZ gJ11
def zM2 : JZ := toJZ gM2
def zA10 : JZ := toJZ gA10
def zK20 : JZ := toJZ gK20
def zK30 : JZ := toJZ gK30
def zK01 : JZ := toJZ gK01
def zK11 : JZ := toJZ gK11
def zM3 : JZ := toJZ gM3
def zG3 : JZ := toJZ gG3
def zV20 : JZ := toJZ gV20
def zV01 : JZ := toJZ gV01

/-! ## Tables and values -/

/-- The residue tables at a matrix residue. -/
structure RT where
  (r20 r30 r01 r11 j20 j30 j01 j11 m2 a10 k20 k30 k01 k11 m3 g3 v20 v01 :
    List ((ℕ × ℕ) × List (ℕ × F7)))

/-- The tables at a centre. -/
structure BT (S : Type*) where
  (r20 r30 r01 r11 j20 j30 j01 j11 m2 a10 k20 k30 k01 k11 m3 g3 v20 v01 : List ((ℕ × ℕ) × S))

/-- The eighteen census values at one configuration. -/
structure JV (S : Type*) where
  (r20 r30 r01 r11 j20 j30 j01 j11 m2 a10 k20 k30 k01 k11 m3 g3 v20 v01 : S)

def rtAt (v : ℕ → F7) : RT :=
  ⟨rtab zR20 v, rtab zR30 v, rtab zR01 v, rtab zR11 v, rtab zJ20 v, rtab zJ30 v, rtab zJ01 v,
    rtab zJ11 v, rtab zM2 v, rtab zA10 v, rtab zK20 v, rtab zK30 v, rtab zK01 v, rtab zK11 v,
    rtab zM3 v, rtab zG3 v, rtab zV20 v, rtab zV01 v⟩

def btAt {S : Type*} [CommRing S] (κ : F7 →+* S) (θ : S) (R : RT) : BT S :=
  ⟨btab κ θ R.r20, btab κ θ R.r30, btab κ θ R.r01, btab κ θ R.r11, btab κ θ R.j20,
    btab κ θ R.j30, btab κ θ R.j01, btab κ θ R.j11, btab κ θ R.m2, btab κ θ R.a10,
    btab κ θ R.k20, btab κ θ R.k30, btab κ θ R.k01, btab κ θ R.k11, btab κ θ R.m3,
    btab κ θ R.g3, btab κ θ R.v20, btab κ θ R.v01⟩

def jvAt {S : Type*} [CommRing S] (κ : F7 →+* S) (T : BT S) (B C : F7) : JV S :=
  ⟨bval κ B C T.r20, bval κ B C T.r30, bval κ B C T.r01, bval κ B C T.r11, bval κ B C T.j20,
    bval κ B C T.j30, bval κ B C T.j01, bval κ B C T.j11, bval κ B C T.m2, bval κ B C T.a10,
    bval κ B C T.k20, bval κ B C T.k30, bval κ B C T.k01, bval κ B C T.k11, bval κ B C T.m3,
    bval κ B C T.g3, bval κ B C T.v20, bval κ B C T.v01⟩

/-! ## The checks at one configuration -/

/-- (F1)–(F6), the negation of Proposition 14.7, and `H₂ ≡ 0` or a unit. -/
def cfgOK {S : Type*} [CommRing S] [DecidableEq S] (inv : S → S) (J : JV S) : Bool :=
  let i01 := inv J.r01
  let D2 := -J.r20 * i01
  let D3 := -(J.r30 + J.r11 * D2) * i01
  let H2 := J.j20 + J.j01 * D2
  let H3 := J.j30 + J.j01 * D3 + J.j11 * D2
  let K2 := J.k20 + J.k01 * D2
  let T3 := J.k30 + J.k01 * D3 + J.k11 * D2
  let X := J.m2 * T3 - J.m3 * H3
  decide (J.r20 * inv J.r20 = 1) && decide (J.r01 * i01 = 1) && decide (J.m2 * inv J.m2 = 1) &&
    decide (J.m3 * inv J.m3 = 1) && decide (J.g3 = 0) && decide (K2 = 0) &&
    (decide (H2 * inv H2 = 1) || decide (H3 = 0) || decide (T3 = 0) || decide (X * inv X = 1)) &&
    (decide (H2 = 0) || decide (H2 * inv H2 = 1))

/-- For `r' = k + 1`, `k < 6`: is the resultant of `Q` and `P` a unit? -/
def cfgMask {S : Type*} [CommRing S] [DecidableEq S] (κ : F7 →+* S) (inv : S → S) (θ : S)
    (J : JV S) : List Bool :=
  let i01 := inv J.r01
  let D2 := -J.r20 * i01
  let D3 := -(J.r30 + J.r11 * D2) * i01
  let H2 := J.j20 + J.j01 * D2
  let T3 := J.k30 + J.k01 * D3 + J.k11 * D2
  let V2 := J.v20 + J.v01 * D2
  let q0 := H2
  let q1 := θ ^ 2 * J.a10
  let q2 := κ (qmod 1 (36 / 5)) * θ ^ 4
  let c0 := T3
  let c1 := J.k01 * θ ^ 3 * D2 * i01 + θ ^ 2 * V2
  let c2 := κ (qmod 1 (138 / 5)) * θ ^ 4 * J.a10
  let c3 := κ (qmod 1 (2652 / 25)) * θ ^ 6
  let i2 := inv q2
  let A2 := c3 * i2
  let A1 := (c2 - A2 * q1) * i2
  let A0 := (c1 - A2 * q0 - A1 * q1) * i2
  let s1 := c0 - A1 * q0 - A0 * q1
  (List.range 6).map fun k =>
    let s0 := J.m3 * κ ((k + 1 : ℕ) : F7) * D2 ^ 2 - A0 * q0
    let res := q0 * s1 * s1 - q1 * s0 * s1 + q2 * s0 * s0
    decide (res * inv res = 1)

/-- `q̄(θ)`, with the coefficients of `q` computed in `𝔽₇` (only `+` and `*` in `S`). -/
def qAt {S : Type*} [CommRing S] (κ : F7 →+* S) (θ : S) (a0 b0 d0 : F7) : S :=
  κ (Cubic22.k3 d0) * (θ * θ * θ) + κ (Cubic22.k2 b0 d0) * (θ * θ) + κ (Cubic22.k1 a0 b0) * θ +
    κ (Cubic22.k0 a0 b0)

/-- `q̄'(θ)`, likewise. -/
def dqAt {S : Type*} [CommRing S] (κ : F7 →+* S) (θ : S) (a0 b0 d0 : F7) : S :=
  κ (3 * Cubic22.k3 d0) * (θ * θ) + κ (2 * Cubic22.k2 b0 d0) * θ + κ (Cubic22.k1 a0 b0)

/-- The centre: `q̄(θ) = 0`, `q̄'(θ)` a unit. -/
def centreOK {S : Type*} [CommRing S] [DecidableEq S] (κ : F7 →+* S) (inv : S → S) (θ : S)
    (a0 b0 d0 : F7) : Bool :=
  decide (qAt κ θ a0 b0 d0 = 0) && decide (dqAt κ θ a0 b0 d0 * inv (dqAt κ θ a0 b0 d0) = 1)

theorem qAt_eq {S : Type*} [CommRing S] (κ : F7 →+* S) (θ : S) (a0 b0 d0 : F7) :
    qAt κ θ a0 b0 d0 = Cubic22.qcub (κ a0) (κ b0) (κ d0) θ := by
  rw [Cubic22.qcub_eq]
  simp only [qAt, Cubic22.k3, Cubic22.k2, Cubic22.k1, Cubic22.k0, map_mul, map_sub, map_add,
    map_neg, map_pow, map_one, map_ofNat]
  ring

theorem dqAt_eq {S : Type*} [CommRing S] (κ : F7 →+* S) (θ : S) (a0 b0 d0 : F7) :
    dqAt κ θ a0 b0 d0 = Cubic22.dqcub (κ a0) (κ b0) (κ d0) θ := by
  rw [Cubic22.dqcub_eq]
  simp only [dqAt, Cubic22.k3, Cubic22.k2, Cubic22.k1, map_mul, map_sub, map_add, map_neg,
    map_pow, map_one, map_ofNat]
  ring

/-- **What `centreOK` says**: `q̄(θ) = 0` and `q̄'(θ)` is invertible. -/
theorem centreOK_spec {S : Type*} [CommRing S] [DecidableEq S] {κ : F7 →+* S} {inv : S → S}
    {θ : S} {a0 b0 d0 : F7} (h : centreOK κ inv θ a0 b0 d0 = true) :
    Cubic22.qcub (κ a0) (κ b0) (κ d0) θ = 0 ∧
      Cubic22.dqcub (κ a0) (κ b0) (κ d0) θ * inv (Cubic22.dqcub (κ a0) (κ b0) (κ d0) θ) = 1 := by
  unfold centreOK at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, qAt_eq, dqAt_eq] at h
  exact h

/-- Every nonzero element of the list is a unit. -/
def fieldOK {S : Type*} [CommRing S] [DecidableEq S] (inv : S → S) (L : List S) : Bool :=
  L.all fun x => decide (x = 0) || decide (x * inv x = 1)

/-- All checks at a centre: the result for every configuration `n = 7B + C`. -/
def entRes {S : Type*} [CommRing S] [DecidableEq S] (κ : F7 →+* S) (inv : S → S) (θ : S)
    (R : RT) : Bool × List (List Bool) :=
  let T := btAt κ θ R
  let res := (List.range 49).map fun n =>
    let J := jvAt κ T ((n / 7 : ℕ) : F7) ((n % 7 : ℕ) : F7)
    (cfgOK inv J, cfgMask κ inv θ J)
  (res.all fun x => x.1, res.map fun x => x.2)

/-- The elements of `𝔽₇[θ]`. -/
def eltsQ (n t : F7) : List (QA n t) :=
  (List.range 49).map fun i => ⟨((i / 7 : ℕ) : F7), ((i % 7 : ℕ) : F7)⟩

/-- The elements of `Cub`. -/
def eltsC (c0 c1 c2 : F7) : List (Cub c0 c1 c2) :=
  (List.range 343).map fun i => ⟨((i / 49 : ℕ) : F7), ((i / 7 % 7 : ℕ) : F7), ((i % 7 : ℕ) : F7)⟩

/-! ## Entries -/

/-- A centre: the monic factor `X^f + m_{f-1}X^{f-1} + … + m₀` (`m` ascending), the shift
residues at which it is killed (`T₂`/`Tr`, `Cen14`/`Cen14Q`), the non-Eisenstein flag. -/
structure CEnt where
  m : List ℕ
  kill : List (ℕ × ℕ)
  nonE : Bool
deriving DecidableEq, Repr

/-- A matrix residue with its centres. -/
structure CMat where
  a : ℕ
  b : ℕ
  d : ℕ
  ents : List CEnt
deriving Repr

/-- The census at one centre, in its residue ring. -/
def entCheck (a0 b0 d0 : F7) (R : RT) (e : CEnt) : Bool × List (List Bool) :=
  match e.m with
  | [m0] =>
    let r := entRes (RingHom.id F7) (finv 7) (-(m0 : F7)) R
    (centreOK (RingHom.id F7) (finv 7) (-(m0 : F7)) a0 b0 d0 && r.1, r.2)
  | [m0, m1] =>
    let κ : KH (QA (-(m0 : F7)) (-(m1 : F7))) := qκ
    let r := entRes κ (finv 49) qθ R
    (centreOK κ (finv 49) qθ a0 b0 d0 && fieldOK (finv 49) (eltsQ (-(m0 : F7)) (-(m1 : F7))) && r.1, r.2)
  | [m0, m1, m2] =>
    let κ : KH (Cub (-(m0 : F7)) (-(m1 : F7)) (-(m2 : F7))) := cκ
    let r := entRes κ (finv 343) cθ R
    (centreOK κ (finv 343) cθ a0 b0 d0 && fieldOK (finv 343) (eltsC (-(m0 : F7)) (-(m1 : F7)) (-(m2 : F7))) && r.1, r.2)
  | _ => (false, [])

/-- The results at all centres of a matrix. -/
def matRes (M : CMat) : List (CEnt × (Bool × List (List Bool))) :=
  let R := rtAt (pt3 (M.a : F7) (M.b : F7) (M.d : F7))
  M.ents.map fun e => (e, entCheck (M.a : F7) (M.b : F7) (M.d : F7) R e)

/-- Open at the configuration `n = 7B + C` and `r' = k + 1`: not non-Eisenstein, not killed,
in the support. -/
def openAt (p : CEnt × (Bool × List (List Bool))) (n k : ℕ) : Bool :=
  !p.1.nonE && !(p.1.kill.contains (n / 7, n % 7)) && !((p.2.2.getD n []).getD k true)

/-- At most one open centre at each configuration, and it is rational. -/
def covOK (rs : List (CEnt × (Bool × List (List Bool)))) : Bool :=
  (List.range 49).all fun n => (List.range 6).all fun k => rs.all fun p => rs.all fun q =>
    !(openAt p n k && openAt q n k) || (decide (p.1 = q.1) && decide (p.1.m.length = 1))

/-- **The census at a matrix residue.** -/
def matOK (M : CMat) : Bool :=
  let rs := matRes M
  rs.all (fun p => p.2.1) && covOK rs

/-! ## The regular matrix residues and their centres -/

/-- The 100 regular residues, with the admissible factors of `q̄` (generated by
`tools/cen14j/genstr.py` from the factorizations; the kills are the entries of `Cen14.ratEnts`
and `Cen14Q.qEnts`, the non-Eisenstein flags the twelve centres of `Cen14N`). -/
def mats : List CMat := [
  ⟨0, 2, 0, [⟨[5], [], false⟩]⟩,
  ⟨0, 2, 5, [⟨[4], [], false⟩, ⟨[5], [], true⟩]⟩,
  ⟨0, 2, 6, [⟨[3], [], true⟩, ⟨[6], [], false⟩]⟩,
  ⟨0, 3, 0, [⟨[4], [], false⟩]⟩,
  ⟨0, 3, 2, [⟨[6, 1], [], false⟩]⟩,
  ⟨0, 3, 3, [⟨[2, 2], [(1, 0), (1, 6), (2, 1), (2, 2), (5, 3), (5, 5)], false⟩]⟩,
  ⟨0, 3, 4, [⟨[1, 3], [], false⟩]⟩,
  ⟨0, 4, 0, [⟨[3], [], false⟩]⟩,
  ⟨0, 4, 2, [⟨[3], [], true⟩, ⟨[4], [], false⟩]⟩,
  ⟨0, 4, 4, [⟨[5], [], true⟩, ⟨[6], [], false⟩]⟩,
  ⟨0, 5, 0, [⟨[2], [], false⟩]⟩,
  ⟨0, 5, 2, [⟨[5, 5], [(3, 0), (3, 2), (4, 0), (4, 4), (5, 2), (5, 4)], false⟩]⟩,
  ⟨0, 5, 5, [⟨[4, 0], [], false⟩]⟩,
  ⟨0, 5, 6, [⟨[5, 3], [], false⟩]⟩,
  ⟨0, 6, 2, [⟨[2], [(0, 1), (0, 2), (0, 5), (1, 4), (3, 3), (4, 6), (6, 3), (6, 5)], false⟩, ⟨[4], [(1, 2)], false⟩]⟩,
  ⟨0, 6, 3, [⟨[5, 4], [(0, 2), (0, 6), (1, 6), (2, 0), (2, 1), (3, 3), (3, 5), (4, 2), (4, 4), (5, 4), (5, 5), (6, 1)], false⟩]⟩,
  ⟨0, 6, 4, [⟨[6, 3], [(0, 1), (0, 5), (1, 2), (2, 1), (2, 2), (3, 0), (3, 5), (4, 0), (4, 2), (5, 0), (5, 1), (6, 5)], false⟩]⟩,
  ⟨0, 6, 5, [⟨[2], [(0, 2), (0, 5), (0, 6), (1, 4), (3, 0), (4, 5), (6, 1), (6, 3)], false⟩, ⟨[6], [(1, 6)], false⟩]⟩,
  ⟨2, 1, 3, [⟨[2, 3, 6], [], false⟩]⟩,
  ⟨2, 1, 4, [⟨[3, 6], [], false⟩]⟩,
  ⟨2, 1, 6, [⟨[6, 2, 1], [], false⟩]⟩,
  ⟨2, 2, 2, [⟨[4, 6], [(1, 4), (1, 5), (1, 6), (4, 1), (4, 5), (4, 6), (5, 1), (5, 4), (5, 5), (6, 1), (6, 4), (6, 6)], false⟩]⟩,
  ⟨2, 3, 0, [⟨[3, 5], [], false⟩]⟩,
  ⟨2, 3, 4, [⟨[6, 3, 3], [], false⟩]⟩,
  ⟨2, 3, 5, [⟨[4], [], false⟩, ⟨[3, 6], [(0, 2), (0, 4), (4, 3), (5, 2), (5, 5), (6, 0), (6, 3)], false⟩]⟩,
  ⟨2, 3, 6, [⟨[1, 4, 0], [], false⟩]⟩,
  ⟨2, 4, 0, [⟨[3], [], true⟩, ⟨[4], [], false⟩]⟩,
  ⟨2, 4, 4, [⟨[1, 0, 4], [], false⟩]⟩,
  ⟨2, 4, 5, [⟨[2], [], false⟩, ⟨[1, 3], [(1, 2), (1, 4), (2, 0), (2, 3), (3, 2), (3, 5), (4, 1)], false⟩]⟩,
  ⟨2, 4, 6, [⟨[6, 0, 6], [], false⟩]⟩,
  ⟨2, 5, 0, [⟨[6, 4], [(0, 3), (0, 4), (2, 3), (2, 5), (4, 4), (4, 5)], false⟩]⟩,
  ⟨2, 6, 0, [⟨[2], [(1, 0), (2, 0), (2, 1), (3, 3), (4, 1), (5, 0), (5, 6), (6, 4)], false⟩, ⟨[4], [(3, 6)], false⟩]⟩,
  ⟨2, 6, 3, [⟨[5, 2, 4], [], false⟩]⟩,
  ⟨2, 6, 4, [⟨[1], [], true⟩, ⟨[4], [], false⟩]⟩,
  ⟨2, 6, 6, [⟨[1, 6, 2], [], false⟩]⟩,
  ⟨3, 1, 2, [⟨[4, 3, 5], [], false⟩]⟩,
  ⟨3, 1, 3, [⟨[6], [], false⟩, ⟨[1, 0], [(1, 1), (1, 6), (2, 5), (4, 4), (5, 2), (6, 1), (6, 6)], false⟩]⟩,
  ⟨3, 2, 4, [⟨[3, 0, 4], [], false⟩]⟩,
  ⟨3, 2, 5, [⟨[1], [], false⟩, ⟨[6, 1], [(0, 5), (1, 2), (2, 4), (2, 6), (5, 5), (6, 1), (6, 3)], false⟩]⟩,
  ⟨3, 3, 0, [⟨[2, 2], [(0, 1), (1, 2), (2, 2), (3, 5), (5, 5), (6, 1)], false⟩]⟩,
  ⟨3, 3, 3, [⟨[2, 5], [(0, 4), (0, 5), (1, 1), (1, 2), (2, 1), (2, 4), (3, 6), (4, 0), (4, 2), (5, 0), (6, 3), (6, 6)], false⟩]⟩,
  ⟨3, 3, 5, [⟨[1, 1, 3], [], false⟩]⟩,
  ⟨3, 3, 6, [⟨[6], [], false⟩, ⟨[4, 1], [(0, 3), (1, 2), (2, 1), (2, 3), (3, 0), (4, 2), (6, 1)], false⟩]⟩,
  ⟨3, 4, 5, [⟨[6, 5, 5], [], false⟩]⟩,
  ⟨3, 4, 6, [⟨[3], [], false⟩, ⟨[6, 3], [(0, 4), (1, 0), (1, 5), (2, 4), (2, 6), (4, 5), (6, 6)], false⟩]⟩,
  ⟨3, 5, 4, [⟨[4, 5, 3], [], false⟩]⟩,
  ⟨3, 5, 5, [⟨[3], [], false⟩, ⟨[5, 4], [(0, 2), (1, 5), (2, 3), (3, 5), (5, 2), (6, 4), (6, 6)], false⟩]⟩,
  ⟨3, 5, 6, [⟨[6, 6], [(1, 5), (2, 3), (3, 3), (4, 0), (5, 0), (6, 5)], false⟩]⟩,
  ⟨3, 6, 0, [⟨[3, 5], [(0, 2), (1, 2), (1, 6), (2, 0), (2, 4), (3, 3), (4, 4), (4, 5), (5, 3), (5, 5), (6, 0), (6, 1)], false⟩]⟩,
  ⟨3, 6, 2, [⟨[3, 5, 6], [], false⟩]⟩,
  ⟨3, 6, 3, [⟨[1], [], false⟩, ⟨[1, 3], [(1, 1), (1, 6), (2, 2), (3, 4), (4, 3), (5, 5), (6, 1)], false⟩]⟩,
  ⟨4, 1, 2, [⟨[5, 2], [], false⟩]⟩,
  ⟨4, 2, 3, [⟨[5, 5, 0], [], false⟩]⟩,
  ⟨4, 2, 4, [⟨[5], [], false⟩, ⟨[4, 6], [(1, 1), (1, 5), (2, 4), (4, 2), (4, 4), (5, 1), (5, 5)], false⟩]⟩,
  ⟨4, 2, 5, [⟨[5, 5, 2], [], false⟩]⟩,
  ⟨4, 3, 0, [⟨[4, 6], [], false⟩]⟩,
  ⟨4, 3, 2, [⟨[6, 2, 1], [], false⟩]⟩,
  ⟨4, 3, 6, [⟨[6, 2, 0], [], false⟩]⟩,
  ⟨4, 4, 0, [⟨[5], [], false⟩, ⟨[6], [], true⟩]⟩,
  ⟨4, 4, 2, [⟨[1, 2, 0], [], false⟩]⟩,
  ⟨4, 4, 6, [⟨[1, 2, 6], [], false⟩]⟩,
  ⟨4, 5, 3, [⟨[2, 5, 5], [], false⟩]⟩,
  ⟨4, 5, 4, [⟨[2], [], false⟩, ⟨[4, 1], [(0, 0), (0, 2), (2, 0), (3, 3), (3, 6), (6, 3), (6, 6)], false⟩]⟩,
  ⟨4, 5, 5, [⟨[2, 5, 0], [], false⟩]⟩,
  ⟨4, 6, 0, [⟨[6, 4], [(0, 3), (0, 4), (0, 5), (1, 0), (1, 2), (1, 5), (2, 1), (2, 2), (2, 4), (5, 0), (5, 3), (5, 6)], false⟩]⟩,
  ⟨4, 6, 2, [⟨[1], [], true⟩, ⟨[2], [], false⟩]⟩,
  ⟨5, 1, 5, [⟨[6], [], false⟩, ⟨[1, 4], [(0, 1), (1, 0), (2, 2), (3, 3), (3, 5), (5, 3), (6, 6)], false⟩]⟩,
  ⟨5, 1, 6, [⟨[4, 5, 1], [], false⟩]⟩,
  ⟨5, 2, 0, [⟨[1], [], false⟩, ⟨[5], [], true⟩]⟩,
  ⟨5, 2, 3, [⟨[4], [], false⟩, ⟨[5, 3], [(1, 6), (2, 1), (3, 6), (4, 2), (5, 0), (5, 5), (6, 2)], false⟩]⟩,
  ⟨5, 2, 4, [⟨[3, 5, 4], [], false⟩]⟩,
  ⟨5, 3, 2, [⟨[4], [], false⟩, ⟨[6, 4], [(0, 6), (2, 0), (2, 5), (3, 4), (3, 6), (4, 0), (5, 5)], false⟩]⟩,
  ⟨5, 3, 3, [⟨[1, 5, 2], [], false⟩]⟩,
  ⟨5, 3, 6, [⟨[5, 5], [], false⟩]⟩,
  ⟨5, 4, 2, [⟨[1], [], false⟩, ⟨[4, 6], [(0, 2), (1, 4), (2, 1), (2, 3), (3, 2), (4, 1), (5, 3)], false⟩]⟩,
  ⟨5, 4, 3, [⟨[6, 1, 4], [], false⟩]⟩,
  ⟨5, 4, 6, [⟨[5], [], true⟩, ⟨[6], [], false⟩]⟩,
  ⟨5, 5, 0, [⟨[4, 0], [], false⟩]⟩,
  ⟨5, 5, 3, [⟨[6], [], false⟩, ⟨[6, 6], [(2, 0), (2, 5), (3, 2), (4, 6), (5, 1), (5, 3), (6, 6)], false⟩]⟩,
  ⟨5, 5, 4, [⟨[4, 0, 3], [], false⟩]⟩,
  ⟨5, 5, 5, [⟨[1], [(0, 1), (1, 0), (2, 2), (2, 6), (3, 3), (4, 4), (5, 4), (6, 2)], false⟩, ⟨[4], [(4, 5)], false⟩]⟩,
  ⟨5, 6, 0, [⟨[4], [(0, 3), (1, 6), (2, 0), (3, 6), (4, 1), (5, 0), (5, 4), (6, 0)], false⟩, ⟨[6], [(6, 1)], false⟩]⟩,
  ⟨5, 6, 5, [⟨[1], [], false⟩, ⟨[1, 0], [(0, 0), (2, 6), (3, 3), (3, 5), (5, 3), (5, 5), (6, 2)], false⟩]⟩,
  ⟨5, 6, 6, [⟨[3, 3, 2], [], false⟩]⟩,
  ⟨6, 1, 2, [⟨[6, 6, 5], [], false⟩]⟩,
  ⟨6, 1, 5, [⟨[2, 2, 3], [], false⟩]⟩,
  ⟨6, 2, 0, [⟨[3], [], false⟩, ⟨[6], [], true⟩]⟩,
  ⟨6, 3, 2, [⟨[1, 0, 1], [], false⟩]⟩,
  ⟨6, 3, 3, [⟨[5], [], false⟩, ⟨[1, 4], [(0, 3), (1, 2), (1, 6), (2, 1), (2, 4), (3, 0), (3, 2)], false⟩]⟩,
  ⟨6, 3, 4, [⟨[6, 0, 3], [], false⟩]⟩,
  ⟨6, 3, 5, [⟨[5, 2], [], false⟩]⟩,
  ⟨6, 4, 2, [⟨[6, 4, 0], [], false⟩]⟩,
  ⟨6, 4, 3, [⟨[3], [], false⟩, ⟨[3, 1], [(0, 1), (4, 0), (4, 2), (5, 1), (5, 4), (6, 2), (6, 6)], false⟩]⟩,
  ⟨6, 4, 4, [⟨[1, 3, 4], [], false⟩]⟩,
  ⟨6, 4, 5, [⟨[5], [], false⟩, ⟨[6], [], true⟩]⟩,
  ⟨6, 5, 0, [⟨[6, 1], [], false⟩]⟩,
  ⟨6, 5, 3, [⟨[5, 4], [(0, 4), (0, 5), (3, 2), (3, 3), (5, 1), (5, 6)], false⟩]⟩,
  ⟨6, 6, 2, [⟨[1, 2, 6], [], false⟩]⟩,
  ⟨6, 6, 5, [⟨[5, 3, 1], [], false⟩]⟩,
  ⟨6, 6, 6, [⟨[3], [(0, 1), (1, 0), (1, 1), (2, 6), (4, 4), (5, 5), (5, 6), (6, 2)], false⟩, ⟨[5], [(6, 5)], false⟩]⟩
]

end NahmDR.Cen14J
