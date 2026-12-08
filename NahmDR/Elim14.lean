import NahmDR.BPoly

/-!
# Elimination of `Y` over `𝔽₇` with case splits (the determinant-unit census)

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Proposition 14.13.
A fibre of the census is a system `F₁ = F₂ = F₃ = 0` in `𝔽₇[X, Y]` together with the units
`X, 1 + X, Y, 1 + Y, D`. At a point `z = (x, y)` of a field `K` (with `φ : 𝔽₇ → K`) where the
`Fᵢ` vanish and the units do not, `solve` produces a list of *leaves* `(m, G)` (`m ∈ 𝔽₇[X]`,
`G ∈ 𝔽₇[X][Y]`) and **`solve_sound`**: some leaf has `m(x) = 0` and `G(x, y) = 0`.

Every step is sound whatever the untrusted parts compute (gcds, inverses, quotients):

* combinations (`elimStep`, `premY`, `univ`, `remY`) of polynomials vanishing at `z` vanish;
* a remainder modulo `m` has the value of the polynomial at a root of `m` (`ev2_bred`);
* a verified factorisation `m = d·e` puts `x` among the roots of `d` or of `e` (`K` is a field);
* a verified `G ≡ H·G'`, `S ≡ H·K` (mod `m`) with `S(z) ≠ 0` gives `G'(z) = 0` (`satStep`);
* a verified `G ∣ Rᵏ` gives `R(z) = 0` (`radStep`).

**`count_le`**: if every leaf passes `leafOK` (`m ≠ 0`, the leading coefficient of `G` invertible
modulo `m`), a set of such points has at most `∑ deg m · deg_Y G` elements.
-/

namespace NahmDR

namespace Elim14

open Polynomial FPoly BPoly

/-! ## Untrusted helpers (only their outputs are used, through checks or combinations) -/

def fmonic (p : FP) : FP := fsmul (finv (flc p)) (ftr p)

/-- A gcd. -/
def fgcdU (a b : FP) : FP := fmonic (fxgcd a b).1

/-- An inverse of `c` modulo `m` (when they are coprime). -/
def finvMod (c m : FP) : FP :=
  let r := fxgcd c m
  fsmul (finv (flc r.1)) r.2.1

/-- A quotient. -/
def fquo (p q : FP) : FP := (fdivmod p q).1

/-- `X ↦` derivative. -/
def fder : FP → FP
  | [] => []
  | _ :: l => (List.range l.length).zipWith (fun k c => ((k + 1 : ℕ) : ZMod 7) * c) l

/-- The coefficients at the multiples of `7` (`h(X⁷) = h(X)⁷` over `𝔽₇`). -/
def fproot (g : FP) : FP := (List.range ((g.length + 6) / 7)).map fun i => g.getD (7 * i) 0

/-- Remove from `c` its common factors with `w`. -/
def stripG (w : FP) : ℕ → FP → FP
  | 0, c => c
  | n + 1, c =>
    let h := fgcdU c w
    if h.length ≤ 1 then c else stripG w n (fquo c h)

/-- A candidate for the radical. -/
def frad : ℕ → FP → FP
  | 0, g => g
  | n + 1, g =>
    let g2 := fmonic g
    if (ftr g2).length ≤ 1 then g2
    else
      let dg := fder g2
      if fzero dg then frad n (fproot g2)
      else
        let c := fgcdU g2 dg
        let w := fmonic (fquo g2 c)
        fmonic (fmul w (frad n (stripG w (c.length + 1) c)))

/-- A candidate for the squarefree part. -/
def fsqfU (g : FP) : FP := frad (g.length + 1) g

/-- A quotient over `𝔽₇[X]/(m)` (`s` an inverse of the leading coefficient of `B`). -/
def bquoAux (m s : FP) (B : BP) : ℕ → BP → BP → BP
  | 0, Q, _ => Q
  | n + 1, Q, A =>
    let A' := btr (bred m A)
    let B' := btr B
    if B'.length = 0 ∨ A'.length < B'.length then Q
    else
      let k := A'.length - B'.length
      let c := fmd (fmul (A'.getLastD []) s) m
      bquoAux m s B n (badd Q (bshift k [c])) (bsub A' (bshift k (bscale c B')))

def bquo (m : FP) (A B : BP) : BP :=
  bquoAux m (finvMod ((btr B).getLastD []) m) B (A.length + 1) [] A

/-! ## Combinations -/

/-- `A ↦ lc(B) A - lc(A) Y^{deg A - deg B} B`. -/
def elimStep (A B : BP) : BP :=
  let A' := btr A
  let B' := btr B
  bsub (bscale (B'.getLastD []) A') (bshift (A'.length - B'.length) (bscale (A'.getLastD []) B'))

/-- A pseudo-remainder of `A` by `B`. -/
def premY : ℕ → BP → BP → BP
  | 0, A, _ => btr A
  | n + 1, A, B =>
    let A' := btr A
    let B' := btr B
    if B'.length = 0 ∨ A'.length < B'.length then A' else premY n (elimStep A' B') B'

/-- A polynomial in `X` alone in the ideal of `A` and `B` (`[]` if the elimination fails). -/
def univ : ℕ → BP → BP → FP
  | 0, _, _ => []
  | n + 1, A, B =>
    let B' := btr B
    if B'.length = 0 then [] else
      if B'.length = 1 then B'.getLastD [] else univ n B' (premY (A.length + 1) A B')

/-- A remainder of `A` by `B` over `𝔽₇[X]/(m)` (`s` an inverse of the leading coefficient). -/
def remY (m s : FP) : ℕ → BP → BP → BP
  | 0, A, _ => btr (bred m A)
  | n + 1, A, B =>
    let A' := btr (bred m A)
    let B' := btr B
    if B'.length = 0 ∨ A'.length < B'.length then A'
    else remY m s n (bsub A' (bshift (A'.length - B'.length)
      (bscale (fmd (fmul (A'.getLastD []) s) m) B'))) B'

section Comb

variable {K : Type*} [CommRing K] (φ : ZMod 7 →+* K) {x y : K}

theorem ev2_elimStep {A B : BP} (hA : ev2 φ x y A = 0) (hB : ev2 φ x y B = 0) :
    ev2 φ x y (elimStep A B) = 0 := by
  simp only [elimStep, ev2_bsub, ev2_bscale, ev2_bshift, ev2_btr, hA, hB]
  ring

theorem ev2_premY : ∀ (n : ℕ) {A B : BP}, ev2 φ x y A = 0 → ev2 φ x y B = 0 →
    ev2 φ x y (premY n A B) = 0
  | 0, A, B, hA, _ => by rw [premY, ev2_btr, hA]
  | n + 1, A, B, hA, hB => by
    simp only [premY]
    split_ifs
    · rw [ev2_btr, hA]
    · exact ev2_premY n (ev2_elimStep φ (by rw [ev2_btr, hA]) (by rw [ev2_btr, hB]))
        (by rw [ev2_btr, hB])

theorem ev2_single (c : FP) : ev2 φ x y [c] = ev1 φ x c := by
  rw [ev2_cons, ev2_nil, mul_zero, add_zero]

theorem ev2_len_one {A : BP} (h : A.length = 1) : ev2 φ x y A = ev1 φ x (A.getLastD []) := by
  rcases A with _ | ⟨c, _ | ⟨d, l⟩⟩
  · simp only [List.length_nil] at h
    omega
  · show ev2 φ x y [c] = ev1 φ x c
    exact ev2_single φ c
  · simp only [List.length_cons] at h
    omega

theorem ev1_univ : ∀ (n : ℕ) {A B : BP}, ev2 φ x y A = 0 → ev2 φ x y B = 0 →
    ev1 φ x (univ n A B) = 0
  | 0, _, _, _, _ => by rw [univ, ev1_nil]
  | n + 1, A, B, hA, hB => by
    simp only [univ]
    split_ifs with h0 h1
    · exact ev1_nil φ x
    · rw [← ev2_len_one φ (y := y) h1, ev2_btr, hB]
    · exact ev1_univ n (by rw [ev2_btr, hB]) (ev2_premY φ _ hA (by rw [ev2_btr, hB]))

theorem ev2_remY {m s : FP} (hm : ev1 φ x m = 0) : ∀ (n : ℕ) {A B : BP}, ev2 φ x y B = 0 →
    ev2 φ x y (remY m s n A B) = ev2 φ x y A
  | 0, A, B, _ => by rw [remY, ev2_btr, ev2_bred φ x y hm]
  | n + 1, A, B, hB => by
    simp only [remY]
    split_ifs
    · rw [ev2_btr, ev2_bred φ x y hm]
    · rw [ev2_remY hm n (by rw [ev2_btr, hB]), ev2_bsub, ev2_bshift, ev2_bscale, ev2_btr,
        ev2_btr, ev2_bred φ x y hm, hB]
      ring

end Comb

/-! ## The gcd over `𝔽₇[X]/(m)` with case splits -/

/-- `gcd_Y(A, B)` over `𝔽₇[X]/(m)`: pieces `(m', G)`, the `m'` a factorisation of `m`. -/
def gcdY : ℕ → FP → BP → BP → List (FP × BP)
  | 0, m, A, _ => [(m, A)]
  | n + 1, m, A, B =>
    let B' := btr (bred m B)
    if h : B' = [] then [(m, A)]
    else
      let c := B'.getLast h
      if fzero (fmd c m) then gcdY n m A B'.dropLast
      else
        let d := fgcdU c m
        if d.length ≤ 1 then gcdY n m B' (remY m (finvMod c m) (A.length + 1) A B')
        else
          let e := fquo m d
          if feq (fmul d e) m then gcdY n d A B' ++ gcdY n e A B' else [(m, A)]

/-- Make the leading coefficient invertible on each piece (or drop it where it vanishes). -/
def normY : ℕ → FP → BP → List (FP × BP)
  | 0, m, A => [(m, A)]
  | n + 1, m, A =>
    let A' := btr (bred m A)
    if h : A' = [] then [(m, A')]
    else
      let c := A'.getLast h
      if fzero (fmd c m) then normY n m A'.dropLast
      else
        let d := fgcdU c m
        if d.length ≤ 1 then [(m, A')]
        else
          let e := fquo m d
          if feq (fmul d e) m then normY n d A' ++ normY n e A' else [(m, A')]

section Gcd

variable {K : Type*} [Field K] (φ : ZMod 7 →+* K) {x y : K}

theorem ev1_split {m d e : FP} (h : feq (fmul d e) m = true) (hm : ev1 φ x m = 0) :
    ev1 φ x d = 0 ∨ ev1 φ x e = 0 := by
  rw [← ev1_of_feq φ x h, ev1_fmul] at hm
  exact mul_eq_zero.mp hm

theorem drop_zero {m : FP} {B : BP} (hm : ev1 φ x m = 0) (hB : ev2 φ x y B = 0) (h : btr (bred m B) ≠ [])
    (hc : fzero (fmd ((btr (bred m B)).getLast h) m) = true) :
    ev2 φ x y (btr (bred m B)).dropLast = 0 := by
  rw [ev2_dropLast φ x y h (ev1_zero_of_fmd φ x hc hm), ev2_btr, ev2_bred φ x y hm, hB]

/-- **The gcd is sound.** -/
theorem gcdY_sound : ∀ (n : ℕ) (m : FP) (A B : BP), ev1 φ x m = 0 → ev2 φ x y A = 0 →
    ev2 φ x y B = 0 → ∃ p ∈ gcdY n m A B, ev1 φ x p.1 = 0 ∧ ev2 φ x y p.2 = 0
  | 0, m, A, B, hm, hA, _ => ⟨(m, A), by simp [gcdY], hm, hA⟩
  | n + 1, m, A, B, hm, hA, hB => by
    have hB' : ev2 φ x y (btr (bred m B)) = 0 := by rw [ev2_btr, ev2_bred φ x y hm, hB]
    simp only [gcdY]
    split_ifs with h0 h1 h2 h3
    · exact ⟨(m, A), List.mem_singleton_self _, hm, hA⟩
    · exact gcdY_sound n m A _ hm hA (drop_zero φ hm hB h0 h1)
    · exact gcdY_sound n m _ _ hm hB' (by rw [ev2_remY φ hm _ hB', hA])
    · rcases ev1_split φ h3 hm with hd | he
      · obtain ⟨p, hp, h⟩ := gcdY_sound n _ A _ hd hA hB'
        exact ⟨p, List.mem_append_left _ hp, h⟩
      · obtain ⟨p, hp, h⟩ := gcdY_sound n _ A _ he hA hB'
        exact ⟨p, List.mem_append_right _ hp, h⟩
    · exact ⟨(m, A), List.mem_singleton_self _, hm, hA⟩

/-- The pieces of `gcdY` cover the roots of `m`. -/
theorem gcdY_cover : ∀ (n : ℕ) (m : FP) (A B : BP), ev1 φ x m = 0 →
    ∃ p ∈ gcdY n m A B, ev1 φ x p.1 = 0
  | 0, m, A, B, hm => ⟨(m, A), by simp [gcdY], hm⟩
  | n + 1, m, A, B, hm => by
    simp only [gcdY]
    split_ifs with h0 h1 h2 h3
    · exact ⟨(m, A), List.mem_singleton_self _, hm⟩
    · exact gcdY_cover n m A _ hm
    · exact gcdY_cover n m _ _ hm
    · rcases ev1_split φ h3 hm with hd | he
      · obtain ⟨p, hp, h⟩ := gcdY_cover n _ A _ hd
        exact ⟨p, List.mem_append_left _ hp, h⟩
      · obtain ⟨p, hp, h⟩ := gcdY_cover n _ A _ he
        exact ⟨p, List.mem_append_right _ hp, h⟩
    · exact ⟨(m, A), List.mem_singleton_self _, hm⟩

theorem normY_sound : ∀ (n : ℕ) (m : FP) (A : BP), ev1 φ x m = 0 → ev2 φ x y A = 0 →
    ∃ p ∈ normY n m A, ev1 φ x p.1 = 0 ∧ ev2 φ x y p.2 = 0
  | 0, m, A, hm, hA => ⟨(m, A), by simp [normY], hm, hA⟩
  | n + 1, m, A, hm, hA => by
    have hA' : ev2 φ x y (btr (bred m A)) = 0 := by rw [ev2_btr, ev2_bred φ x y hm, hA]
    simp only [normY]
    split_ifs with h0 h1 h2 h3
    · exact ⟨_, List.mem_singleton_self _, hm, hA'⟩
    · exact normY_sound n m _ hm (drop_zero φ hm hA h0 h1)
    · exact ⟨_, List.mem_singleton_self _, hm, hA'⟩
    · rcases ev1_split φ h3 hm with hd | he
      · obtain ⟨p, hp, h⟩ := normY_sound n _ _ hd hA'
        exact ⟨p, List.mem_append_left _ hp, h⟩
      · obtain ⟨p, hp, h⟩ := normY_sound n _ _ he hA'
        exact ⟨p, List.mem_append_right _ hp, h⟩
    · exact ⟨_, List.mem_singleton_self _, hm, hA'⟩

theorem normY_cover : ∀ (n : ℕ) (m : FP) (A : BP), ev1 φ x m = 0 →
    ∃ p ∈ normY n m A, ev1 φ x p.1 = 0
  | 0, m, A, hm => ⟨(m, A), by simp [normY], hm⟩
  | n + 1, m, A, hm => by
    simp only [normY]
    split_ifs with h0 h1 h2 h3
    · exact ⟨_, List.mem_singleton_self _, hm⟩
    · exact normY_cover n m _ hm
    · exact ⟨_, List.mem_singleton_self _, hm⟩
    · rcases ev1_split φ h3 hm with hd | he
      · obtain ⟨p, hp, h⟩ := normY_cover n _ _ hd
        exact ⟨p, List.mem_append_left _ hp, h⟩
      · obtain ⟨p, hp, h⟩ := normY_cover n _ _ he
        exact ⟨p, List.mem_append_right _ hp, h⟩
    · exact ⟨_, List.mem_singleton_self _, hm⟩

end Gcd

/-! ## Saturation and radicals -/

/-- Pieces of `m` on which `H` has an invertible leading coefficient, from `gcd_Y(A, B)`. -/
def pieces (fuel : ℕ) (m : FP) (A B : BP) : List (FP × BP) :=
  (gcdY fuel m A B).flatMap fun p => normY fuel p.1 p.2

/-- Divide `G` by its common factor with the unit `S` on each piece. -/
def satStep (fuel : ℕ) (S : BP) (p : FP × BP) : List (FP × BP) :=
  (pieces fuel p.1 p.2 S).map fun q =>
    let H := btr (bred q.1 q.2)
    if H.length ≤ 1 then (q.1, p.2)
    else
      let G' := bquo q.1 p.2 H
      let K' := bquo q.1 S H
      if bzero (bred q.1 (bsub p.2 (bmul H G'))) && bzero (bred q.1 (bsub S (bmul H K')))
      then (q.1, G') else (q.1, p.2)

/-- Replace `G` by its squarefree part on each piece. -/
def radStep (fuel : ℕ) (p : FP × BP) : List (FP × BP) :=
  (pieces fuel p.1 p.2 (bderiv p.2)).map fun q =>
    let H := btr (bred q.1 q.2)
    if H.length ≤ 1 then (q.1, p.2)
    else
      let R := bquo q.1 p.2 H
      let G := btr (bred q.1 p.2)
      if bzero (remY q.1 (finvMod (G.getLastD []) q.1) (fuel + p.2.length * R.length) (bpow R p.2.length) G)
      then (q.1, R) else (q.1, p.2)

section Sat

variable {K : Type*} [Field K] (φ : ZMod 7 →+* K) {x y : K}

theorem pieces_cover (fuel : ℕ) {m : FP} (A B : BP) (hm : ev1 φ x m = 0) :
    ∃ q ∈ pieces fuel m A B, ev1 φ x q.1 = 0 := by
  obtain ⟨p, hp, h1⟩ := gcdY_cover φ fuel m A B hm
  obtain ⟨q, hq, h2⟩ := normY_cover φ fuel p.1 p.2 h1
  exact ⟨q, List.mem_flatMap.mpr ⟨p, hp, hq⟩, h2⟩

theorem ev2_of_bred_bzero {m : FP} {T : BP} (hm : ev1 φ x m = 0) (h : bzero (bred m T) = true) :
    ev2 φ x y T = 0 := by
  rw [← ev2_bred φ x y hm T, ev2_of_bzero φ x y h]

theorem satStep_sound (fuel : ℕ) {S : BP} (hS : ev2 φ x y S ≠ 0) {p : FP × BP}
    (hm : ev1 φ x p.1 = 0) (hG : ev2 φ x y p.2 = 0) :
    ∃ q ∈ satStep fuel S p, ev1 φ x q.1 = 0 ∧ ev2 φ x y q.2 = 0 := by
  obtain ⟨q, hq, hq1⟩ := pieces_cover φ fuel p.2 S hm
  refine ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
  dsimp only
  split_ifs with h1 h2
  · exact ⟨hq1, hG⟩
  · rw [Bool.and_eq_true] at h2
    have e1 := ev2_of_bred_bzero φ (y := y) hq1 h2.1
    have e2 := ev2_of_bred_bzero φ (y := y) hq1 h2.2
    rw [ev2_bsub, ev2_bmul, hG, zero_sub, neg_eq_zero] at e1
    rw [ev2_bsub, ev2_bmul, sub_eq_zero] at e2
    refine ⟨hq1, ?_⟩
    rcases mul_eq_zero.mp e1 with h0 | h0
    · exact absurd (by rw [e2, h0, zero_mul]) hS
    · exact h0
  · exact ⟨hq1, hG⟩

theorem radStep_sound (fuel : ℕ) {p : FP × BP} (hm : ev1 φ x p.1 = 0)
    (hG : ev2 φ x y p.2 = 0) :
    ∃ q ∈ radStep fuel p, ev1 φ x q.1 = 0 ∧ ev2 φ x y q.2 = 0 := by
  obtain ⟨q, hq, hq1⟩ := pieces_cover φ fuel p.2 (bderiv p.2) hm
  refine ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
  dsimp only
  split_ifs with h1 h2
  · exact ⟨hq1, hG⟩
  · have hG' : ev2 φ x y (btr (bred q.1 p.2)) = 0 := by rw [ev2_btr, ev2_bred φ x y hq1, hG]
    have e := ev2_of_bzero φ x y h2
    rw [ev2_remY φ hq1 _ hG', ev2_bpow] at e
    refine ⟨hq1, ?_⟩
    rcases Nat.eq_zero_or_pos p.2.length with hk | hk
    · rw [hk, pow_zero] at e
      exact absurd e one_ne_zero
    · exact (pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hk)).mp e
  · exact ⟨hq1, hG⟩

end Sat

/-! ## Units of `𝔽₇[X]` and the starting modulus -/

/-- Divide out the factor `u` while possible (verified). -/
def stripU (u : FP) : ℕ → FP → FP
  | 0, m => m
  | n + 1, m =>
    if fzero (fmd m u) then
      let q := fquo m u
      if feq (fmul u q) m then stripU u n q else m
    else m

/-- `s u + t v` for Bezout multipliers of a gcd. -/
def gcdComb (u v : FP) : FP :=
  let r := fxgcd u v
  fadd (fmul r.2.1 u) (fmul r.2.2 v)

/-- The last nonzero remainder of the Euclidean algorithm (a gcd, up to a unit). -/
def fgcdE : ℕ → FP → FP → FP
  | 0, u, _ => u
  | n + 1, u, v => if fzero v then u else fgcdE n v (fmd u v)

/-- `p^n mod q`, reducing after every multiplication. -/
def fpowMod (q p : FP) : ℕ → FP
  | 0 => [1]
  | n + 1 => fmd (fmul (fpowMod q p n) p) q

/-- The squarefree part, if it is verified (`g ∣ g₁^{deg g}`, with the powers reduced mod `g`). -/
def sqfOK (g : FP) : FP :=
  let g1 := fsqfU g
  if fzero (fpowMod g g1 g.length) then g1 else g

/-- A squarefree polynomial in `X` vanishing at the first coordinate of every point with
`X, 1 + X` units: a gcd of the two eliminants by Euclid's algorithm, with the factors `X`,
`1 + X` removed before the squarefree part is taken and checked. -/
def initMod (F1 F2 F3 : BP) : FP :=
  let u := univ (F1.length + F2.length + 2) F1 F2
  let v := univ (F1.length + F3.length + 2) F1 F3
  let g := fgcdE (u.length + v.length + 2) u v
  sqfOK (stripU [1, 1] (g.length + 1) (stripU [0, 1] (g.length + 1) g))

section Init

variable {K : Type*} [Field K] (φ : ZMod 7 →+* K) {x y : K}

theorem ev1_stripU {u : FP} (hu : ev1 φ x u ≠ 0) : ∀ (n : ℕ) {m : FP}, ev1 φ x m = 0 →
    ev1 φ x (stripU u n m) = 0
  | 0, m, hm => hm
  | n + 1, m, hm => by
    simp only [stripU]
    split_ifs with h1 h2
    · refine ev1_stripU hu n ?_
      rw [← ev1_of_feq φ x h2, ev1_fmul] at hm
      exact (mul_eq_zero.mp hm).resolve_left hu
    · exact hm
    · exact hm

theorem ev1_gcdComb {u v : FP} (hu : ev1 φ x u = 0) (hv : ev1 φ x v = 0) :
    ev1 φ x (gcdComb u v) = 0 := by
  rw [gcdComb, ev1_fadd, ev1_fmul, ev1_fmul, hu, hv, mul_zero, mul_zero, add_zero]

theorem ev1_fgcdE : ∀ (n : ℕ) {u v : FP}, ev1 φ x u = 0 → ev1 φ x v = 0 →
    ev1 φ x (fgcdE n u v) = 0
  | 0, _, _, hu, _ => hu
  | n + 1, u, v, hu, hv => by
    simp only [fgcdE]
    split_ifs with h
    · exact hu
    · exact ev1_fgcdE n hv (by rw [ev1_fmd φ x hv, hu])

theorem ev1_fpowMod {q : FP} (hq : ev1 φ x q = 0) (p : FP) :
    ∀ n : ℕ, ev1 φ x (fpowMod q p n) = ev1 φ x p ^ n
  | 0 => by
    simp only [fpowMod]
    rw [ev1_cons, ev1_nil, map_one, mul_zero, add_zero, pow_zero]
  | n + 1 => by
    simp only [fpowMod]
    rw [ev1_fmd φ x hq, ev1_fmul, ev1_fpowMod hq p n, pow_succ]

theorem ev1_sqfOK {g : FP} (hg : ev1 φ x g = 0) : ev1 φ x (sqfOK g) = 0 := by
  rw [sqfOK]
  split_ifs with hr
  · have e := ev1_of_fzero φ x hr
    rw [ev1_fpowMod φ hg] at e
    rcases Nat.eq_zero_or_pos g.length with hk | hk
    · rw [hk, pow_zero] at e
      exact absurd e one_ne_zero
    · exact (pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hk)).mp e
  · exact hg

theorem ev1_initMod {F1 F2 F3 : BP} (h1 : ev2 φ x y F1 = 0) (h2 : ev2 φ x y F2 = 0)
    (h3 : ev2 φ x y F3 = 0) (hx : x ≠ 0) (hx1 : 1 + x ≠ 0) : ev1 φ x (initMod F1 F2 F3) = 0 := by
  have hX : ev1 φ x [0, 1] ≠ 0 := by
    rw [ev1_cons, ev1_cons, ev1_nil, map_zero, map_one]
    simpa using hx
  have hX1 : ev1 φ x [1, 1] ≠ 0 := by
    rw [ev1_cons, ev1_cons, ev1_nil, map_one]
    simpa using hx1
  rw [initMod]
  exact ev1_sqfOK φ (ev1_stripU φ hX1 _ (ev1_stripU φ hX _ (ev1_fgcdE φ _
    (ev1_univ φ _ h1 h2) (ev1_univ φ _ h1 h3))))

end Init

/-! ## The procedure -/

/-- The units `Y`, `1 + Y`. -/
def uY : BP := [[], [1]]
def uY1 : BP := [[1], [1]]

/-- Saturate by each unit, `k` rounds. -/
def satAll (fuel : ℕ) (Us : List BP) (k : ℕ) (L : List (FP × BP)) : List (FP × BP) :=
  Us.foldl (fun L S => (List.range k).foldl (fun L _ => L.flatMap (satStep fuel S)) L) L

/-- **The elimination at a fibre.** -/
def solve (F1 F2 F3 Dp : BP) : List (FP × BP) :=
  let m0 := initMod F1 F2 F3
  let L1 := (gcdY 200 m0 F1 F2).flatMap fun p => gcdY 200 p.1 p.2 F3
  let L2 := L1.flatMap fun p => normY 200 p.1 p.2
  let L3 := satAll 200 [uY, uY1, Dp] 3 L2
  let L4 := L3.flatMap (radStep 200)
  L4.flatMap fun p => normY 200 p.1 p.2

/-- A point lies on a leaf. -/
def OnLeaf {K : Type*} [CommRing K] (φ : ZMod 7 →+* K) (x y : K) (p : FP × BP) : Prop :=
  ev1 φ x p.1 = 0 ∧ ev2 φ x y p.2 = 0

section Solve

variable {K : Type*} [Field K] (φ : ZMod 7 →+* K) {x y : K}

theorem flatMap_sound {L : List (FP × BP)} {f : FP × BP → List (FP × BP)}
    (hf : ∀ p, OnLeaf φ x y p → ∃ q ∈ f p, OnLeaf φ x y q) (hL : ∃ p ∈ L, OnLeaf φ x y p) :
    ∃ q ∈ L.flatMap f, OnLeaf φ x y q := by
  obtain ⟨p, hp, h⟩ := hL
  obtain ⟨q, hq, h'⟩ := hf p h
  exact ⟨q, List.mem_flatMap.mpr ⟨p, hp, hq⟩, h'⟩

theorem foldl_sound {α : Type*} (g : List (FP × BP) → α → List (FP × BP))
    (hg : ∀ L a, (∃ p ∈ L, OnLeaf φ x y p) → ∃ p ∈ g L a, OnLeaf φ x y p) :
    ∀ (as : List α) (L : List (FP × BP)), (∃ p ∈ L, OnLeaf φ x y p) →
      ∃ p ∈ as.foldl g L, OnLeaf φ x y p
  | [], L, h => h
  | a :: as, L, h => foldl_sound g hg as (g L a) (hg L a h)

theorem foldl_units (fuel k : ℕ) : ∀ (Us : List BP), (∀ S ∈ Us, ev2 φ x y S ≠ 0) →
    ∀ (L : List (FP × BP)), (∃ p ∈ L, OnLeaf φ x y p) →
      ∃ p ∈ Us.foldl (fun L S => (List.range k).foldl (fun L _ => L.flatMap (satStep fuel S)) L)
        L, OnLeaf φ x y p
  | [], _, L, hL => hL
  | S :: Us, hU, L, hL => by
    rw [List.foldl_cons]
    have hS : ev2 φ x y S ≠ 0 := hU S (List.mem_cons.mpr (Or.inl rfl))
    exact foldl_units fuel k Us (fun S' hS' => hU S' (List.mem_cons_of_mem _ hS')) _
      (foldl_sound φ (fun L _ => L.flatMap (satStep fuel S))
        (fun L' _ h => flatMap_sound φ (fun p hp => satStep_sound φ fuel hS hp.1 hp.2) h)
        (List.range k) L hL)

theorem satAll_sound (fuel : ℕ) {Us : List BP} (hU : ∀ S ∈ Us, ev2 φ x y S ≠ 0) (k : ℕ)
    {L : List (FP × BP)} (hL : ∃ p ∈ L, OnLeaf φ x y p) :
    ∃ p ∈ satAll fuel Us k L, OnLeaf φ x y p :=
  foldl_units φ fuel k Us hU L hL

/-- **The elimination is sound.** -/
theorem solve_sound {F1 F2 F3 Dp : BP} (h1 : ev2 φ x y F1 = 0) (h2 : ev2 φ x y F2 = 0)
    (h3 : ev2 φ x y F3 = 0) (hx : x ≠ 0) (hx1 : 1 + x ≠ 0) (hy : y ≠ 0) (hy1 : 1 + y ≠ 0)
    (hD : ev2 φ x y Dp ≠ 0) : ∃ p ∈ solve F1 F2 F3 Dp, OnLeaf φ x y p := by
  have hm0 := ev1_initMod φ h1 h2 h3 hx hx1
  have L1 : ∃ p ∈ (gcdY 200 (initMod F1 F2 F3) F1 F2).flatMap fun p => gcdY 200 p.1 p.2 F3,
      OnLeaf φ x y p := by
    obtain ⟨p, hp, hp'⟩ := gcdY_sound φ 200 _ F1 F2 hm0 h1 h2
    obtain ⟨q, hq, hq'⟩ := gcdY_sound φ 200 p.1 p.2 F3 hp'.1 hp'.2 h3
    exact ⟨q, List.mem_flatMap.mpr ⟨p, hp, hq⟩, hq'⟩
  have L2 := flatMap_sound φ (fun p hp => normY_sound φ 200 p.1 p.2 hp.1 hp.2) L1
  have hU : ∀ S ∈ [uY, uY1, Dp], ev2 φ x y S ≠ 0 := by
    intro S hS
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl
    · simpa [uY, ev2_cons, ev1_cons] using hy
    · simpa [uY1, ev2_cons, ev1_cons] using hy1
    · exact hD
  have L3 := satAll_sound φ 200 hU 3 L2
  have L4 := flatMap_sound φ (fun p hp => radStep_sound φ 200 hp.1 hp.2) L3
  exact flatMap_sound φ (fun p hp => normY_sound φ 200 p.1 p.2 hp.1 hp.2) L4

end Solve

/-! ## Counting -/

/-- A leaf with `m ≠ 0` and the leading coefficient of `G` invertible modulo `m`. -/
def leafOK (p : FP × BP) : Bool :=
  let G := btr p.2
  let c := G.getD (G.length - 1) []
  !fzero p.1 && fzero (fmd (fsub (fmul c (finvMod c p.1)) [1]) p.1)

/-- The bound of a leaf: `deg m · deg_Y G`. -/
def leafB (p : FP × BP) : ℕ := ((ftr p.1).length - 1) * ((btr p.2).length - 1)

/-- The census check of a list of leaves: every leaf is good and the bounds add up to `n`. -/
def boundOK (n : ℕ) (L : List (FP × BP)) : Bool :=
  L.all leafOK && decide ((L.map leafB).sum ≤ n)

section Count

variable {K : Type*} [Field K] (φ : ZMod 7 →+* K)

/-- **A leaf has at most `deg m · deg_Y G` points.** -/
theorem leaf_card {p : FP × BP} (hp : leafOK p = true) (T : Finset (K × K))
    (hT : ∀ z ∈ T, OnLeaf φ z.1 z.2 p) : T.card ≤ leafB p := by
  classical
  simp only [leafOK, Bool.and_eq_true, Bool.not_eq_true'] at hp
  obtain ⟨hm, hinv⟩ := hp
  set G := btr p.2 with hGdef
  set c := G.getD (G.length - 1) [] with hcdef
  -- at a root of `m` the leading coefficient does not vanish
  have hc : ∀ x : K, ev1 φ x p.1 = 0 → ev1 φ x c ≠ 0 := by
    intro x hx h0
    have e := ev1_zero_of_fmd φ x hinv hx
    rw [ev1_fsub, ev1_fmul, h0, zero_mul, ev1_cons, ev1_nil, map_one] at e
    norm_num at e
  -- the fibres have at most `deg_Y G` points
  have hfib : ∀ a ∈ T.image Prod.fst, (T.filter fun z => z.1 = a).card ≤ G.length - 1 := by
    intro a ha
    obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp ha
    have hca : ev1 φ z0.1 c ≠ 0 := hc z0.1 (hT z0 hz0).1
    have hne : fib φ z0.1 G ≠ 0 := by
      intro h0
      have e := coeff_fib φ z0.1 G (G.length - 1)
      rw [h0, coeff_zero] at e
      exact hca e.symm
    calc (T.filter fun z => z.1 = z0.1).card
        = ((T.filter fun z => z.1 = z0.1).image Prod.snd).card := by
          refine (Finset.card_image_of_injOn ?_).symm
          intro u hu v hv huv
          have hu' := (Finset.mem_filter.mp hu).2
          have hv' := (Finset.mem_filter.mp hv).2
          exact Prod.ext (hu'.trans hv'.symm) huv
      _ ≤ (fib φ z0.1 G).natDegree := by
          refine Polynomial.card_le_degree_of_subset_roots fun w hw => ?_
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
          have hz' := Finset.mem_filter.mp hz
          rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, eval_fib, ← hz'.2, hGdef, ev2_btr]
          exact (hT z hz'.1).2
      _ ≤ G.length - 1 := natDegree_fib_le φ z0.1 G
  -- the first coordinates are roots of `m`
  have hinj : Function.Injective φ := φ.injective
  have hm0 : (toPoly p.1).map φ ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff hinj]
    exact toPoly_ne_zero hm
  have himg : (T.image Prod.fst).card ≤ (ftr p.1).length - 1 := by
    calc (T.image Prod.fst).card ≤ ((toPoly p.1).map φ).natDegree := by
          refine Polynomial.card_le_degree_of_subset_roots fun w hw => ?_
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
          rw [Polynomial.mem_roots hm0, Polynomial.IsRoot.def, Polynomial.eval_map]
          exact (hT z hz).1
      _ = (toPoly (ftr p.1)).natDegree := by
          rw [Polynomial.natDegree_map_eq_of_injective hinj, toPoly_ftr]
      _ ≤ (ftr p.1).length - 1 := natDegree_toPoly_le _
  calc T.card ≤ (G.length - 1) * (T.image Prod.fst).card :=
        Finset.card_le_mul_card_image T (G.length - 1) hfib
    _ ≤ (G.length - 1) * ((ftr p.1).length - 1) := Nat.mul_le_mul_left _ himg
    _ = leafB p := by rw [leafB, mul_comm]

/-- **The count.** -/
theorem count_le : ∀ (L : List (FP × BP)), L.all leafOK = true → ∀ (T : Finset (K × K)),
    (∀ z ∈ T, ∃ p ∈ L, OnLeaf φ z.1 z.2 p) → T.card ≤ (L.map leafB).sum
  | [], _, T, hT => by
    rcases Finset.eq_empty_or_nonempty T with h | ⟨z, hz⟩
    · rw [h, Finset.card_empty]
      exact le_refl _
    · obtain ⟨p, hp, -⟩ := hT z hz
      simp at hp
  | p :: L, hL, T, hT => by
    classical
    rw [List.all_cons, Bool.and_eq_true] at hL
    rw [List.map_cons, List.sum_cons]
    have h1 := leaf_card φ hL.1 (T.filter fun z => OnLeaf φ z.1 z.2 p)
      (fun z hz => (Finset.mem_filter.mp hz).2)
    have h2 := count_le L hL.2 (T.filter fun z => ¬ OnLeaf φ z.1 z.2 p) (by
      intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
      obtain ⟨q, hq, hq'⟩ := hT z hz1
      rcases List.mem_cons.mp hq with rfl | hq
      · exact absurd hq' hz2
      · exact ⟨q, hq, hq'⟩)
    calc T.card = (T.filter fun z => OnLeaf φ z.1 z.2 p).card +
          (T.filter fun z => ¬ OnLeaf φ z.1 z.2 p).card :=
          (Finset.filter_card_add_filter_neg_card_eq_card _).symm
      _ ≤ leafB p + (L.map leafB).sum := Nat.add_le_add h1 h2

/-- **The census bound of a fibre.** -/
theorem card_le_of_boundOK {n : ℕ} {L : List (FP × BP)} (h : boundOK n L = true)
    (T : Finset (K × K)) (hT : ∀ z ∈ T, ∃ p ∈ L, OnLeaf φ z.1 z.2 p) : T.card ≤ n := by
  rw [boundOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (count_le φ L h.1 T hT).trans h.2

end Count

end Elim14

end NahmDR
