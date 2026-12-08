import NahmDR.Soft24Defs

/-!
# Section 24.6: the polynomials `Pⱼ` at a deep point that is not soft

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.6:
"For `v(Z) = 0`, the following support calculation gives the same conclusion. Set
`m = v(D) = k + μ`, with `μ > 0`. The projected supports of `Pⱼ = (7^κ)^{j+1} b^{j+1} h^{3j} Ψⱼ`,
`j = 2, 3`, lie above the segment `(2j, 0, j + 1) −− (2j, j + 1, 0)` in the weights `(k, μ, κ)`."

In the chart of Theorem 24.1 (`Soft24Defs.lean`: `X = h - a`, `Y = (b² + D)/h - d`,
`B = (Z + hV)/(bπ)`, `C = V/π`), `Pⱼ` is a polynomial in `a, b - 1, d, D, Z, π` over
`ℤ₍₇₎[h, 1/h, V]`. Let `n` be the degree of a monomial in `a, b - 1, d`, and `l`, `t` its degrees
in `D`, `π`. With `Z` a unit, `‖a‖, ‖b - 1‖, ‖d‖ ≤ u`, `‖D‖ = u m₁`, `‖π‖ = m₂` (`m₁, m₂ < 1`),
a monomial has size at most `u^{n + l} m₁^l m₂^t`. The claim is that every monomial of `Pⱼ` has

  `n + l ≥ 2j`  and  `l + t ≥ j + 1`,

and that the monomials with equality in both, the segment, are

  `P₂ ∼ 5/16 F⁴π³ + 5/8 F³(hZD)π² + 1/2 F²(hZD)²π + 1/6 F(hZD)³`,
  `P₃ ∼ 1105/1152 F⁶π⁴ + 15/8 F⁵(hZD)π³ + 25/16 F⁴(hZD)²π² + 2/3 F³(hZD)³π + 1/8 F²(hZD)⁴`

with `F = (2h + 1)a + (h - h²)(b - 1) - (h³ + 2h²)d`: in `R = hZD/(Fπ)` these are the paper's
numerators `8R³ + 24R² + 30R + 15` and `144R⁴ + 768R³ + 1800R² + 2160R + 1105`.

This file computes `Pⱼ` with every product truncated: a term is dropped if
`n + l ≥ 2j, l + t ≥ j + 2` or `n + l ≥ 2j + 1, l + t ≥ j + 1` (the generators `gensD j`; the
exponent of `Z` plays no role). A dropped term is smaller than the segment by the factor
`max(m₁, m₂, u)`. The result is compared with the segment form `bdD j` (`deepChk`). The
truncation of Theorem 24.1 cannot be used: it drops high powers of `Z`, which is a unit here.

The definitions are those of `Soft24Defs.lean` with a list of generators `G` in place of
`gensS j`. `tools/deep24/deep.py` is the python-flint prototype (it also computes `P₂`, `P₃`
exactly: 11,883 and 97,246 terms, all above the segment).
-/

namespace NahmDR

namespace Seg24

open Calc QPoly Univ Univ5 Deriv7 Soft24

/-! ## Truncation by a list of generators -/

/-- A term is dropped if its record dominates a generator. -/
def dropS (G : List (ℕ × ℕ × ℕ × ℕ)) (m : Mon) : Bool := G.any (geR (recOf m))

/-- The terms that are kept. -/
def keepS (G : List (ℕ × ℕ × ℕ × ℕ)) (p : QPoly) : QPoly := p.filter fun t => !dropS G t.1

/-- The truncated product. -/
def tmul (G : List (ℕ × ℕ × ℕ × ℕ)) (p q : QPoly) : QPoly :=
  cancelS (TData.bsum 30 (p.map fun t => keepS G (mulTerm t.1 t.2 q)))

/-- The truncated product, with a flag: both factors and the product are `7`-integral. -/
def tmulF (G : List (ℕ × ℕ × ℕ × ℕ)) (p q : QPoly × Bool) : QPoly × Bool :=
  let r := tmul G p.1 q.1
  (r, p.2 && q.2 && intOK r)

/-- Truncated powers. -/
def tpow (G : List (ℕ × ℕ × ℕ × ℕ)) (b : QPoly) : ℕ → QPoly × Bool
  | 0 => (cS 1, true)
  | k + 1 => tmulF G (tpow G b k) (b, intOK b)

/-- The table of truncated powers `b⁰, …, bᴺ`. -/
def tabOf (G : List (ℕ × ℕ × ℕ × ℕ)) (b : QPoly) (N : ℕ) : List (QPoly × Bool) :=
  (List.range (N + 1)).map (tpow G b)

/-- The truncated value of one term of the universal `Ψⱼ` (`Soft24.termT`). -/
def termT (G : List (ℕ × ℕ × ℕ × ℕ)) (j : ℕ) (T : List (List (QPoly × Bool)))
    (Tb TU : List (QPoly × Bool)) (t : Mon × ℚ) : QPoly × Bool :=
  let m := t.1
  let e1 := m.getD 6 0
  let e2 := m.getD 7 0
  let s0 := smul t.2
    (mul (pow nvS sh (3 * j)) (mul (pow nvS sV e2) (pow nvS sp (j + 1 - e1 - e2))))
  let s : QPoly × Bool := (s0, intOK s0)
  let s1 := tmulF G s (look Tb (j + 1 - e1))
  let s2 := tmulF G s1 (look TU e1)
  varsS.foldl (fun acc i => if m.getD i 0 = 0 then acc else
    tmulF G acc (look (T.getD i []) (m.getD i 0))) s2

/-- The tables for `Ψⱼ`. -/
def tablesS (G : List (ℕ × ℕ × ℕ × ℕ)) (p : QPoly) : List (List (QPoly × Bool)) :=
  (List.range 30).map fun i => tabOf G (baseS i) (maxExp i p)

/-- **Stage one**: the truncated `Pⱼ` with `X, Y` kept as the variables `ξ, η`, and the flag of
all the products. -/
def TS1 (G : List (ℕ × ℕ × ℕ × ℕ)) (j : ℕ) : QPoly × Bool :=
  let p := get Wt22.psi4s j
  let T := tablesS G p
  let Tb := tabOf G sb (j + 1)
  let TU := tabOf G sU (j + 1)
  let rs := p.map (termT G j T Tb TU)
  let S := TData.bsum 30 (rs.map Prod.fst)
  (S, rs.all Prod.snd && intOK S)

/-- Horner's rule `g₀ + s (g₁ + s (g₂ + ⋯))` with truncated products, and a flag. -/
def hornT (G : List (ℕ × ℕ × ℕ × ℕ)) (s : QPoly) : List QPoly → QPoly × Bool
  | [] => ([], true)
  | g :: gs =>
    let r := tmulF G (hornT G s gs) (s, intOK s)
    let q := add g r.1
    (q, r.2 && intOK g && intOK q)

/-- Substitute `s` for the variable `i` by truncated Horner. -/
def hornS (G : List (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) (s : QPoly) (A : QPoly × Bool) : QPoly × Bool :=
  let r := hornT G s ((List.range (maxExp i A.1 + 1)).map fun k => groupAt i k A.1)
  (r.1, A.2 && r.2)

/-- **The truncated `Pⱼ`**: stage one, then `η ↦ Y = (b² + D)/h - d` and `ξ ↦ X = h - a`. -/
def TS (G : List (ℕ × ℕ × ℕ × ℕ)) (j : ℕ) : QPoly × Bool :=
  hornS G 39 sX (hornS G 40 sY (TS1 G j))

/-! ## The deep generators and the segment -/

/-- The minimal records `(n, l, i, t)` with `n + l ≥ 2j, l + t ≥ j + 2` or
`n + l ≥ 2j + 1, l + t ≥ j + 1`. The exponent `i` of `Z` is `0`. -/
def gensD (j : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range (2 * j + 1)).map fun l => (2 * j - l, l, 0, j + 2 - l)) ++
    ((List.range (2 * j + 2)).map fun l => (2 * j + 1 - l, l, 0, j + 1 - l))

/-- The segment of `Pⱼ`: `(c, (n, l, i, t), (α, β, γ))` stands for
`c Fⁿ h^α (1 + h)^β V^γ Dˡ Zⁱ πᵗ` (`Soft24.bdTerm`). The term `i` is
`cᵢ F^{2j - i} (hZD)ⁱ π^{j + 1 - i}`. -/
def bdDataD : ℕ → List (ℚ × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
  | 2 => [(5 / 16, (4, 0, 0, 3), (0, 0, 0)),
      (5 / 8, (3, 1, 1, 2), (1, 0, 0)),
      (1 / 2, (2, 2, 2, 1), (2, 0, 0)),
      (1 / 6, (1, 3, 3, 0), (3, 0, 0))]
  | 3 => [(1105 / 1152, (6, 0, 0, 4), (0, 0, 0)),
      (15 / 8, (5, 1, 1, 3), (1, 0, 0)),
      (25 / 16, (4, 2, 2, 2), (2, 0, 0)),
      (2 / 3, (3, 3, 3, 1), (3, 0, 0)),
      (1 / 8, (2, 4, 4, 0), (4, 0, 0))]
  | _ => []

/-- The segment form of `Pⱼ`. -/
def bdD (j : ℕ) : QPoly := TData.bsum 30 ((bdDataD j).map bdTerm)

/-- **The check for `Pⱼ` at a deep point**: the universal polynomial has the right shape, every
truncated product is `7`-integral, and the truncated `Pⱼ` is the segment form. -/
def deepChk (j : ℕ) : Bool :=
  let r := TS (gensD j) j
  psiChk j (get Wt22.psi4s j) && r.2 && (normalize (sub r.1 (bdD j))).isEmpty

end Seg24

end NahmDR
