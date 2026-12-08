import NahmDR.Soft24Defs

/-!
# Theorem 24.1: weights of records

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Section 24.1. Give
`a, b - 1, d, D, Z, π` positive weights `K, M, S, P` (minus the logarithms of their sizes). The
weight of a record `(n, l, i, t)` is `nK + lM + iS + tP`. The five vertices of `Pⱼ` are

  `A = (2j, 0, 0, j + 1)`, `B = (j - 1, j + 1, j + 1, 0)`, `C = (0, 2j, 2, 0)`,
  `D = (0, 2j + 2, 0, 0)`, `E = (0, 2j, 0, 1)`.

* Every generator `g` of the truncation (`gensS j`) has a certificate `q g ≥ Σ nᵥ v`,
  `Σ nᵥ = q`, with strict inequality in some coordinate (`genCert`). So the weight of a generator
  exceeds the least weight `w₀` of a vertex (`gen_lt`).
* Every boundary record `e` has a certificate `q e = Σ nᵥ v` (`bdFull`). So its weight is at least
  `w₀`, and exceeds `w₀` as soon as a vertex of its certificate has weight above `w₀` (`bd_lt`).

The certificates come from `tools/soft24/certs2.py` and are checked here by `native_decide`.
-/

namespace NahmDR

namespace Soft24

/-- A record `(n, l, i, t)`. -/
abbrev Rec := ℕ × ℕ × ℕ × ℕ

/-- The vertices `A, B, C, D, E` of `Pⱼ`. -/
def vtxS (j : ℕ) : List Rec :=
  [(2 * j, 0, 0, j + 1), (j - 1, j + 1, j + 1, 0), (0, 2 * j, 2, 0), (0, 2 * j + 2, 0, 0),
    (0, 2 * j, 0, 1)]

def rAdd (e e' : Rec) : Rec := (e.1 + e'.1, e.2.1 + e'.2.1, e.2.2.1 + e'.2.2.1, e.2.2.2 + e'.2.2.2)

def rSmul (k : ℕ) (e : Rec) : Rec := (k * e.1, k * e.2.1, k * e.2.2.1, k * e.2.2.2)

/-- `Σ n vᵢ` over a list of pairs `(i, n)`. -/
def combo (j : ℕ) : List (ℕ × ℕ) → Rec
  | [] => (0, 0, 0, 0)
  | c :: L => rAdd (rSmul c.2 ((vtxS j).getD c.1 (0, 0, 0, 0))) (combo j L)

/-- The certificates of the generators: `(g, q, [(i, nᵢ)])` with `q g ≥ Σ nᵢ vᵢ`. -/
def genCert : ℕ → List (Rec × ℕ × List (ℕ × ℕ))
  | 2 => [
      ((0, 4, 0, 2), 1, [(4, 1)]),
      ((0, 4, 1, 1), 1, [(4, 1)]),
      ((0, 4, 3, 0), 1, [(2, 1)]),
      ((0, 5, 0, 1), 1, [(4, 1)]),
      ((0, 5, 2, 0), 1, [(2, 1)]),
      ((0, 6, 1, 0), 1, [(3, 1)]),
      ((0, 7, 0, 0), 1, [(3, 1)]),
      ((1, 3, 0, 2), 4, [(0, 1), (4, 3)]),
      ((1, 3, 2, 1), 4, [(0, 1), (2, 3)]),
      ((1, 3, 4, 0), 1, [(1, 1)]),
      ((1, 4, 0, 1), 1, [(4, 1)]),
      ((1, 4, 2, 0), 1, [(2, 1)]),
      ((1, 5, 1, 0), 3, [(1, 1), (3, 2)]),
      ((1, 6, 0, 0), 1, [(3, 1)]),
      ((2, 2, 0, 3), 2, [(0, 1), (4, 1)]),
      ((2, 2, 1, 2), 2, [(0, 1), (2, 1)]),
      ((2, 2, 3, 1), 3, [(0, 1), (1, 2)]),
      ((2, 3, 1, 1), 3, [(0, 1), (1, 1), (3, 1)]),
      ((2, 3, 3, 0), 1, [(1, 1)]),
      ((3, 1, 0, 3), 4, [(0, 3), (4, 1)]),
      ((3, 1, 2, 2), 3, [(0, 2), (1, 1)]),
      ((3, 2, 0, 2), 3, [(0, 2), (3, 1)]),
      ((3, 2, 2, 1), 3, [(0, 1), (1, 2)]),
      ((4, 0, 0, 4), 1, [(0, 1)]),
      ((4, 0, 1, 3), 1, [(0, 1)]),
      ((4, 1, 1, 2), 3, [(0, 2), (1, 1)]),
      ((5, 0, 0, 3), 1, [(0, 1)])]
  | 3 => [
      ((0, 6, 0, 2), 1, [(4, 1)]),
      ((0, 6, 1, 1), 1, [(4, 1)]),
      ((0, 6, 3, 0), 1, [(2, 1)]),
      ((0, 7, 0, 1), 1, [(4, 1)]),
      ((0, 7, 2, 0), 1, [(2, 1)]),
      ((0, 8, 1, 0), 1, [(3, 1)]),
      ((0, 9, 0, 0), 1, [(3, 1)]),
      ((1, 5, 0, 2), 6, [(0, 1), (4, 5)]),
      ((1, 5, 2, 1), 6, [(0, 1), (2, 5)]),
      ((1, 5, 4, 0), 2, [(1, 1), (2, 1)]),
      ((1, 6, 0, 1), 1, [(4, 1)]),
      ((1, 6, 2, 0), 1, [(2, 1)]),
      ((1, 7, 1, 0), 4, [(1, 1), (3, 3)]),
      ((1, 8, 0, 0), 1, [(3, 1)]),
      ((2, 4, 0, 3), 3, [(0, 1), (4, 2)]),
      ((2, 4, 1, 2), 3, [(0, 1), (4, 2)]),
      ((2, 4, 3, 1), 4, [(0, 1), (1, 1), (2, 2)]),
      ((2, 4, 5, 0), 1, [(1, 1)]),
      ((2, 5, 1, 1), 12, [(0, 1), (1, 3), (4, 8)]),
      ((2, 5, 3, 0), 2, [(1, 1), (2, 1)]),
      ((3, 3, 0, 3), 2, [(0, 1), (4, 1)]),
      ((3, 3, 2, 2), 2, [(0, 1), (2, 1)]),
      ((3, 3, 4, 1), 4, [(0, 1), (1, 3)]),
      ((3, 4, 0, 2), 3, [(0, 1), (4, 2)]),
      ((3, 4, 2, 1), 4, [(0, 1), (1, 1), (2, 2)]),
      ((3, 4, 4, 0), 1, [(1, 1)]),
      ((4, 2, 0, 4), 3, [(0, 2), (4, 1)]),
      ((4, 2, 1, 3), 3, [(0, 2), (2, 1)]),
      ((4, 2, 3, 2), 2, [(0, 1), (1, 1)]),
      ((4, 3, 1, 2), 2, [(0, 1), (2, 1)]),
      ((4, 3, 3, 1), 4, [(0, 1), (1, 3)]),
      ((5, 1, 0, 4), 6, [(0, 5), (4, 1)]),
      ((5, 1, 2, 3), 4, [(0, 3), (1, 1)]),
      ((5, 2, 0, 3), 4, [(0, 3), (3, 1)]),
      ((5, 2, 2, 2), 2, [(0, 1), (1, 1)]),
      ((6, 0, 0, 5), 1, [(0, 1)]),
      ((6, 0, 1, 4), 1, [(0, 1)]),
      ((6, 1, 1, 3), 4, [(0, 3), (1, 1)]),
      ((7, 0, 0, 4), 1, [(0, 1)])]
  | 4 => [
      ((0, 8, 0, 2), 1, [(4, 1)]),
      ((0, 8, 1, 1), 1, [(4, 1)]),
      ((0, 8, 3, 0), 1, [(2, 1)]),
      ((0, 9, 0, 1), 1, [(4, 1)]),
      ((0, 9, 2, 0), 1, [(2, 1)]),
      ((0, 10, 1, 0), 1, [(3, 1)]),
      ((0, 11, 0, 0), 1, [(3, 1)]),
      ((1, 7, 0, 2), 8, [(0, 1), (4, 7)]),
      ((1, 7, 2, 1), 8, [(0, 1), (2, 7)]),
      ((1, 7, 4, 0), 3, [(1, 1), (2, 2)]),
      ((1, 8, 0, 1), 1, [(4, 1)]),
      ((1, 8, 2, 0), 1, [(2, 1)]),
      ((1, 9, 1, 0), 5, [(1, 1), (3, 4)]),
      ((1, 10, 0, 0), 1, [(3, 1)]),
      ((2, 6, 0, 3), 4, [(0, 1), (4, 3)]),
      ((2, 6, 1, 2), 4, [(0, 1), (4, 3)]),
      ((2, 6, 3, 1), 7, [(0, 1), (1, 2), (2, 4)]),
      ((2, 6, 5, 0), 3, [(1, 2), (2, 1)]),
      ((2, 7, 1, 1), 20, [(0, 1), (1, 4), (4, 15)]),
      ((2, 7, 3, 0), 3, [(1, 1), (2, 2)]),
      ((3, 5, 0, 3), 8, [(0, 3), (4, 5)]),
      ((3, 5, 2, 2), 8, [(0, 3), (2, 5)]),
      ((3, 5, 4, 1), 15, [(0, 3), (1, 7), (2, 5)]),
      ((3, 5, 6, 0), 1, [(1, 1)]),
      ((3, 6, 0, 2), 4, [(0, 1), (4, 3)]),
      ((3, 6, 2, 1), 15, [(0, 3), (1, 2), (2, 10)]),
      ((3, 6, 4, 0), 3, [(1, 2), (2, 1)]),
      ((4, 4, 0, 4), 2, [(0, 1), (4, 1)]),
      ((4, 4, 1, 3), 2, [(0, 1), (2, 1)]),
      ((4, 4, 3, 2), 9, [(0, 3), (1, 4), (2, 2)]),
      ((4, 4, 5, 1), 5, [(0, 1), (1, 4)]),
      ((4, 5, 1, 2), 5, [(0, 2), (1, 1), (3, 2)]),
      ((4, 5, 3, 1), 15, [(0, 3), (1, 7), (2, 5)]),
      ((4, 5, 5, 0), 1, [(1, 1)]),
      ((5, 3, 0, 4), 8, [(0, 5), (4, 3)]),
      ((5, 3, 2, 3), 6, [(0, 3), (1, 2), (2, 1)]),
      ((5, 3, 4, 2), 5, [(0, 2), (1, 3)]),
      ((5, 4, 0, 3), 5, [(0, 3), (3, 2)]),
      ((5, 4, 2, 2), 15, [(0, 6), (1, 4), (2, 5)]),
      ((5, 4, 4, 1), 5, [(0, 1), (1, 4)]),
      ((6, 2, 0, 5), 4, [(0, 3), (4, 1)]),
      ((6, 2, 1, 4), 4, [(0, 3), (2, 1)]),
      ((6, 2, 3, 3), 5, [(0, 3), (1, 2)]),
      ((6, 3, 1, 3), 15, [(0, 9), (1, 1), (2, 5)]),
      ((6, 3, 3, 2), 5, [(0, 2), (1, 3)]),
      ((7, 1, 0, 5), 8, [(0, 7), (4, 1)]),
      ((7, 1, 2, 4), 5, [(0, 4), (1, 1)]),
      ((7, 2, 0, 4), 5, [(0, 4), (3, 1)]),
      ((7, 2, 2, 3), 5, [(0, 3), (1, 2)]),
      ((8, 0, 0, 6), 1, [(0, 1)]),
      ((8, 0, 1, 5), 1, [(0, 1)]),
      ((8, 1, 1, 4), 5, [(0, 4), (1, 1)]),
      ((9, 0, 0, 5), 1, [(0, 1)])]
  | _ => []

/-- The boundary records with their certificates `(c, e, (α, β, γ), q, [(i, nᵢ)])`, `q e = Σ nᵢ vᵢ`;
the first three entries are `bdData j`. -/
def bdFull : ℕ → List (ℚ × Rec × (ℕ × ℕ × ℕ) × ℕ × List (ℕ × ℕ))
  | 2 => [
      (1 / 4, (0, 4, 0, 1), (6, 2, 2), 1, [(4, 1)]),
      ((-1 / 2), (0, 4, 2, 0), (5, 1, 1), 1, [(2, 1)]),
      ((-1 / 2), (0, 5, 1, 0), (6, 1, 2), 2, [(2, 1), (3, 1)]),
      ((-1 / 6), (0, 6, 0, 0), (7, 1, 3), 1, [(3, 1)]),
      ((-1), (1, 3, 1, 1), (4, 1, 1), 6, [(0, 1), (1, 2), (4, 3)]),
      (1 / 6, (1, 3, 3, 0), (3, 0, 0), 1, [(1, 1)]),
      ((-5 / 8), (2, 2, 0, 2), (3, 1, 1), 2, [(0, 1), (4, 1)]),
      (1 / 2, (2, 2, 2, 1), (2, 0, 0), 3, [(0, 1), (1, 2)]),
      (5 / 8, (3, 1, 1, 2), (1, 0, 0), 3, [(0, 2), (1, 1)]),
      (5 / 16, (4, 0, 0, 3), (0, 0, 0), 1, [(0, 1)])]
  | 3 => [
      ((-1 / 6), (0, 6, 0, 1), (9, 3, 3), 1, [(4, 1)]),
      (1 / 2, (0, 6, 2, 0), (8, 2, 2), 1, [(2, 1)]),
      (1 / 2, (0, 7, 1, 0), (9, 2, 3), 2, [(2, 1), (3, 1)]),
      (1 / 8, (0, 8, 0, 0), (10, 2, 4), 1, [(3, 1)]),
      (3 / 2, (1, 5, 1, 1), (7, 2, 2), 12, [(0, 1), (1, 3), (4, 8)]),
      ((-1 / 2), (1, 5, 3, 0), (6, 1, 1), 2, [(1, 1), (2, 1)]),
      (5 / 4, (2, 4, 0, 2), (6, 2, 2), 3, [(0, 1), (4, 2)]),
      ((-2), (2, 4, 2, 1), (5, 1, 1), 4, [(0, 1), (1, 1), (2, 2)]),
      (1 / 8, (2, 4, 4, 0), (4, 0, 0), 1, [(1, 1)]),
      ((-25 / 8), (3, 3, 1, 2), (4, 1, 1), 2, [(0, 1), (2, 1)]),
      (2 / 3, (3, 3, 3, 1), (3, 0, 0), 4, [(0, 1), (1, 3)]),
      ((-15 / 8), (4, 2, 0, 3), (3, 1, 1), 3, [(0, 2), (4, 1)]),
      (25 / 16, (4, 2, 2, 2), (2, 0, 0), 2, [(0, 1), (1, 1)]),
      (15 / 8, (5, 1, 1, 3), (1, 0, 0), 4, [(0, 3), (1, 1)]),
      (1105 / 1152, (6, 0, 0, 4), (0, 0, 0), 1, [(0, 1)])]
  | 4 => [
      (1 / 8, (0, 8, 0, 1), (12, 4, 4), 1, [(4, 1)]),
      ((-1 / 2), (0, 8, 2, 0), (11, 3, 3), 1, [(2, 1)]),
      ((-1 / 2), (0, 9, 1, 0), (12, 3, 4), 2, [(2, 1), (3, 1)]),
      ((-1 / 8), (0, 10, 0, 0), (13, 3, 5), 1, [(3, 1)]),
      ((-2), (1, 7, 1, 1), (10, 3, 3), 20, [(0, 1), (1, 4), (4, 15)]),
      (1, (1, 7, 3, 0), (9, 2, 2), 3, [(1, 1), (2, 2)]),
      ((-25 / 12), (2, 6, 0, 2), (9, 3, 3), 4, [(0, 1), (4, 3)]),
      (5, (2, 6, 2, 1), (8, 2, 2), 15, [(0, 3), (1, 2), (2, 10)]),
      ((-5 / 8), (2, 6, 4, 0), (7, 1, 1), 3, [(1, 2), (2, 1)]),
      (75 / 8, (3, 5, 1, 2), (7, 2, 2), 10, [(0, 3), (1, 2), (4, 5)]),
      ((-4), (3, 5, 3, 1), (6, 1, 1), 15, [(0, 3), (1, 7), (2, 5)]),
      (1 / 8, (3, 5, 5, 0), (5, 0, 0), 1, [(1, 1)]),
      (105 / 16, (4, 4, 0, 3), (6, 2, 2), 2, [(0, 1), (4, 1)]),
      ((-175 / 16), (4, 4, 2, 2), (5, 1, 1), 15, [(0, 6), (1, 4), (2, 5)]),
      (1, (4, 4, 4, 1), (4, 0, 0), 5, [(0, 1), (1, 4)]),
      ((-15), (5, 3, 1, 3), (4, 1, 1), 15, [(0, 9), (1, 1), (2, 5)]),
      (175 / 48, (5, 3, 3, 2), (3, 0, 0), 5, [(0, 2), (1, 3)]),
      ((-1105 / 128), (6, 2, 0, 4), (3, 1, 1), 4, [(0, 3), (4, 1)]),
      (15 / 2, (6, 2, 2, 3), (2, 0, 0), 5, [(0, 3), (1, 2)]),
      (1105 / 128, (7, 1, 1, 4), (1, 0, 0), 5, [(0, 4), (1, 1)]),
      (565 / 128, (8, 0, 0, 5), (0, 0, 0), 1, [(0, 1)])]
  | _ => []

/-- The checks of the certificates. -/
def genOK (j : ℕ) : Bool :=
  (genCert j).map Prod.fst == gensS j && (genCert j).all fun c =>
    (c.2.2.map Prod.snd).sum == c.2.1 && geR (rSmul c.2.1 c.1) (combo j c.2.2) &&
      !(rSmul c.2.1 c.1 == combo j c.2.2) && c.2.2.all fun p => decide (p.1 < 5)

def bdOK (j : ℕ) : Bool :=
  (bdFull j).map (fun r => (r.1, r.2.1, r.2.2.1)) == bdData j && (bdFull j).all fun r =>
    (r.2.2.2.2.map Prod.snd).sum == r.2.2.2.1 && rSmul r.2.2.2.1 r.2.1 == combo j r.2.2.2.2 &&
      decide (0 < r.2.2.2.1) && r.2.2.2.2.all fun p => decide (p.1 < 5) && decide (0 < p.2)

theorem genOK_two : genOK 2 = true := by native_decide
theorem genOK_three : genOK 3 = true := by native_decide
theorem genOK_four : genOK 4 = true := by native_decide
theorem bdOK_two : bdOK 2 = true := by native_decide
theorem bdOK_three : bdOK 3 = true := by native_decide
theorem bdOK_four : bdOK 4 = true := by native_decide

/-! ## Weights -/

/-- The weight of a record. -/
def Wt (K M S P : ℝ) (e : Rec) : ℝ := e.1 * K + e.2.1 * M + e.2.2.1 * S + e.2.2.2 * P

variable {K M S P : ℝ}

theorem Wt_add (e e' : Rec) : Wt K M S P (rAdd e e') = Wt K M S P e + Wt K M S P e' := by
  simp only [Wt, rAdd, Nat.cast_add]
  ring

theorem Wt_smul (k : ℕ) (e : Rec) : Wt K M S P (rSmul k e) = k * Wt K M S P e := by
  simp only [Wt, rSmul, Nat.cast_mul]
  ring

theorem Wt_combo (j : ℕ) : ∀ L : List (ℕ × ℕ),
    Wt K M S P (combo j L) =
      (L.map fun c => (c.2 : ℝ) * Wt K M S P ((vtxS j).getD c.1 (0, 0, 0, 0))).sum
  | [] => by simp [combo, Wt]
  | c :: L => by
    rw [combo, Wt_add, Wt_smul, Wt_combo j L, List.map_cons, List.sum_cons]

/-- A lower bound for the weights of the listed vertices bounds the combination. -/
theorem combo_ge {j : ℕ} {w0 : ℝ}
    (h0 : ∀ i < 5, w0 ≤ Wt K M S P ((vtxS j).getD i (0, 0, 0, 0))) :
    ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.1 < 5) →
      (L.map Prod.snd).sum * w0 ≤ Wt K M S P (combo j L)
  | [], _ => by simp [combo, Wt]
  | c :: L, hL => by
    rw [combo, Wt_add, Wt_smul, List.map_cons, List.sum_cons, Nat.cast_add]
    have h1 := h0 c.1 (hL c (List.mem_cons.mpr (Or.inl rfl)))
    have h2 := combo_ge h0 L fun p hp => hL p (List.mem_cons_of_mem _ hp)
    have hc : (0 : ℝ) ≤ c.2 := Nat.cast_nonneg _
    nlinarith

/-- The same with strict inequality when some listed vertex (with positive multiplicity) has
weight above the bound. -/
theorem combo_gt {j : ℕ} {w0 : ℝ}
    (h0 : ∀ i < 5, w0 ≤ Wt K M S P ((vtxS j).getD i (0, 0, 0, 0))) :
    ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.1 < 5 ∧ 0 < p.2) →
      (∃ p ∈ L, w0 < Wt K M S P ((vtxS j).getD p.1 (0, 0, 0, 0))) →
      (L.map Prod.snd).sum * w0 < Wt K M S P (combo j L)
  | [], _, h => by
    obtain ⟨p, hp, _⟩ := h
    exact absurd hp (by simp)
  | c :: L, hL, h => by
    rw [combo, Wt_add, Wt_smul, List.map_cons, List.sum_cons, Nat.cast_add]
    have hc1 := hL c (List.mem_cons.mpr (Or.inl rfl))
    have h1 := h0 c.1 hc1.1
    have hc : (0 : ℝ) < c.2 := by exact_mod_cast hc1.2
    by_cases hcase : w0 < Wt K M S P ((vtxS j).getD c.1 (0, 0, 0, 0))
    · have h2 := combo_ge h0 L fun p hp => (hL p (List.mem_cons_of_mem _ hp)).1
      nlinarith
    · obtain ⟨p, hp, hpw⟩ := h
      have hpL : p ∈ L := by
        rcases List.mem_cons.mp hp with h3 | h3
        · rw [h3] at hpw
          exact absurd hpw hcase
        · exact h3
      have h2 := combo_gt h0 L (fun p hp => hL p (List.mem_cons_of_mem _ hp)) ⟨p, hpL, hpw⟩
      nlinarith

/-- With positive weights, dominating a record strictly increases the weight. -/
theorem Wt_lt_of_ge (hK : 0 < K) (hM : 0 < M) (hS : 0 < S) (hP : 0 < P) {e g : Rec}
    (h : geR e g = true) (hne : e ≠ g) : Wt K M S P g < Wt K M S P e := by
  simp only [geR, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have c1 : (g.1 : ℝ) ≤ e.1 := by exact_mod_cast h1
  have c2 : (g.2.1 : ℝ) ≤ e.2.1 := by exact_mod_cast h2
  have c3 : (g.2.2.1 : ℝ) ≤ e.2.2.1 := by exact_mod_cast h3
  have c4 : (g.2.2.2 : ℝ) ≤ e.2.2.2 := by exact_mod_cast h4
  by_contra hle
  have hle' : Wt K M S P e ≤ Wt K M S P g := not_lt.mp hle
  simp only [Wt] at hle'
  have m1 : (g.1 : ℝ) * K ≤ e.1 * K := mul_le_mul_of_nonneg_right c1 hK.le
  have m2 : (g.2.1 : ℝ) * M ≤ e.2.1 * M := mul_le_mul_of_nonneg_right c2 hM.le
  have m3 : (g.2.2.1 : ℝ) * S ≤ e.2.2.1 * S := mul_le_mul_of_nonneg_right c3 hS.le
  have m4 : (g.2.2.2 : ℝ) * P ≤ e.2.2.2 * P := mul_le_mul_of_nonneg_right c4 hP.le
  have z1 : (e.1 : ℝ) * K = g.1 * K := by linarith
  have z2 : (e.2.1 : ℝ) * M = g.2.1 * M := by linarith
  have z3 : (e.2.2.1 : ℝ) * S = g.2.2.1 * S := by linarith
  have z4 : (e.2.2.2 : ℝ) * P = g.2.2.2 * P := by linarith
  have y1 : e.1 = g.1 := by exact_mod_cast mul_right_cancel₀ hK.ne' z1
  have y2 : e.2.1 = g.2.1 := by exact_mod_cast mul_right_cancel₀ hM.ne' z2
  have y3 : e.2.2.1 = g.2.2.1 := by exact_mod_cast mul_right_cancel₀ hS.ne' z3
  have y4 : e.2.2.2 = g.2.2.2 := by exact_mod_cast mul_right_cancel₀ hP.ne' z4
  exact hne (Prod.ext y1 (Prod.ext y2 (Prod.ext y3 y4)))

/-- **A generator weighs more than the lightest vertex.** -/
theorem gen_lt {j : ℕ} (hok : genOK j = true) (hK : 0 < K) (hM : 0 < M) (hS : 0 < S)
    (hP : 0 < P) {w0 : ℝ} (h0 : ∀ i < 5, w0 ≤ Wt K M S P ((vtxS j).getD i (0, 0, 0, 0))) :
    ∀ g ∈ gensS j, w0 < Wt K M S P g := by
  intro g hg
  simp only [genOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hmap, hall⟩ := hok
  rw [← hmap] at hg
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
  have h := hall c hc
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
    List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hsum, hge⟩, hne⟩, hlt⟩ := h
  have h1 := Wt_lt_of_ge hK hM hS hP hge hne
  have h2 := combo_ge h0 c.2.2 hlt
  rw [Wt_smul] at h1
  rw [hsum] at h2
  have hq : (0 : ℝ) ≤ c.2.1 := Nat.cast_nonneg _
  by_contra hle
  have hle' : Wt K M S P c.1 ≤ w0 := not_lt.mp hle
  nlinarith

/-- **A boundary record weighs at least as much as the lightest vertex**, and more if a vertex
of its certificate does. -/
theorem bd_ge {j : ℕ} (hok : bdOK j = true) {w0 : ℝ}
    (h0 : ∀ i < 5, w0 ≤ Wt K M S P ((vtxS j).getD i (0, 0, 0, 0))) :
    ∀ r ∈ bdFull j, w0 ≤ Wt K M S P r.2.1 := by
  intro r hr
  simp only [bdOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  have h := hok.2 r hr
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hsum, hcomb⟩, hq⟩, hL⟩ := h
  have h2 := combo_ge h0 r.2.2.2.2 fun p hp => (hL p hp).1
  rw [← hcomb, Wt_smul, hsum] at h2
  have hq' : (0 : ℝ) < r.2.2.2.1 := by exact_mod_cast hq
  nlinarith

theorem bd_lt {j : ℕ} (hok : bdOK j = true) {w0 : ℝ}
    (h0 : ∀ i < 5, w0 ≤ Wt K M S P ((vtxS j).getD i (0, 0, 0, 0))) :
    ∀ r ∈ bdFull j, (∃ p ∈ r.2.2.2.2, w0 < Wt K M S P ((vtxS j).getD p.1 (0, 0, 0, 0))) →
      w0 < Wt K M S P r.2.1 := by
  intro r hr hex
  simp only [bdOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  have h := hok.2 r hr
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hsum, hcomb⟩, hq⟩, hL⟩ := h
  have h2 := combo_gt h0 r.2.2.2.2 hL hex
  rw [← hcomb, Wt_smul, hsum] at h2
  have hq' : (0 : ℝ) < r.2.2.2.1 := by exact_mod_cast hq
  nlinarith

end Soft24

end NahmDR
