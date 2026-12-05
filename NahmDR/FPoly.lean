import Mathlib

/-!
# Computable polynomials over `𝔽₇` and checked gcd certificates

The integral chart of Section 7 bounds `[K : ℚ]` by reducing the equations `Q₂, Q₃, Q₄` modulo
seven. This file provides the arithmetic over `ZMod 7` for that count:

* a polynomial is the list `[a₀, a₁, …]` of its coefficients (`FP`), with value `toPoly`;
* `fadd`, `fsmul`, `fsub`, `fmul`, `fpow` are the usual operations, and agree with the operations
  of `(ZMod 7)[X]` (`toPoly_fadd`, …);
* `mkCert` computes, by the extended Euclidean algorithm, a gcd `g` of three polynomials with
  Bezout multipliers, and splits off the factors `X` and `X + 1` of `g`;
* `certOK` checks such a certificate. Only the check is trusted: the theorem
  `natDegree_le_of_certOK` turns a successful check into a degree bound for every common divisor
  coprime to `X` and `X + 1`, whatever algorithm produced the certificate.

The functions are defined by structural recursion (the Euclidean loops take a fuel argument), so
they run as compiled code (`native_decide`).
-/

namespace NahmDR

namespace FPoly

open Polynomial

/-- `ZMod 7` is a field. -/
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- A polynomial over `ZMod 7`, as the list `[a₀, a₁, …]` of its coefficients. -/
abbrev FP := List (ZMod 7)

/-- The polynomial with coefficient list `l`. -/
noncomputable def toPoly : FP → (ZMod 7)[X]
  | [] => 0
  | a :: l => C a + X * toPoly l

@[simp] theorem toPoly_nil : toPoly [] = 0 := rfl

@[simp] theorem toPoly_cons (a : ZMod 7) (l : FP) : toPoly (a :: l) = C a + X * toPoly l := rfl

/-! ## Operations -/

def fadd : FP → FP → FP
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: fadd p q

def fsmul (c : ZMod 7) : FP → FP
  | [] => []
  | a :: p => (c * a) :: fsmul c p

def fsub (p q : FP) : FP := fadd p (fsmul (-1) q)

def fmul : FP → FP → FP
  | [], _ => []
  | a :: p, q => fadd (fsmul a q) (0 :: fmul p q)

def fpow (p : FP) : ℕ → FP
  | 0 => [1]
  | k + 1 => fmul (fpow p k) p

/-- All coefficients vanish. -/
def fzero : FP → Bool
  | [] => true
  | a :: l => decide (a = 0) && fzero l

/-- Equality of the polynomials (not of the lists). -/
def feq (p q : FP) : Bool := fzero (fsub p q)

/-! ## Semantics -/

theorem toPoly_fadd (p q : FP) : toPoly (fadd p q) = toPoly p + toPoly q := by
  induction p generalizing q with
  | nil => simp [fadd]
  | cons a p ih =>
    cases q with
    | nil => simp [fadd]
    | cons b q =>
      simp only [fadd, toPoly_cons, ih, C_add]
      ring

theorem toPoly_fsmul (c : ZMod 7) (p : FP) : toPoly (fsmul c p) = C c * toPoly p := by
  induction p with
  | nil => simp [fsmul]
  | cons a p ih =>
    simp only [fsmul, toPoly_cons, ih, C_mul]
    ring

theorem toPoly_fsub (p q : FP) : toPoly (fsub p q) = toPoly p - toPoly q := by
  simp only [fsub, toPoly_fadd, toPoly_fsmul, C_neg, C_1]
  ring

theorem toPoly_fmul (p q : FP) : toPoly (fmul p q) = toPoly p * toPoly q := by
  induction p with
  | nil => simp [fmul]
  | cons a p ih =>
    simp only [fmul, toPoly_fadd, toPoly_fsmul, toPoly_cons, ih, map_zero]
    ring

theorem toPoly_fpow (p : FP) (k : ℕ) : toPoly (fpow p k) = toPoly p ^ k := by
  induction k with
  | zero => simp [fpow]
  | succ k ih => simp only [fpow, toPoly_fmul, ih, pow_succ]

theorem toPoly_eq_zero_of_fzero : ∀ (l : FP), fzero l = true → toPoly l = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [fzero, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toPoly_cons, h.1, toPoly_eq_zero_of_fzero l h.2, map_zero, mul_zero, add_zero]

theorem fzero_of_toPoly_eq_zero : ∀ (l : FP), toPoly l = 0 → fzero l = true
  | [], _ => rfl
  | a :: l, h => by
    have h0 : a = 0 := by
      have := congrArg (fun p => Polynomial.coeff p 0) h
      simpa using this
    have h1 : toPoly l = 0 := by
      rw [toPoly_cons, h0, map_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero
    simp only [fzero, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h0, fzero_of_toPoly_eq_zero l h1⟩

theorem toPoly_ne_zero {l : FP} (h : fzero l = false) : toPoly l ≠ 0 := fun h0 => by
  have h1 := fzero_of_toPoly_eq_zero l h0
  rw [h] at h1
  exact Bool.false_ne_true h1

theorem toPoly_eq_of_feq {p q : FP} (h : feq p q = true) : toPoly p = toPoly q := by
  have h0 := toPoly_eq_zero_of_fzero (fsub p q) h
  rw [toPoly_fsub, sub_eq_zero] at h0
  exact h0

theorem coeff_toPoly (l : FP) (n : ℕ) : (toPoly l).coeff n = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n => simp [ih, coeff_X_mul, coeff_C_succ]

theorem natDegree_toPoly_le (l : FP) : (toPoly l).natDegree ≤ l.length - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_toPoly]
  apply List.getD_eq_default
  omega

@[simp] theorem toPoly_X : toPoly [0, 1] = X := by simp

@[simp] theorem toPoly_X_add_one : toPoly [1, 1] = X + 1 := by
  simp only [toPoly_cons, toPoly_nil, map_one, mul_zero, add_zero, mul_one]
  ring

/-! ## Certificates

`certOK Ps As g gp a b n` checks `∑ Aᵢ Pᵢ = g`, `g = Xᵃ (X + 1)ᵇ gp`, `gp ≠ 0` and
`deg gp ≤ n`. -/

/-- `∑ Aᵢ Pᵢ`. -/
def combo : List FP → List FP → FP
  | A :: As, P :: Ps => fadd (fmul A P) (combo As Ps)
  | _, _ => []

def certOK (Ps As : List FP) (g gp : FP) (a b n : ℕ) : Bool :=
  feq (combo As Ps) g && feq (fmul (fpow [0, 1] a) (fmul (fpow [1, 1] b) gp)) g &&
    !fzero gp && decide (gp.length ≤ n + 1)

theorem dvd_combo {μ : (ZMod 7)[X]} :
    ∀ (As Ps : List FP), (∀ P ∈ Ps, μ ∣ toPoly P) → μ ∣ toPoly (combo As Ps)
  | A :: As, P :: Ps, h => by
    rw [combo, toPoly_fadd, toPoly_fmul]
    exact dvd_add (dvd_mul_of_dvd_right (h P (List.mem_cons.mpr (Or.inl rfl))) _)
      (dvd_combo As Ps fun Q hQ => h Q (List.mem_cons.mpr (Or.inr hQ)))
  | [], _, _ => by
    show μ ∣ toPoly []
    simp
  | _ :: _, [], _ => by
    show μ ∣ toPoly []
    simp

/-- **The count.** A common divisor of the `Pᵢ` that is coprime to `X` and `X + 1` has degree at
most `n`, if the certificate checks. -/
theorem natDegree_le_of_certOK {μ : (ZMod 7)[X]} {Ps As : List FP} {g gp : FP} {a b n : ℕ}
    (hc : certOK Ps As g gp a b n = true) (hP : ∀ P ∈ Ps, μ ∣ toPoly P)
    (hX : IsCoprime μ X) (hX1 : IsCoprime μ (X + 1)) : μ.natDegree ≤ n := by
  simp only [certOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  have hg : μ ∣ toPoly g := by
    rw [← toPoly_eq_of_feq h1]
    exact dvd_combo As Ps hP
  rw [← toPoly_eq_of_feq h2, toPoly_fmul, toPoly_fmul, toPoly_fpow, toPoly_fpow, toPoly_X,
    toPoly_X_add_one] at hg
  have hgp : μ ∣ toPoly gp :=
    (hX1.pow_right).dvd_of_dvd_mul_left ((hX.pow_right).dvd_of_dvd_mul_left hg)
  have hne := toPoly_ne_zero h3
  calc μ.natDegree ≤ (toPoly gp).natDegree := Polynomial.natDegree_le_of_dvd hgp hne
    _ ≤ gp.length - 1 := natDegree_toPoly_le gp
    _ ≤ n := by omega

/-! ## Producing certificates (untrusted)

The extended Euclidean algorithm. Nothing about these functions is proved: their output is only
used through `certOK`. -/

/-- Drop trailing zero coefficients. -/
def ftrim (p : FP) : FP := (p.reverse.dropWhile fun a => decide (a = 0)).reverse

/-- Leading coefficient (of the trimmed list). -/
def flead (p : FP) : ZMod 7 := (ftrim p).getLastD 0

/-- Inverse in `𝔽₇` (`a⁶ = 1`). -/
def finv (a : ZMod 7) : ZMod 7 := a ^ 5

def fshift (k : ℕ) (p : FP) : FP := List.replicate k 0 ++ p

/-- Division with remainder by `q`, accumulating the quotient in `acc`. -/
def fdivAux (q : FP) : ℕ → FP → FP → FP × FP
  | 0, acc, p => (acc, p)
  | n + 1, acc, p =>
    let p' := ftrim p
    let q' := ftrim q
    if q'.length = 0 ∨ p'.length < q'.length then (acc, p')
    else
      let k := p'.length - q'.length
      let c := flead p' * finv (flead q')
      fdivAux q n (fadd acc (fshift k [c])) (fsub p' (fshift k (fsmul c q')))

/-- `(p div q, p mod q)`. -/
def fdivmod (p q : FP) : FP × FP := fdivAux q (p.length + 1) [] p

def fxgcdAux : ℕ → FP → FP → FP → FP → FP → FP → FP × FP × FP
  | 0, r0, s0, t0, _, _, _ => (r0, s0, t0)
  | n + 1, r0, s0, t0, r1, s1, t1 =>
    if fzero r1 then (r0, s0, t0)
    else
      let qr := fdivmod r0 r1
      fxgcdAux n r1 s1 t1 qr.2 (fsub s0 (fmul qr.1 s1)) (fsub t0 (fmul qr.1 t1))

/-- `(g, s, t)` with `s a + t b = g`, a gcd of `a` and `b`. -/
def fxgcd (a b : FP) : FP × FP × FP := fxgcdAux (a.length + b.length + 2) a [1] [] b [] [1]

/-- Split off the largest power of `X`. -/
def fstripX : ℕ → FP → ℕ × FP
  | 0, p => (0, ftrim p)
  | n + 1, p =>
    match ftrim p with
    | a :: l => if a = 0 then ((fstripX n l).1 + 1, (fstripX n l).2) else (0, a :: l)
    | [] => (0, [])

/-- The value at `-1`. -/
def fevalm1 : FP → ZMod 7
  | [] => 0
  | a :: l => a - fevalm1 l

/-- Split off the largest power of `X + 1`. -/
def fstripX1 : ℕ → FP → ℕ × FP
  | 0, p => (0, ftrim p)
  | n + 1, p =>
    let p' := ftrim p
    if p' ≠ [] ∧ fevalm1 p' = 0 then
      let r := fstripX1 n (fdivmod p' [1, 1]).1
      (r.1 + 1, r.2)
    else (0, p')

/-- A certificate `(As, g, a, b, gp)` for three polynomials. -/
def mkCert (P₁ P₂ P₃ : FP) : List FP × FP × ℕ × ℕ × FP :=
  let r₁ := fxgcd P₁ P₂
  let r₂ := fxgcd r₁.1 P₃
  let As := [fmul r₂.2.1 r₁.2.1, fmul r₂.2.1 r₁.2.2, r₂.2.2]
  let sa := fstripX (r₂.1.length + 1) r₂.1
  let sb := fstripX1 (sa.2.length + 1) sa.2
  (As, r₂.1, sa.1, sb.1, sb.2)

/-- Compute a certificate for the first three polynomials of `Ps` and check it against `Ps`. -/
def checkPs (Ps : List FP) (n : ℕ) : Bool :=
  let c := mkCert (Ps.getD 0 []) (Ps.getD 1 []) (Ps.getD 2 [])
  certOK Ps c.1 c.2.1 c.2.2.2.2 c.2.2.1 c.2.2.2.1 n

theorem natDegree_le_of_checkPs {μ : (ZMod 7)[X]} {Ps : List FP} {n : ℕ}
    (hc : checkPs Ps n = true) (hP : ∀ P ∈ Ps, μ ∣ toPoly P)
    (hX : IsCoprime μ X) (hX1 : IsCoprime μ (X + 1)) : μ.natDegree ≤ n := by
  unfold checkPs at hc
  exact natDegree_le_of_certOK hc hP hX hX1

end FPoly

end NahmDR
