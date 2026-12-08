import NahmDR.Flat24Data
import NahmDR.Con24CBase

/-!
# The flat fibres: the first-order census over `k₇`

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868), Lemma 15.14 and
Proposition 15.16, the residue-field part. The census `flatOK` (`Flat24Defs.lean`) computes, from
the two-variable literals, the polynomials `νⱼ`, `λⱼ⁽ⁱ⁾ ∈ 𝔽₇[h]` with dual numbers. This file
relates them to the first-order coefficients of two line polynomials over `k₇`:

* `toD P = (P₀, P₁)` (the value and the first-order coefficient of `P ∈ R[X]`) turns the evaluation
  of a nested literal along a line `x + x′ s` into the dual-number evaluation (`toD_evN2`), and the
  first-order part is linear in the directions (`evMidD_snd`);
* `litP2 base ξ ḡ M` is the literal along the `δ`-line `δ = ḡ + s` (the data at the base point):
  its first-order coefficient is `∂_δ H̄(ξ, ḡ)`, which is `ν` (type `A`, `ḡ = ξ`), resp. `ξ⁻ᴷ ν`
  (type `B`, `ξ ḡ = (ξ + 1)²`) (`nu_A`, `nu_B`);
* `litP1 base ξ ḡ ε M` is the literal along the data line `base + s ε` (`δ = ḡ` fixed): its
  first-order coefficient is `Σ εᵢ λ⁽ⁱ⁾` (resp. `ξ⁻ᴷ Σ εᵢ λ⁽ⁱ⁾`) (`lam_A`, `lam_B`);
* `fib_root`: if `ξ ≠ 0, −1` and `z ∂ν + ∂λ = 0` for the four literals, then `ξ` is a root of the
  census polynomial `gpF` (of degree at most `2`, `gpF_card`); `fib_nu`: the `ν`-parts do not all
  vanish at `ξ`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

open Polynomial NahmDR.Res22 NahmDR.FPoly

namespace NahmDR.Con24

namespace Flat

/-! ## First-order parts of polynomials -/

section Dual

variable {R : Type*} [CommRing R]

/-- The value and the first-order coefficient. -/
def toD (P : R[X]) : R × R := (P.coeff 0, P.coeff 1)

/-- The line `x + x′ s`. -/
def lin (x : R × R) : R[X] := C x.1 + C x.2 * X

theorem coeffOne_mul (P Q : R[X]) :
    (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

theorem toD_mul (P Q : R[X]) : toD (P * Q) = dmul (toD P) (toD Q) := by
  show ((P * Q).coeff 0, (P * Q).coeff 1) =
    (P.coeff 0 * Q.coeff 0, P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0)
  rw [mul_coeff_zero, coeffOne_mul]

theorem toD_add (P Q : R[X]) : toD (P + Q) = dadd (toD P) (toD Q) := by
  show ((P + Q).coeff 0, (P + Q).coeff 1) = (P.coeff 0 + Q.coeff 0, P.coeff 1 + Q.coeff 1)
  rw [coeff_add, coeff_add]

theorem toD_one : toD (1 : R[X]) = (1, 0) := by
  simp [toD, coeff_one]

theorem toD_pow (P : R[X]) : ∀ n : ℕ, toD (P ^ n) = dpow (toD P) n
  | 0 => by
    rw [pow_zero, toD_one]
    rfl
  | n + 1 => by
    show toD (P ^ (n + 1)) = dmul (dpow (toD P) n) (toD P)
    rw [pow_succ, toD_mul, toD_pow P n]

theorem toD_C (a : R) : toD (C a) = (a, 0) := by
  simp [toD, coeff_C]

theorem toD_natCast (n : ℕ) : toD (n : R[X]) = ((n : R), 0) := by
  rw [← map_natCast C n, toD_C]

theorem toD_lin (x : R × R) : toD (lin x) = x := by
  refine Prod.ext ?_ ?_ <;> simp [toD, lin, coeff_C, coeff_C_mul, coeff_X]

theorem toD_evIn (a b g : R × R) :
    ∀ l : NIn, toD (evIn (lin a) (lin b) (lin g) l) = evInD a b g l
  | [] => by simp [evIn, evInD, toD]
  | t :: l => by
    simp only [evIn, evInD, toD_add, toD_mul, toD_natCast, toD_pow, toD_lin, toD_evIn a b g l]

theorem toD_evMid (a b g u v r : R × R) :
    ∀ l : NMid, toD (evMid (lin a) (lin b) (lin g) (lin u) (lin v) (lin r) l) =
      evMidD a b g u v r l
  | [] => by simp [evMid, evMidD, toD]
  | t :: l => by
    simp only [evMid, evMidD, toD_add, toD_mul, toD_pow, toD_lin, toD_evIn,
      toD_evMid a b g u v r l]

/-- Horner's rule in `h`, with first-order inputs. -/
def evND (h a b g u v r : R × R) : Nest → R × R
  | [] => (0, 0)
  | row :: N => dadd (evMidD a b g u v r row) (dmul h (evND h a b g u v r N))

/-- Horner's rule in `δ`, with first-order inputs. -/
def evN2D (h d a b g u v r : R × R) : Nest2 → R × R
  | [] => (0, 0)
  | N :: M => dadd (evND h a b g u v r N) (dmul d (evN2D h d a b g u v r M))

theorem toD_evN (h a b g u v r : R × R) :
    ∀ N : Nest, toD (evN (lin h) (lin a) (lin b) (lin g) (lin u) (lin v) (lin r) N) =
      evND h a b g u v r N
  | [] => by simp [evN, evND, toD]
  | row :: N => by
    simp only [evN, evND, toD_add, toD_mul, toD_lin, toD_evMid, toD_evN h a b g u v r N]

theorem toD_evN2 (h d a b g u v r : R × R) :
    ∀ M : Nest2, toD (evN2 (lin h) (lin d) (lin a) (lin b) (lin g) (lin u) (lin v) (lin r) M) =
      evN2D h d a b g u v r M
  | [] => by simp [evN2, evN2D, toD]
  | N :: M => by
    simp only [evN2, evN2D, toD_add, toD_mul, toD_lin, toD_evN, toD_evN2 h d a b g u v r M]

/-! ### The components -/

theorem dpow_fst (x : R × R) : ∀ n : ℕ, (dpow x n).1 = x.1 ^ n
  | 0 => by
    rw [pow_zero]
    rfl
  | n + 1 => by
    show (dpow x n).1 * x.1 = x.1 ^ (n + 1)
    rw [dpow_fst x n, pow_succ]

theorem dpow_snd (x : R × R) : ∀ n : ℕ, (dpow x n).2 = (n : R) * x.1 ^ (n - 1) * x.2
  | 0 => by
    show (0 : R) = ((0 : ℕ) : R) * x.1 ^ (0 - 1) * x.2
    simp
  | n + 1 => by
    show (dpow x n).1 * x.2 + (dpow x n).2 * x.1 = ((n + 1 : ℕ) : R) * x.1 ^ (n + 1 - 1) * x.2
    rw [dpow_fst, dpow_snd x n, Nat.add_sub_cancel]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

theorem evInD_fst (a b g : R × R) : ∀ l : NIn, (evInD a b g l).1 = evIn a.1 b.1 g.1 l
  | [] => rfl
  | t :: l => by
    show (t.2.2.2.val : R) * ((dpow a t.1).1 * ((dpow b t.2.1).1 * (dpow g t.2.2.1).1)) +
      (evInD a b g l).1 = (t.2.2.2.val : R) * (a.1 ^ t.1 * (b.1 ^ t.2.1 * g.1 ^ t.2.2.1)) +
        evIn a.1 b.1 g.1 l
    rw [dpow_fst, dpow_fst, dpow_fst, evInD_fst a b g l]

theorem evMidD_fst (a b g u v r : R × R) :
    ∀ l : NMid, (evMidD a b g u v r l).1 = evMid a.1 b.1 g.1 u.1 v.1 r.1 l
  | [] => rfl
  | t :: l => by
    show (dpow u t.1).1 * ((dpow v t.2.1).1 * (dpow r t.2.2.1).1) * (evInD a b g t.2.2.2).1 +
      (evMidD a b g u v r l).1 = u.1 ^ t.1 * (v.1 ^ t.2.1 * r.1 ^ t.2.2.1) *
        evIn a.1 b.1 g.1 t.2.2.2 + evMid a.1 b.1 g.1 u.1 v.1 r.1 l
    rw [dpow_fst, dpow_fst, dpow_fst, evInD_fst, evMidD_fst a b g u v r l]

/-- **Linearity of the first-order part** (inner part). -/
theorem evInD_snd (a0 a1 b0 b1 g0 g1 : R) : ∀ l : NIn,
    (evInD (a0, a1) (b0, b1) (g0, g1) l).2 =
      a1 * (evInD (a0, 1) (b0, 0) (g0, 0) l).2 + b1 * (evInD (a0, 0) (b0, 1) (g0, 0) l).2 +
        g1 * (evInD (a0, 0) (b0, 0) (g0, 1) l).2
  | [] => by
    show (0 : R) = a1 * 0 + b1 * 0 + g1 * 0
    ring
  | t :: l => by
    have key : ∀ x y z : R × R, (evInD x y z (t :: l)).2 =
        (t.2.2.2.val : R) * ((dpow x t.1).1 * ((dpow y t.2.1).1 * (dpow z t.2.2.1).2 +
          (dpow y t.2.1).2 * (dpow z t.2.2.1).1) +
          (dpow x t.1).2 * ((dpow y t.2.1).1 * (dpow z t.2.2.1).1)) + (evInD x y z l).2 := by
      intro x y z
      show (t.2.2.2.val : R) * ((dpow x t.1).1 * ((dpow y t.2.1).1 * (dpow z t.2.2.1).2 +
          (dpow y t.2.1).2 * (dpow z t.2.2.1).1) +
          (dpow x t.1).2 * ((dpow y t.2.1).1 * (dpow z t.2.2.1).1)) + 0 *
          ((dpow x t.1).1 * ((dpow y t.2.1).1 * (dpow z t.2.2.1).1)) + (evInD x y z l).2 = _
      ring
    rw [key, key, key, key, evInD_snd a0 a1 b0 b1 g0 g1 l]
    simp only [dpow_fst, dpow_snd]
    ring

/-- **Linearity of the first-order part** (rows). -/
theorem evMidD_snd (a0 a1 b0 b1 g0 g1 B0 B1 C0 C1 r0 r1 : R) : ∀ l : NMid,
    (evMidD (a0, a1) (b0, b1) (g0, g1) (B0, B1) (C0, C1) (r0, r1) l).2 =
      a1 * (evMidD (a0, 1) (b0, 0) (g0, 0) (B0, 0) (C0, 0) (r0, 0) l).2 +
      b1 * (evMidD (a0, 0) (b0, 1) (g0, 0) (B0, 0) (C0, 0) (r0, 0) l).2 +
      g1 * (evMidD (a0, 0) (b0, 0) (g0, 1) (B0, 0) (C0, 0) (r0, 0) l).2 +
      B1 * (evMidD (a0, 0) (b0, 0) (g0, 0) (B0, 1) (C0, 0) (r0, 0) l).2 +
      C1 * (evMidD (a0, 0) (b0, 0) (g0, 0) (B0, 0) (C0, 1) (r0, 0) l).2 +
      r1 * (evMidD (a0, 0) (b0, 0) (g0, 0) (B0, 0) (C0, 0) (r0, 1) l).2
  | [] => by
    show (0 : R) = a1 * 0 + b1 * 0 + g1 * 0 + B1 * 0 + C1 * 0 + r1 * 0
    ring
  | t :: l => by
    have key : ∀ x y z u v w : R × R, (evMidD x y z u v w (t :: l)).2 =
        ((dpow u t.1).1 * ((dpow v t.2.1).1 * (dpow w t.2.2.1).1)) * (evInD x y z t.2.2.2).2 +
          ((dpow u t.1).1 * ((dpow v t.2.1).1 * (dpow w t.2.2.1).2 +
            (dpow v t.2.1).2 * (dpow w t.2.2.1).1) +
            (dpow u t.1).2 * ((dpow v t.2.1).1 * (dpow w t.2.2.1).1)) *
            (evInD x y z t.2.2.2).1 + (evMidD x y z u v w l).2 := by
      intro x y z u v w
      rfl
    rw [key, key, key, key, key, key, key, evMidD_snd a0 a1 b0 b1 g0 g1 B0 B1 C0 C1 r0 r1 l]
    rw [evInD_snd a0 a1 b0 b1 g0 g1, evInD_snd a0 0 b0 0 g0 0]
    simp only [evInD_fst, dpow_fst, dpow_snd]
    ring

end Dual

/-! ### Ring maps -/

section Map

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Both components. -/
def dmap (φ : R →+* S) (x : R × R) : S × S := (φ x.1, φ x.2)

theorem dmap_dmul (φ : R →+* S) (x y : R × R) :
    dmap φ (dmul x y) = dmul (dmap φ x) (dmap φ y) := by
  simp only [dmap, dmul, map_add, map_mul]

theorem dmap_dadd (φ : R →+* S) (x y : R × R) :
    dmap φ (dadd x y) = dadd (dmap φ x) (dmap φ y) := by
  simp only [dmap, dadd, map_add]

theorem dmap_dpow (φ : R →+* S) (x : R × R) : ∀ n : ℕ, dmap φ (dpow x n) = dpow (dmap φ x) n
  | 0 => by
    show (φ 1, φ 0) = ((1 : S), (0 : S))
    rw [map_one, map_zero]
  | n + 1 => by
    show dmap φ (dmul (dpow x n) x) = dmul (dpow (dmap φ x) n) (dmap φ x)
    rw [dmap_dmul, dmap_dpow φ x n]

theorem dmap_evInD (φ : R →+* S) (a b g : R × R) :
    ∀ l : NIn, dmap φ (evInD a b g l) = evInD (dmap φ a) (dmap φ b) (dmap φ g) l
  | [] => by
    show (φ 0, φ 0) = ((0 : S), (0 : S))
    rw [map_zero]
  | t :: l => by
    have hc : dmap φ ((t.2.2.2.val : R), (0 : R)) = ((t.2.2.2.val : S), (0 : S)) := by
      simp only [dmap, map_natCast, map_zero]
    simp only [evInD, dmap_dadd, dmap_dmul, dmap_dpow, dmap_evInD φ a b g l]
    rw [hc]

theorem dmap_evMidD (φ : R →+* S) (a b g u v r : R × R) :
    ∀ l : NMid, dmap φ (evMidD a b g u v r l) =
      evMidD (dmap φ a) (dmap φ b) (dmap φ g) (dmap φ u) (dmap φ v) (dmap φ r) l
  | [] => by
    show (φ 0, φ 0) = ((0 : S), (0 : S))
    rw [map_zero]
  | t :: l => by
    simp only [evMidD, dmap_dadd, dmap_dmul, dmap_dpow, dmap_evInD, dmap_evMidD φ a b g u v r l]

end Map

/-! ## Horner sums over `k₇` -/

section Horner

variable {R : Type*} [CommRing R]

/-- Horner's rule over the rows, for a row function `f`. -/
def hornR (ξ : R) (f : NMid → R) : Nest → R
  | [] => 0
  | row :: N => f row + ξ * hornR ξ f N

/-- Horner's rule over the `δ`-levels. -/
def hornR2 (ξ gg : R) (f : NMid → R) : Nest2 → R
  | [] => 0
  | N :: M => hornR ξ f N + gg * hornR2 ξ gg f M

/-- The `δ`-derivative of `hornR2`. -/
def dH (ξ gg : R) (f : NMid → R) : Nest2 → R
  | [] => 0
  | N :: M => hornR2 ξ gg f M + gg * dH ξ gg f M

theorem hornR_zero (ξ : R) {f : NMid → R} (hf : ∀ row, f row = 0) : ∀ N : Nest, hornR ξ f N = 0
  | [] => rfl
  | row :: N => by
    show f row + ξ * hornR ξ f N = 0
    rw [hf row, hornR_zero ξ hf N, mul_zero, add_zero]

theorem hornR_add (ξ : R) (f f' : NMid → R) :
    ∀ N : Nest, hornR ξ (fun row => f row + f' row) N = hornR ξ f N + hornR ξ f' N
  | [] => by
    show (0 : R) = 0 + 0
    rw [add_zero]
  | row :: N => by
    show f row + f' row + ξ * hornR ξ (fun row => f row + f' row) N =
      f row + ξ * hornR ξ f N + (f' row + ξ * hornR ξ f' N)
    rw [hornR_add ξ f f' N]
    ring

theorem hornR_smul (ξ a : R) (f : NMid → R) :
    ∀ N : Nest, hornR ξ (fun row => a * f row) N = a * hornR ξ f N
  | [] => by
    show (0 : R) = a * 0
    rw [mul_zero]
  | row :: N => by
    show a * f row + ξ * hornR ξ (fun row => a * f row) N = a * (f row + ξ * hornR ξ f N)
    rw [hornR_smul ξ a f N]
    ring

theorem hornR2_add (ξ gg : R) (f f' : NMid → R) :
    ∀ M : Nest2, hornR2 ξ gg (fun row => f row + f' row) M = hornR2 ξ gg f M + hornR2 ξ gg f' M
  | [] => by
    show (0 : R) = 0 + 0
    rw [add_zero]
  | N :: M => by
    show hornR ξ (fun row => f row + f' row) N + gg * hornR2 ξ gg (fun row => f row + f' row) M =
      hornR ξ f N + gg * hornR2 ξ gg f M + (hornR ξ f' N + gg * hornR2 ξ gg f' M)
    rw [hornR_add, hornR2_add ξ gg f f' M]
    ring

theorem hornR2_smul (ξ gg a : R) (f : NMid → R) :
    ∀ M : Nest2, hornR2 ξ gg (fun row => a * f row) M = a * hornR2 ξ gg f M
  | [] => by
    show (0 : R) = a * 0
    rw [mul_zero]
  | N :: M => by
    show hornR ξ (fun row => a * f row) N + gg * hornR2 ξ gg (fun row => a * f row) M =
      a * (hornR ξ f N + gg * hornR2 ξ gg f M)
    rw [hornR_smul, hornR2_smul ξ gg a f M]
    ring

theorem hornR2_congr (ξ gg : R) {f f' : NMid → R} (h : ∀ row, f row = f' row) (M : Nest2) :
    hornR2 ξ gg f M = hornR2 ξ gg f' M := by
  have e : f = f' := funext h
  rw [e]

/-- Constant `h` and `δ`. -/
theorem evND_c (ξ : R) (a b g u v r : R × R) : ∀ N : Nest,
    evND (ξ, 0) a b g u v r N = (hornR ξ (fun row => (evMidD a b g u v r row).1) N,
      hornR ξ (fun row => (evMidD a b g u v r row).2) N)
  | [] => rfl
  | row :: N => by
    show dadd (evMidD a b g u v r row) (dmul (ξ, 0) (evND (ξ, 0) a b g u v r N)) = _
    rw [evND_c ξ a b g u v r N]
    refine Prod.ext ?_ ?_
    · show (evMidD a b g u v r row).1 + ξ * hornR ξ (fun row => (evMidD a b g u v r row).1) N =
        (evMidD a b g u v r row).1 + ξ * hornR ξ (fun row => (evMidD a b g u v r row).1) N
      rfl
    · show (evMidD a b g u v r row).2 + (ξ * hornR ξ (fun row => (evMidD a b g u v r row).2) N +
          0 * hornR ξ (fun row => (evMidD a b g u v r row).1) N) =
        (evMidD a b g u v r row).2 + ξ * hornR ξ (fun row => (evMidD a b g u v r row).2) N
      ring

theorem evN2D_c (ξ gg : R) (a b g u v r : R × R) : ∀ M : Nest2,
    evN2D (ξ, 0) (gg, 0) a b g u v r M =
      (hornR2 ξ gg (fun row => (evMidD a b g u v r row).1) M,
        hornR2 ξ gg (fun row => (evMidD a b g u v r row).2) M)
  | [] => rfl
  | N :: M => by
    show dadd (evND (ξ, 0) a b g u v r N) (dmul (gg, 0) (evN2D (ξ, 0) (gg, 0) a b g u v r M)) = _
    rw [evN2D_c ξ gg a b g u v r M, evND_c]
    refine Prod.ext ?_ ?_
    · show hornR ξ (fun row => (evMidD a b g u v r row).1) N +
          gg * hornR2 ξ gg (fun row => (evMidD a b g u v r row).1) M =
        hornR ξ (fun row => (evMidD a b g u v r row).1) N +
          gg * hornR2 ξ gg (fun row => (evMidD a b g u v r row).1) M
      rfl
    · show hornR ξ (fun row => (evMidD a b g u v r row).2) N +
          (gg * hornR2 ξ gg (fun row => (evMidD a b g u v r row).2) M +
            0 * hornR2 ξ gg (fun row => (evMidD a b g u v r row).1) M) =
        hornR ξ (fun row => (evMidD a b g u v r row).2) N +
          gg * hornR2 ξ gg (fun row => (evMidD a b g u v r row).2) M
      ring

/-- Constant `h`, `δ = ḡ + s`, constant data. -/
theorem evN2D_d (ξ gg : R) (a b g u v r : R × R) (h0 : ∀ row, (evMidD a b g u v r row).2 = 0) :
    ∀ M : Nest2, evN2D (ξ, 0) (gg, 1) a b g u v r M =
      (hornR2 ξ gg (fun row => (evMidD a b g u v r row).1) M,
        dH ξ gg (fun row => (evMidD a b g u v r row).1) M)
  | [] => rfl
  | N :: M => by
    show dadd (evND (ξ, 0) a b g u v r N) (dmul (gg, 1) (evN2D (ξ, 0) (gg, 1) a b g u v r M)) = _
    rw [evN2D_d ξ gg a b g u v r h0 M, evND_c]
    have hz : hornR ξ (fun row => (evMidD a b g u v r row).2) N = 0 := hornR_zero ξ h0 N
    refine Prod.ext ?_ ?_
    · show hornR ξ (fun row => (evMidD a b g u v r row).1) N +
          gg * hornR2 ξ gg (fun row => (evMidD a b g u v r row).1) M =
        hornR ξ (fun row => (evMidD a b g u v r row).1) N +
          gg * hornR2 ξ gg (fun row => (evMidD a b g u v r row).1) M
      rfl
    · show hornR ξ (fun row => (evMidD a b g u v r row).2) N +
          (gg * dH ξ gg (fun row => (evMidD a b g u v r row).1) M +
            1 * hornR2 ξ gg (fun row => (evMidD a b g u v r row).1) M) =
        hornR2 ξ gg (fun row => (evMidD a b g u v r row).1) M +
          gg * dH ξ gg (fun row => (evMidD a b g u v r row).1) M
      rw [hz]
      ring

end Horner

/-! ## The census polynomials over `k₇` -/

theorem evf_smul (ξ : k7) (c : ZMod 7) (p : FP) :
    (toPoly (fsmul c p)).eval₂ φ7 ξ = φ7 c * (toPoly p).eval₂ φ7 ξ := by
  rw [toPoly_fsmul, eval₂_mul, eval₂_C]

theorem evf_X (ξ : k7) : (toPoly [0, 1]).eval₂ φ7 ξ = ξ := by
  rw [toPoly_X, eval₂_X]

theorem evf_X1 (ξ : k7) : (toPoly [1, 1]).eval₂ φ7 ξ = ξ + 1 := by
  rw [toPoly_X_add_one, eval₂_add, eval₂_X, eval₂_one]

theorem evf_nil (ξ : k7) : (toPoly []).eval₂ φ7 ξ = 0 := by
  rw [toPoly_nil, eval₂_zero]

theorem ev_map_rows (ξ : k7) (f : NMid → ZMod 7) :
    ∀ N : Nest, (toPoly (N.map f)).eval₂ φ7 ξ = hornR ξ (fun row => φ7 (f row)) N
  | [] => by
    show (toPoly []).eval₂ φ7 ξ = 0
    exact evf_nil ξ
  | row :: N => by
    rw [List.map_cons, toPoly_cons, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, ev_map_rows ξ f N]
    rfl

/-- The values of the rows. -/
theorem ev_rowsV (ξ : k7) (base : List (ZMod 7)) (N : Nest) :
    (toPoly (rowsV base N)).eval₂ φ7 ξ = hornR ξ (fun row => φ7 (rowD base 6 row).1) N := by
  rw [rowsV, ev_map_rows]

/-- The first-order parts of the rows. -/
theorem ev_rowsD (ξ : k7) (base : List (ZMod 7)) (i : ℕ) (N : Nest) :
    (toPoly (rowsD base i N)).eval₂ φ7 ξ = hornR ξ (fun row => φ7 (rowD base i row).2) N := by
  rw [rowsD, ev_map_rows]

/-- **`ν` of type `A`**: value and `δ`-derivative at `δ = h`. -/
theorem ev_nuA (ξ : k7) (base : List (ZMod 7)) : ∀ M : Nest2,
    (toPoly (nuA base M).1).eval₂ φ7 ξ = hornR2 ξ ξ (fun row => φ7 (rowD base 6 row).1) M ∧
      (toPoly (nuA base M).2).eval₂ φ7 ξ = dH ξ ξ (fun row => φ7 (rowD base 6 row).1) M
  | [] => by
    refine ⟨?_, ?_⟩
    · show (toPoly []).eval₂ φ7 ξ = 0
      exact evf_nil ξ
    · show (toPoly []).eval₂ φ7 ξ = 0
      exact evf_nil ξ
  | N :: M => by
    obtain ⟨ih1, ih2⟩ := ev_nuA ξ base M
    refine ⟨?_, ?_⟩
    · show (toPoly (fadd (rowsV base N) (fmul [0, 1] (nuA base M).1))).eval₂ φ7 ξ =
        hornR ξ (fun row => φ7 (rowD base 6 row).1) N +
          ξ * hornR2 ξ ξ (fun row => φ7 (rowD base 6 row).1) M
      rw [ev_fadd, ev_fmul, evf_X, ih1, ev_rowsV]
    · show (toPoly (fadd (nuA base M).1 (fmul [0, 1] (nuA base M).2))).eval₂ φ7 ξ =
        hornR2 ξ ξ (fun row => φ7 (rowD base 6 row).1) M +
          ξ * dH ξ ξ (fun row => φ7 (rowD base 6 row).1) M
      rw [ev_fadd, ev_fmul, evf_X, ih1, ih2]

/-- One step of `nuB`. -/
theorem nuB_cons (base : List (ZMod 7)) (K : ℕ) (N : Nest) (M : Nest2) :
    nuB base (K + 1) (N :: M) =
      (fadd (fmul (fpow [0, 1] (K + 1)) (rowsV base N)) (fmul (fpow [1, 1] 2) (nuB base K M).1),
        fadd (fmul [0, 1] (nuB base K M).1) (fmul (fpow [1, 1] 2) (nuB base K M).2)) := by
  rw [nuB, Nat.add_sub_cancel]

/-- **`ν` of type `B`**: `hᴷ` times value and `δ`-derivative at `δ = ḡ`, `ξ ḡ = (ξ + 1)²`. -/
theorem ev_nuB (ξ gg : k7) (hg : ξ * gg = (ξ + 1) ^ 2) (base : List (ZMod 7)) (M : Nest2) :
    ∀ K : ℕ, M.length ≤ K + 1 →
      (toPoly (nuB base K M).1).eval₂ φ7 ξ =
          ξ ^ K * hornR2 ξ gg (fun row => φ7 (rowD base 6 row).1) M ∧
        (toPoly (nuB base K M).2).eval₂ φ7 ξ =
          ξ ^ K * dH ξ gg (fun row => φ7 (rowD base 6 row).1) M := by
  induction M with
  | nil =>
    intro K _
    refine ⟨?_, ?_⟩
    · show (toPoly []).eval₂ φ7 ξ = ξ ^ K * 0
      rw [evf_nil, mul_zero]
    · show (toPoly []).eval₂ φ7 ξ = ξ ^ K * 0
      rw [evf_nil, mul_zero]
  | cons N M ih =>
    intro K hl
    cases K with
    | zero =>
      cases M with
      | nil =>
        refine ⟨?_, ?_⟩
        · show (toPoly (fadd (fmul (fpow [0, 1] 0) (rowsV base N))
              (fmul (fpow [1, 1] 2) []))).eval₂ φ7 ξ =
            ξ ^ 0 * (hornR ξ (fun row => φ7 (rowD base 6 row).1) N + gg * 0)
          rw [ev_fadd, ev_fmul, ev_fmul, ev_fpow, ev_fpow, evf_X, evf_X1, ev_rowsV, evf_nil]
          ring
        · show (toPoly (fadd (fmul [0, 1] []) (fmul (fpow [1, 1] 2) []))).eval₂ φ7 ξ =
            ξ ^ 0 * (0 + gg * 0)
          rw [ev_fadd, ev_fmul, ev_fmul, ev_fpow, evf_X, evf_X1, evf_nil]
          ring
      | cons N' M' =>
        simp only [List.length_cons] at hl
        omega
    | succ K =>
      have hl' : M.length ≤ K + 1 := by
        simp only [List.length_cons] at hl
        omega
      obtain ⟨ih1, ih2⟩ := ih K hl'
      have e1 : hornR2 ξ gg (fun row => φ7 (rowD base 6 row).1) (N :: M) =
          hornR ξ (fun row => φ7 (rowD base 6 row).1) N +
            gg * hornR2 ξ gg (fun row => φ7 (rowD base 6 row).1) M := rfl
      have e2 : dH ξ gg (fun row => φ7 (rowD base 6 row).1) (N :: M) =
          hornR2 ξ gg (fun row => φ7 (rowD base 6 row).1) M +
            gg * dH ξ gg (fun row => φ7 (rowD base 6 row).1) M := rfl
      rw [nuB_cons, e1, e2]
      refine ⟨?_, ?_⟩
      · rw [ev_fadd, ev_fmul, ev_fmul, ev_fpow, ev_fpow, evf_X, evf_X1, ev_rowsV, ih1, ← hg]
        ring
      · rw [ev_fadd, ev_fmul, ev_fmul, ev_fpow, evf_X, evf_X1, ih1, ih2, ← hg]
        ring

/-- **`λ⁽ⁱ⁾` of type `A`.** -/
theorem ev_lamA (ξ : k7) (base : List (ZMod 7)) (i : ℕ) : ∀ M : Nest2,
    (toPoly (lamA base i M)).eval₂ φ7 ξ = hornR2 ξ ξ (fun row => φ7 (rowD base i row).2) M
  | [] => by
    show (toPoly []).eval₂ φ7 ξ = 0
    exact evf_nil ξ
  | N :: M => by
    show (toPoly (fadd (rowsD base i N) (fmul [0, 1] (lamA base i M)))).eval₂ φ7 ξ = _
    rw [ev_fadd, ev_fmul, evf_X, ev_lamA ξ base i M, ev_rowsD]
    rfl

/-- **`λ⁽ⁱ⁾` of type `B`.** -/
theorem ev_lamB (ξ gg : k7) (hg : ξ * gg = (ξ + 1) ^ 2) (base : List (ZMod 7)) (i : ℕ) :
    ∀ (M : Nest2) (K : ℕ), M.length ≤ K + 1 →
      (toPoly (lamB base i K M)).eval₂ φ7 ξ =
        ξ ^ K * hornR2 ξ gg (fun row => φ7 (rowD base i row).2) M
  | [], K, _ => by
    show (toPoly []).eval₂ φ7 ξ = ξ ^ K * 0
    rw [evf_nil, mul_zero]
  | N :: M, 0, hl => by
    cases M with
    | nil =>
      show (toPoly (fadd (fmul (fpow [0, 1] 0) (rowsD base i N)) (fmul (fpow [1, 1] 2) []))).eval₂
        φ7 ξ = ξ ^ 0 * (hornR ξ (fun row => φ7 (rowD base i row).2) N + gg * 0)
      rw [ev_fadd, ev_fmul, ev_fmul, ev_fpow, ev_fpow, evf_X, evf_X1, ev_rowsD, evf_nil]
      ring
    | cons N' M' =>
      simp only [List.length_cons] at hl
      omega
  | N :: M, K + 1, hl => by
    have hl' : M.length ≤ K + 1 := by
      simp only [List.length_cons] at hl
      omega
    show (toPoly (fadd (fmul (fpow [0, 1] (K + 1)) (rowsD base i N))
        (fmul (fpow [1, 1] 2) (lamB base i K M)))).eval₂ φ7 ξ =
      ξ ^ (K + 1) * (hornR ξ (fun row => φ7 (rowD base i row).2) N +
        gg * hornR2 ξ gg (fun row => φ7 (rowD base i row).2) M)
    rw [ev_fadd, ev_fmul, ev_fmul, ev_fpow, ev_fpow, evf_X, evf_X1, ev_rowsD,
      ev_lamB ξ gg hg base i M K hl', ← hg]
    ring

/-! ## The literals along the two lines -/

/-- The residue of the base point and a first-order part. -/
def kdir (base : List (ZMod 7)) (k : ℕ) (ε : k7) : k7 × k7 := (φ7 (base.getD k 0), ε)

/-- The literal along the data line `base + s ε` (`h = ξ`, `δ = ḡ`; `γ` fixed). -/
def litP1 (base : List (ZMod 7)) (ξ gg ε0 ε1 ε3 ε4 ε5 : k7) (M : Nest2) : k7[X] :=
  evN2 (lin (ξ, 0)) (lin (gg, 0)) (lin (kdir base 0 ε0)) (lin (kdir base 1 ε1))
    (lin (kdir base 2 0)) (lin (kdir base 3 ε3)) (lin (kdir base 4 ε4)) (lin (kdir base 5 ε5)) M

/-- The literal along the `δ`-line `δ = ḡ + s` (`h = ξ`, the data at the base point). -/
def litP2 (base : List (ZMod 7)) (ξ gg : k7) (M : Nest2) : k7[X] :=
  evN2 (lin (ξ, 0)) (lin (gg, 1)) (lin (kdir base 0 0)) (lin (kdir base 1 0))
    (lin (kdir base 2 0)) (lin (kdir base 3 0)) (lin (kdir base 4 0)) (lin (kdir base 5 0)) M

theorem rowD_k (base : List (ZMod 7)) (i : ℕ) (row : NMid) :
    dmap φ7 (rowD base i row) =
      evMidD (φ7 (base.getD 0 0), φ7 (if 0 = i then 1 else 0))
        (φ7 (base.getD 1 0), φ7 (if 1 = i then 1 else 0))
        (φ7 (base.getD 2 0), φ7 (if 2 = i then 1 else 0))
        (φ7 (base.getD 3 0), φ7 (if 3 = i then 1 else 0))
        (φ7 (base.getD 4 0), φ7 (if 4 = i then 1 else 0))
        (φ7 (base.getD 5 0), φ7 (if 5 = i then 1 else 0)) row := by
  rw [rowD, dmap_evMidD]
  rfl

theorem rowD_snd (base : List (ZMod 7)) (i : ℕ) (row : NMid) :
    φ7 (rowD base i row).2 =
      (evMidD (φ7 (base.getD 0 0), φ7 (if 0 = i then 1 else 0))
        (φ7 (base.getD 1 0), φ7 (if 1 = i then 1 else 0))
        (φ7 (base.getD 2 0), φ7 (if 2 = i then 1 else 0))
        (φ7 (base.getD 3 0), φ7 (if 3 = i then 1 else 0))
        (φ7 (base.getD 4 0), φ7 (if 4 = i then 1 else 0))
        (φ7 (base.getD 5 0), φ7 (if 5 = i then 1 else 0)) row).2 := by
  rw [← rowD_k]
  rfl

/-- The value of a row does not depend on the first-order parts. -/
theorem row_fst (base : List (ZMod 7)) (i : ℕ) (x0 x1 x2 x3 x4 x5 : k7) (row : NMid) :
    (evMidD (φ7 (base.getD 0 0), x0) (φ7 (base.getD 1 0), x1) (φ7 (base.getD 2 0), x2)
      (φ7 (base.getD 3 0), x3) (φ7 (base.getD 4 0), x4) (φ7 (base.getD 5 0), x5) row).1 =
      φ7 (rowD base i row).1 := by
  have e : (rowD base i row).1 = evMid (base.getD 0 0) (base.getD 1 0) (base.getD 2 0)
      (base.getD 3 0) (base.getD 4 0) (base.getD 5 0) row := by
    rw [rowD, evMidD_fst]
    rfl
  simp only [evMidD_fst, e, map_evMid]

/-- The first-order part of a row along the data line. -/
theorem row_snd1 (base : List (ZMod 7)) (ε0 ε1 ε3 ε4 ε5 : k7) (row : NMid) :
    (evMidD (φ7 (base.getD 0 0), ε0) (φ7 (base.getD 1 0), ε1) (φ7 (base.getD 2 0), 0)
      (φ7 (base.getD 3 0), ε3) (φ7 (base.getD 4 0), ε4) (φ7 (base.getD 5 0), ε5) row).2 =
      ε0 * φ7 (rowD base 0 row).2 + ε1 * φ7 (rowD base 1 row).2 +
        ε3 * φ7 (rowD base 3 row).2 + ε4 * φ7 (rowD base 4 row).2 +
          ε5 * φ7 (rowD base 5 row).2 := by
  rw [evMidD_snd, rowD_snd base 0, rowD_snd base 1, rowD_snd base 3, rowD_snd base 4,
    rowD_snd base 5]
  simp

/-- The first-order part of a row along the `δ`-line vanishes. -/
theorem row_snd2 (base : List (ZMod 7)) (row : NMid) :
    (evMidD (φ7 (base.getD 0 0), 0) (φ7 (base.getD 1 0), 0) (φ7 (base.getD 2 0), 0)
      (φ7 (base.getD 3 0), 0) (φ7 (base.getD 4 0), 0) (φ7 (base.getD 5 0), 0) row).2 = 0 := by
  rw [evMidD_snd]
  ring

/-- `toD` of the literal along the `δ`-line. -/
theorem toD_litP2 (base : List (ZMod 7)) (ξ gg : k7) (M : Nest2) :
    toD (litP2 base ξ gg M) = (hornR2 ξ gg (fun row => φ7 (rowD base 6 row).1) M,
      dH ξ gg (fun row => φ7 (rowD base 6 row).1) M) := by
  rw [litP2, toD_evN2]
  simp only [kdir]
  rw [evN2D_d ξ gg _ _ _ _ _ _ (row_snd2 base)]
  have e : (fun row => (evMidD (φ7 (base.getD 0 0), (0 : k7)) (φ7 (base.getD 1 0), 0)
      (φ7 (base.getD 2 0), 0) (φ7 (base.getD 3 0), 0) (φ7 (base.getD 4 0), 0)
      (φ7 (base.getD 5 0), 0) row).1) = fun row => φ7 (rowD base 6 row).1 :=
    funext fun row => row_fst base 6 0 0 0 0 0 0 row
  rw [e]

/-- The first-order coefficient of the literal along the data line. -/
theorem toD_litP1 (base : List (ZMod 7)) (ξ gg ε0 ε1 ε3 ε4 ε5 : k7) (M : Nest2) :
    (toD (litP1 base ξ gg ε0 ε1 ε3 ε4 ε5 M)).2 =
      ε0 * hornR2 ξ gg (fun row => φ7 (rowD base 0 row).2) M +
        ε1 * hornR2 ξ gg (fun row => φ7 (rowD base 1 row).2) M +
          ε3 * hornR2 ξ gg (fun row => φ7 (rowD base 3 row).2) M +
            ε4 * hornR2 ξ gg (fun row => φ7 (rowD base 4 row).2) M +
              ε5 * hornR2 ξ gg (fun row => φ7 (rowD base 5 row).2) M := by
  rw [litP1, toD_evN2]
  simp only [kdir]
  rw [evN2D_c]
  show hornR2 ξ gg _ M = _
  rw [hornR2_congr ξ gg (row_snd1 base ε0 ε1 ε3 ε4 ε5) M]
  rw [hornR2_add, hornR2_add, hornR2_add, hornR2_add, hornR2_smul, hornR2_smul, hornR2_smul,
    hornR2_smul, hornR2_smul]

/-! ## The census -/

/-- The direction of the census, on the transverse coordinates of the family. -/
def eOf (f : ℕ) (e0 e1 e3 e4 e5 : ZMod 7) : List (ZMod 7) :=
  if f = 1 ∨ f = 3 then [e0, e1, e3, e5] else [e0, e1, e3, e4, e5]

/-- The census polynomial `gp` of a family, a residue `c̄` and a direction. -/
def gpF (f : ℕ) (c : ZMod 7) (e : List (ZMod 7)) : FP :=
  (mkCertL (pairsP (litH.map (nuOf f (famBase f c)))
    ((litH.map fun M => (famTv f).map fun i => lamOf f (famBase f c) i M).map
      (lamEta (famTv f) e)))).gp

theorem mem_allV : ∀ v : List (ZMod 7), v ∈ allV v.length
  | [] => by simp [allV]
  | x :: v => by
    rw [List.length_cons, allV, List.mem_flatMap]
    refine ⟨x, ?_, ?_⟩
    · revert x
      decide
    · rw [List.mem_map]
      exact ⟨v, mem_allV v, rfl⟩

/-- The six pairs vanish at a solution of the first-order system. -/
theorem pairs_root {nu la : List FP} {ξ z : k7}
    (hsys : ∀ k < 4, z * (toPoly (nu.getD k [])).eval₂ φ7 ξ +
      (toPoly (la.getD k [])).eval₂ φ7 ξ = 0) :
    ∀ P ∈ pairsP nu la, (toPoly P).eval₂ φ7 ξ = 0 := by
  have h0 := hsys 0 (by norm_num)
  have h1 := hsys 1 (by norm_num)
  have h2 := hsys 2 (by norm_num)
  have h3 := hsys 3 (by norm_num)
  intro P hP
  simp only [pairsP, List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ev_fsub, ev_fmul, ev_fmul]
    linear_combination (toPoly (nu.getD 0 [])).eval₂ φ7 ξ * h1 -
      (toPoly (nu.getD 1 [])).eval₂ φ7 ξ * h0
  · rw [ev_fsub, ev_fmul, ev_fmul]
    linear_combination (toPoly (nu.getD 0 [])).eval₂ φ7 ξ * h2 -
      (toPoly (nu.getD 2 [])).eval₂ φ7 ξ * h0
  · rw [ev_fsub, ev_fmul, ev_fmul]
    linear_combination (toPoly (nu.getD 0 [])).eval₂ φ7 ξ * h3 -
      (toPoly (nu.getD 3 [])).eval₂ φ7 ξ * h0
  · rw [ev_fsub, ev_fmul, ev_fmul]
    linear_combination (toPoly (nu.getD 1 [])).eval₂ φ7 ξ * h2 -
      (toPoly (nu.getD 2 [])).eval₂ φ7 ξ * h1
  · rw [ev_fsub, ev_fmul, ev_fmul]
    linear_combination (toPoly (nu.getD 1 [])).eval₂ φ7 ξ * h3 -
      (toPoly (nu.getD 3 [])).eval₂ φ7 ξ * h1
  · rw [ev_fsub, ev_fmul, ev_fmul]
    linear_combination (toPoly (nu.getD 2 [])).eval₂ φ7 ξ * h3 -
      (toPoly (nu.getD 3 [])).eval₂ φ7 ξ * h2

theorem ev_one (ξ : k7) : (toPoly [1]).eval₂ φ7 ξ ≠ 0 := by
  rw [ev_const, map_one]
  exact one_ne_zero

/-- The four literals. -/
theorem litH_eq : litH = [parseN2 sH1, parseN2 sH2, parseN2 sH3, parseN2 sH4] := rfl

/-- **The census root** (generic form). -/
theorem flatFib_root {f : ℕ} {c : ZMod 7} (hfib : flatFib f c = true) {e : List (ZMod 7)}
    (hlen : e.length = (famTv f).length) (hne : ∃ x ∈ e, x ≠ 0) {ξ z : k7} (hξ : ξ ≠ 0)
    (hξ1 : ξ + 1 ≠ 0)
    (hsys : ∀ M ∈ litH, z * (toPoly (nuOf f (famBase f c) M)).eval₂ φ7 ξ +
      (toPoly (lamEta (famTv f) e ((famTv f).map fun i => lamOf f (famBase f c) i M))).eval₂
        φ7 ξ = 0) :
    (toPoly (gpF f c e)).eval₂ φ7 ξ = 0 := by
  simp only [flatFib, Bool.and_eq_true] at hfib
  have hall := List.all_eq_true.mp hfib.2 e (by rw [← hlen]; exact mem_allV e)
  simp only [Bool.or_eq_true] at hall
  rcases hall with h0 | hok
  · exfalso
    obtain ⟨x, hx, hx0⟩ := hne
    exact hx0 (of_decide_eq_true (List.all_eq_true.mp h0 x hx))
  · simp only [etaOK] at hok
    refine cert_root hok ?_ hξ hξ1 (ev_one ξ)
    have q1 := hsys (parseN2 sH1) (by simp [litH_eq])
    have q2 := hsys (parseN2 sH2) (by simp [litH_eq])
    have q3 := hsys (parseN2 sH3) (by simp [litH_eq])
    have q4 := hsys (parseN2 sH4) (by simp [litH_eq])
    refine pairs_root (z := z) fun k hk => ?_
    interval_cases k
    · exact q1
    · exact q2
    · exact q3
    · exact q4

/-- **The `ν`-parts have no common root** `≠ 0, −1`. -/
theorem flatFib_nu {f : ℕ} {c : ZMod 7} (hfib : flatFib f c = true) {ξ : k7} (hξ : ξ ≠ 0)
    (hξ1 : ξ + 1 ≠ 0) : ∃ M ∈ litH, (toPoly (nuOf f (famBase f c) M)).eval₂ φ7 ξ ≠ 0 := by
  simp only [flatFib, Bool.and_eq_true] at hfib
  have hc := hfib.1
  by_contra hall
  push_neg at hall
  have hr := cert_root hc (fun P hP => by
    obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hP
    exact hall M hM) hξ hξ1 (ev_one ξ)
  obtain ⟨hz, hl⟩ := cert_ne hc
  exact const_ne hz hl ξ hr

open Classical in
/-- The roots of `gpF` (at most two). -/
theorem gpF_card {f : ℕ} {c : ZMod 7} (hfib : flatFib f c = true) {e : List (ZMod 7)}
    (hlen : e.length = (famTv f).length) (hne : ∃ x ∈ e, x ≠ 0) :
    ((toPoly (gpF f c e)).map φ7).roots.toFinset.card ≤ 2 ∧ fzero (gpF f c e) = false := by
  simp only [flatFib, Bool.and_eq_true] at hfib
  have hall := List.all_eq_true.mp hfib.2 e (by rw [← hlen]; exact mem_allV e)
  simp only [Bool.or_eq_true] at hall
  rcases hall with h0 | hok
  · exfalso
    obtain ⟨x, hx, hx0⟩ := hne
    exact hx0 (of_decide_eq_true (List.all_eq_true.mp h0 x hx))
  · simp only [etaOK] at hok
    obtain ⟨hz, hl⟩ := cert_ne hok
    refine ⟨?_, hz⟩
    calc ((toPoly (gpF f c e)).map φ7).roots.toFinset.card
        ≤ ((toPoly (gpF f c e)).map φ7).roots.card := Multiset.toFinset_card_le _
      _ ≤ ((toPoly (gpF f c e)).map φ7).natDegree := Polynomial.card_roots' _
      _ ≤ (toPoly (gpF f c e)).natDegree := Polynomial.natDegree_map_le
      _ ≤ (gpF f c e).length - 1 := natDegree_toPoly_le _
      _ ≤ 2 := Nat.sub_le_iff_le_add.mpr hl

open Classical in
/-- A root of `gpF` lies in the root set of its image over `k₇`. -/
theorem mem_roots_gpF {f : ℕ} {c : ZMod 7} (hfib : flatFib f c = true) {e : List (ZMod 7)}
    (hlen : e.length = (famTv f).length) (hne : ∃ x ∈ e, x ≠ 0) {ξ : k7}
    (h0 : (toPoly (gpF f c e)).eval₂ φ7 ξ = 0) :
    ξ ∈ ((toPoly (gpF f c e)).map φ7).roots.toFinset := by
  have hz := (gpF_card hfib hlen hne).2
  have hne' : (toPoly (gpF f c e)).map φ7 ≠ 0 :=
    (Polynomial.map_ne_zero_iff φ7_injective).mpr (toPoly_ne_zero hz)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne', Polynomial.IsRoot.def,
    Polynomial.eval_map]
  exact h0

/-! ## The census in terms of the line literals -/

/-- `ν` from the `δ`-line. -/
theorem nu_line {f : ℕ} (base : List (ZMod 7)) {ξ gg : k7}
    (hgA : famA f = true → gg = ξ) (hgB : famA f = false → ξ * gg = (ξ + 1) ^ 2)
    (M : Nest2) :
    (toPoly (nuOf f base M)).eval₂ φ7 ξ =
      (if famA f then 1 else ξ ^ (M.length - 1)) * (toD (litP2 base ξ gg M)).2 := by
  rw [toD_litP2]
  unfold nuOf
  by_cases hA : famA f = true
  · rw [if_pos hA, if_pos hA, one_mul, hgA hA]
    exact (ev_nuA ξ base M).2
  · have hB : famA f = false := by simpa using hA
    rw [if_neg hA, if_neg hA]
    exact (ev_nuB ξ gg (hgB hB) base M (M.length - 1) (by omega)).2

/-- `λ` from the data line. -/
theorem lam_line {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) (base : List (ZMod 7)) {ξ gg : k7}
    (hgA : famA f = true → gg = ξ) (hgB : famA f = false → ξ * gg = (ξ + 1) ^ 2)
    {e0 e1 e3 e4 e5 : ZMod 7} (he4 : (f = 1 ∨ f = 3) → e4 = 0) (M : Nest2) :
    (toPoly (lamEta (famTv f) (eOf f e0 e1 e3 e4 e5)
      ((famTv f).map fun i => lamOf f base i M))).eval₂ φ7 ξ =
      (if famA f then 1 else ξ ^ (M.length - 1)) *
        (toD (litP1 base ξ gg (φ7 e0) (φ7 e1) (φ7 e3) (φ7 e4) (φ7 e5) M)).2 := by
  rw [toD_litP1]
  have hl : ∀ i, (toPoly (lamOf f base i M)).eval₂ φ7 ξ =
      (if famA f then 1 else ξ ^ (M.length - 1)) *
        hornR2 ξ gg (fun row => φ7 (rowD base i row).2) M := by
    intro i
    unfold lamOf
    by_cases hA : famA f = true
    · rw [if_pos hA, if_pos hA, one_mul, hgA hA]
      exact ev_lamA ξ base i M
    · have hB : famA f = false := by simpa using hA
      rw [if_neg hA, if_neg hA]
      exact ev_lamB ξ gg (hgB hB) base i M (M.length - 1) (by omega)
  rcases hf with rfl | rfl | rfl | rfl
  · have h4 : e4 = 0 := he4 (Or.inl rfl)
    have e : lamEta (famTv 1) (eOf 1 e0 e1 e3 e4 e5) ((famTv 1).map fun i => lamOf 1 base i M) =
        fadd (fsmul e0 (lamOf 1 base 0 M)) (fadd (fsmul e1 (lamOf 1 base 1 M))
          (fadd (fsmul e3 (lamOf 1 base 3 M)) (fadd (fsmul e5 (lamOf 1 base 5 M)) []))) := rfl
    rw [e, ev_fadd, ev_fadd, ev_fadd, ev_fadd, evf_smul, evf_smul, evf_smul, evf_smul, evf_nil,
      hl, hl, hl, hl, h4, map_zero]
    ring
  · have e : lamEta (famTv 2) (eOf 2 e0 e1 e3 e4 e5) ((famTv 2).map fun i => lamOf 2 base i M) =
        fadd (fsmul e0 (lamOf 2 base 0 M)) (fadd (fsmul e1 (lamOf 2 base 1 M))
          (fadd (fsmul e3 (lamOf 2 base 3 M)) (fadd (fsmul e4 (lamOf 2 base 4 M))
            (fadd (fsmul e5 (lamOf 2 base 5 M)) [])))) := rfl
    rw [e, ev_fadd, ev_fadd, ev_fadd, ev_fadd, ev_fadd, evf_smul, evf_smul, evf_smul, evf_smul,
      evf_smul, evf_nil, hl, hl, hl, hl, hl]
    ring
  · have h4 : e4 = 0 := he4 (Or.inr rfl)
    have e : lamEta (famTv 3) (eOf 3 e0 e1 e3 e4 e5) ((famTv 3).map fun i => lamOf 3 base i M) =
        fadd (fsmul e0 (lamOf 3 base 0 M)) (fadd (fsmul e1 (lamOf 3 base 1 M))
          (fadd (fsmul e3 (lamOf 3 base 3 M)) (fadd (fsmul e5 (lamOf 3 base 5 M)) []))) := rfl
    rw [e, ev_fadd, ev_fadd, ev_fadd, ev_fadd, evf_smul, evf_smul, evf_smul, evf_smul, evf_nil,
      hl, hl, hl, hl, h4, map_zero]
    ring
  · have e : lamEta (famTv 4) (eOf 4 e0 e1 e3 e4 e5) ((famTv 4).map fun i => lamOf 4 base i M) =
        fadd (fsmul e0 (lamOf 4 base 0 M)) (fadd (fsmul e1 (lamOf 4 base 1 M))
          (fadd (fsmul e3 (lamOf 4 base 3 M)) (fadd (fsmul e4 (lamOf 4 base 4 M))
            (fadd (fsmul e5 (lamOf 4 base 5 M)) [])))) := rfl
    rw [e, ev_fadd, ev_fadd, ev_fadd, ev_fadd, ev_fadd, evf_smul, evf_smul, evf_smul, evf_smul,
      evf_smul, evf_nil, hl, hl, hl, hl, hl]
    ring

theorem eOf_length {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) (e0 e1 e3 e4 e5 : ZMod 7) :
    (eOf f e0 e1 e3 e4 e5).length = (famTv f).length := by
  rcases hf with rfl | rfl | rfl | rfl <;> rfl

theorem eOf_ne {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {e0 e1 e3 e4 e5 : ZMod 7}
    (he4 : (f = 1 ∨ f = 3) → e4 = 0) (hne : e0 ≠ 0 ∨ e1 ≠ 0 ∨ e3 ≠ 0 ∨ e4 ≠ 0 ∨ e5 ≠ 0) :
    ∃ x ∈ eOf f e0 e1 e3 e4 e5, x ≠ 0 := by
  have h13 : (f = 1 ∨ f = 3) → eOf f e0 e1 e3 e4 e5 = [e0, e1, e3, e5] := fun h => if_pos h
  have h24 : ¬(f = 1 ∨ f = 3) → eOf f e0 e1 e3 e4 e5 = [e0, e1, e3, e4, e5] := fun h => if_neg h
  by_cases h : f = 1 ∨ f = 3
  · rw [h13 h]
    have h4 := he4 h
    rcases hne with h0 | h0 | h0 | h0 | h0
    · exact ⟨e0, by simp, h0⟩
    · exact ⟨e1, by simp, h0⟩
    · exact ⟨e3, by simp, h0⟩
    · exact absurd h4 h0
    · exact ⟨e5, by simp, h0⟩
  · rw [h24 h]
    rcases hne with h0 | h0 | h0 | h0 | h0
    · exact ⟨e0, by simp, h0⟩
    · exact ⟨e1, by simp, h0⟩
    · exact ⟨e3, by simp, h0⟩
    · exact ⟨e4, by simp, h0⟩
    · exact ⟨e5, by simp, h0⟩

/-- **The census at a solution of the first-order system** (Lemma 15.14, Proposition 15.16):
`ξ` is a root of `gpF`. -/
theorem fib_root {f : ℕ} (hf : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) {c : ZMod 7}
    (hfib : flatFib f c = true) {ξ gg z : k7} (hξ : ξ ≠ 0) (hξ1 : ξ + 1 ≠ 0)
    (hgA : famA f = true → gg = ξ) (hgB : famA f = false → ξ * gg = (ξ + 1) ^ 2)
    {e0 e1 e3 e4 e5 : ZMod 7} (he4 : (f = 1 ∨ f = 3) → e4 = 0)
    (hne : e0 ≠ 0 ∨ e1 ≠ 0 ∨ e3 ≠ 0 ∨ e4 ≠ 0 ∨ e5 ≠ 0)
    (hsys : ∀ M ∈ litH, z * (toD (litP2 (famBase f c) ξ gg M)).2 +
      (toD (litP1 (famBase f c) ξ gg (φ7 e0) (φ7 e1) (φ7 e3) (φ7 e4) (φ7 e5) M)).2 = 0) :
    (toPoly (gpF f c (eOf f e0 e1 e3 e4 e5))).eval₂ φ7 ξ = 0 := by
  refine flatFib_root (z := z) hfib (eOf_length hf e0 e1 e3 e4 e5) (eOf_ne hf he4 hne) hξ hξ1
    fun M hM => ?_
  rw [nu_line (famBase f c) hgA hgB M, lam_line hf (famBase f c) hgA hgB he4 M]
  have h := hsys M hM
  linear_combination (if famA f then 1 else ξ ^ (M.length - 1)) * h

/-- **The `ν`-parts of the `δ`-line do not all vanish.** -/
theorem fib_nu {f : ℕ} {c : ZMod 7} (hfib : flatFib f c = true) {ξ gg : k7} (hξ : ξ ≠ 0)
    (hξ1 : ξ + 1 ≠ 0) (hgA : famA f = true → gg = ξ)
    (hgB : famA f = false → ξ * gg = (ξ + 1) ^ 2) :
    ∃ M ∈ litH, (toD (litP2 (famBase f c) ξ gg M)).2 ≠ 0 := by
  obtain ⟨M, hM, hne⟩ := flatFib_nu hfib hξ hξ1
  refine ⟨M, hM, fun h0 => hne ?_⟩
  rw [nu_line (famBase f c) hgA hgB M, h0, mul_zero]

end Flat

end NahmDR.Con24
