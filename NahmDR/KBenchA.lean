import NahmDR.CalcCheck

/-!
# Kernel benchmarks, part A (not part of the proof)

Palomar accepts only the three standard axioms, so `native_decide` is excluded and every
computation must be checked by Lean's kernel (`decide +kernel`). These checks measure what the
kernel can do; `set_option profiler true` prints the time of each declaration.

1. big-number arithmetic (the kernel uses GMP for `Nat`): one product of a million-bit and a
   950 000-bit number, and 1000 squarings modulo a 200 000-bit number;
2. the calculator at the rational datum of `lam_one_check₁` for `J = 1` (`Ψ₁ = 1496/25`);
3. the calculator for family T, `Ψ₁` (70 terms, six variables).
-/

set_option profiler true

namespace NahmDR

namespace Calc

open QPoly

theorem kbig : ((2 ^ 1000000 + 1) * (3 ^ 600000 + 5)) % 1000000007 = 775351463 := by
  decide +kernel

def sqLoop (M : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | n + 1, a => sqLoop M n (a * a % M + 1)

theorem kloop : sqLoop (2 ^ 200000 + 3 ^ 1000) 1000 7 % 1000000007 = 444359969 := by
  decide +kernel

theorem kpsi_point_one :
    get (PsiL 2 (const 2 2) (const 2 1) (const 2 1) (const 2 (1 / 3)) (const 2 (-1 / 5))
      (const 2 1) (const 2 2) 1) 1 = [([0, 0], (1496 / 25 : ℚ))] := by
  decide +kernel

theorem kpsiT_one : sub (get (psiT 1) 1) psiT1 = [] := by
  decide +kernel

end Calc

end NahmDR
