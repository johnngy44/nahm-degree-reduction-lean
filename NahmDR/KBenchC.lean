import NahmDR.Calc

/-!
# Kernel benchmark, part C (not part of the proof)

The calculator at the rational datum of `lam_one_check₁` for `J = 3`, checked by the kernel.
See `KBenchA.lean`.
-/

set_option profiler true

namespace NahmDR

namespace Calc

open QPoly

theorem kpsi_point_3 :
    get (PsiL 2 (const 2 2) (const 2 1) (const 2 1) (const 2 (1 / 3)) (const 2 (-1 / 5))
      (const 2 1) (const 2 2) 3) 3 = [([0, 0], (-194658304 / 50625 : ℚ))] := by
  decide +kernel

end Calc

end NahmDR
