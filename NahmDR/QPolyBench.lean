import NahmDR.QPoly

/-!
# Speed benchmark for `QPoly` under compiled evaluation (not part of the proof)

`p = (1 + x/2 + h/3 + B/5 + C/7)^6` has 210 terms. `p²` has 1820 terms (44 100 term products);
`p⁴ = p² · p²` has 20 475 terms (3.3 million term products, about the work of `Ψ₄` of family T).
The kernel ran out of memory on `p²`; these checks use compiled code (`native_decide`).
-/

namespace NahmDR.QPoly

def benchLin : QPoly :=
  add (add (add (add (const 4 1) (smul (1 / 2) (var 4 0))) (smul (1 / 3) (var 4 1)))
    (smul (1 / 5) (var 4 2))) (smul (1 / 7) (var 4 3))

def benchP : QPoly := pow 4 benchLin 6

def benchP2 : QPoly := mul benchP benchP

theorem bench_p2_length : benchP2.length = 1820 := by native_decide

theorem bench_p4_length : (mul benchP2 benchP2).length = 20475 := by native_decide

end NahmDR.QPoly
