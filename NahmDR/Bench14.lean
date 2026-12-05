import NahmDR.Jet14
import NahmDR.Mod14

/-! Timing of the census arithmetic (printed in the build log; not imported by anything). -/

namespace NahmDR.Bench14

open NahmDR.Jet14 NahmDR.Jet14.J5 NahmDR.Mod14

/-- A benchmark: `n` steps of `x ← x * y + z` in `J5 (ZMod 343)`. -/
def benchJ (n : ℕ) : ZMod 343 :=
  let y : J5 (ZMod 343) := ⟨11, 48, 85, 122, 159, 196, 233, 270, 307, 1, 38, 75, 112, 149, 186, 223, 260, 297, 334, 28, 65⟩
  let z : J5 (ZMod 343) := ⟨5, 106, 207, 308, 66, 167, 268, 26, 127, 228, 329, 87, 188, 289, 47, 148, 249, 7, 108, 209, 310⟩
  let r := (List.range n).foldl (fun x _ => x * y + z) (1 : J5 (ZMod 343))
  r.c + r.l0 + r.q44

/-- A benchmark: `n` steps of `x ← x * y + z` in `ZMod 343`. -/
def benchZ (n : ℕ) : ZMod 343 := (List.range n).foldl (fun x _ => x * 5 + 3) (1 : ZMod 343)


/-- `n` steps of `x ← x * y + z` in `J5 (ZMod 343[θ])`. -/
def benchJQ (n : ℕ) : ZMod 343 :=
  let y : J5 (QuadraticAlgebra (ZMod 343) 3 1) := ⟨⟨11, 2⟩, ⟨48, 5⟩, 0, 0, ⟨122, 1⟩, 0, 0, ⟨270, 3⟩, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, ⟨65, 9⟩⟩
  let z : J5 (QuadraticAlgebra (ZMod 343) 3 1) := ⟨⟨5, 1⟩, 0, ⟨207, 4⟩, 0, 0, 0, ⟨268, 2⟩, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, ⟨310, 6⟩⟩
  let r := (List.range n).foldl (fun x _ => x * y + z) (1 : J5 (QuadraticAlgebra (ZMod 343) 3 1))
  r.c.re + r.l0.im + r.q44.re

/-- `n` products of length-`9` lists over `J5 (ZMod 343)` (`Mod14.lmul`). -/
def benchL (n : ℕ) : ZMod 343 :=
  let y : List (J5 (ZMod 343)) := (List.range 9).map fun i => J5.const ((i * 37 + 3 : ℕ) : ZMod 343) + J5.eps (i % 5)
  let r := (List.range n).foldl (fun x _ => lmul 9 x y) y
  (lget r 8).c + (lget r 3).l2

#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  let r := benchZ (1000000 + t0 % 2)
  IO.println s!"benchZ 1e6 result: {r.val}"
  let t1 ← IO.monoMsNow
  IO.println s!"benchZ 1e6 ms: {t1 - t0}"
  let r2 := benchJ (20000 + t1 % 2)
  IO.println s!"benchJ 2e4 result: {r2.val}"
  let t2 ← IO.monoMsNow
  IO.println s!"benchJ 2e4 ms: {t2 - t1}"
  let r3 := benchJQ (20000 + t2 % 2)
  IO.println s!"benchJQ 2e4 result: {r3.val}"
  let t3 ← IO.monoMsNow
  IO.println s!"benchJQ 2e4 ms: {t3 - t2}"
  let r4 := benchL (200 + t3 % 2)
  IO.println s!"benchL 200 result: {r4.val}"
  let t4 ← IO.monoMsNow
  IO.println s!"benchL 200 ms: {t4 - t3}"

end NahmDR.Bench14
