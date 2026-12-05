import NahmDR.DU14Defs

/-!
# Timing probe for the determinant-unit census (throwaway diagnostics)

Not imported by anything. Interpreted runs of the specialisation at one matrix residue, of
single fibres (one ordinary fibre, one fibre that needs `Ψ₄`), of a row of seven fibres and of
one whole matrix residue.
-/

namespace NahmDR.DU14

open FPoly BPoly Elim14

#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  IO.println s!"regs: {regs.length}"
  let t1 ← IO.monoMsNow
  IO.println s!"ms: {t1 - t0}"
  let a0 : ZMod 7 := 0
  let b0 : ZMod 7 := 6
  let d0 : ZMod 7 := 2
  let SR := stage1 a0 b0 d0 cR
  let SA := stage1 a0 b0 d0 cAG
  let SJ2 := stage1 a0 b0 d0 cJ2
  let SV := stage1 a0 b0 d0 cVG
  let SJ3 := stage1 a0 b0 d0 cJ3
  IO.println s!"stage1 sizes: {SR.length} {SA.length} {SJ2.length} {SV.length} {SJ3.length}"
  let t2 ← IO.monoMsNow
  IO.println s!"stage1 ms: {t2 - t1}"
  let D := Dbp a0 b0 d0
  -- an ordinary fibre and the fibre (0, 6, 2) that needs `Ψ₄`
  for (B0, C0, r0) in [((0 : ZMod 7), (1 : ZMod 7), (1 : ZMod 7)), (0, 6, 2)] do
    let s0 ← IO.monoMsNow
    let R := stage2 B0 C0 SR
    let AG := stage2 B0 C0 SA
    let J2 := stage2 B0 C0 SJ2
    let VG := stage2 B0 C0 SV
    let J3 := stage2 B0 C0 SJ3
    let L := solve (F1 R D r0) (F2 J2 AG D r0) (F3 J3 VG AG D r0) D
    IO.println s!"fibre {B0.val} {C0.val} {r0.val}: leaves {L.length}, bound {(L.map leafB).sum}, ok {boundOK 4 L}"
    let s1 ← IO.monoMsNow
    IO.println s!"ms: {s1 - s0}"
    let ok := fibOK R AG J2 VG J3 D (vals4 a0 b0 d0 B0 C0) r0
    IO.println s!"fibOK: {ok}"
    let s2 ← IO.monoMsNow
    IO.println s!"ms: {s2 - s1}"
  -- a whole row of seven fibres (`B₀ = C₀ = 3`, all `r₀`), for an estimate per residue
  let w0 ← IO.monoMsNow
  let R := stage2 3 3 SR
  let AG := stage2 3 3 SA
  let J2 := stage2 3 3 SJ2
  let VG := stage2 3 3 SV
  let J3 := stage2 3 3 SJ3
  let okRow := (List.range 7).all fun r0 =>
    fibOK R AG J2 VG J3 D (vals4 a0 b0 d0 3 3) (r0 : ZMod 7)
  IO.println s!"row (3, 3): {okRow}"
  let w1 ← IO.monoMsNow
  IO.println s!"row ms: {w1 - w0}"
  -- one whole matrix residue (the first regular one), for the census estimate
  let ok020 := matOK 0 2 0
  IO.println s!"matOK (0, 2, 0): {ok020}"
  let w2 ← IO.monoMsNow
  IO.println s!"matOK ms: {w2 - w1}"

end NahmDR.DU14
