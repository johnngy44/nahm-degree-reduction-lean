import NahmDR.Cen14JDefs

/-!
# Timing of the jet census (throwaway diagnostics)
-/

namespace NahmDR.Cen14J

#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  let n := zR20.length + zR30.length + zR01.length + zR11.length + zJ20.length + zJ30.length +
    zJ01.length + zJ11.length + zM2.length + zA10.length + zK20.length + zK30.length +
    zK01.length + zK11.length + zM3.length + zG3.length + zV20.length + zV01.length
  IO.println s!"blocks: {n}"
  let t1 ← IO.monoMsNow
  IO.println s!"parse ms: {t1 - t0}"
  let r1 := ((mats.drop 0).take 1).all matOK
  IO.println s!"matrix 0 (rational): {r1}"
  let t2 ← IO.monoMsNow
  IO.println s!"ms: {t2 - t1}"
  let r2 := ((mats.drop 4).take 1).all matOK
  IO.println s!"matrix 4 (quadratic): {r2}"
  let t3 ← IO.monoMsNow
  IO.println s!"ms: {t3 - t2}"
  let r3 := ((mats.drop 18).take 1).all matOK
  IO.println s!"matrix 18 (cubic): {r3}"
  let t4 ← IO.monoMsNow
  IO.println s!"ms: {t4 - t3}"

end NahmDR.Cen14J
