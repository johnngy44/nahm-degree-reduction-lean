import NahmDR.D24ZeroData

/-!
# The decoupled case `b = 0` for a component of any degree: data

"A complete classification of modular Nahm sums of rank two" (arXiv:2611.12868, second version),
Section 4. In the coordinates `S = X + a`, `T = Y + d` and at `b = 0`:

* `zeroFr11_ok`, `zeroFr21_ok`, `zeroFr12_ok`: the coefficients of `S T`, `S² T`, `S T²` of `f_r`
  vanish;
* `zeroS00_ok`, `zeroS10_ok`, `zeroS01_ok`, `zeroS02_ok`: the coefficients of `1`, `S`, `T`, `T²`
  of `σ₂` vanish.
-/

namespace NahmDR.D24

open QPoly Univ Calc

theorem band_left {x y : Bool} : (x && y) = true → x = true := by
  cases x <;> cases y <;> decide

theorem band_right {x y : Bool} : (x && y) = true → y = true := by
  cases x <;> cases y <;> decide

/-- The coefficient of `Sⁱ Tʲ` vanishes at `b = 0`. -/
def zeroAt (i j : ℕ) (t : QPoly) : Bool :=
  eqOK (groupAt 31 0 (groupAt 35 i (groupAt 36 j t))) []

theorem zeroAt_spec {i j : ℕ} {t : QPoly} (h : zeroAt i j t = true) :
    eqOK (groupAt 31 0 (groupAt 35 i (groupAt 36 j t))) [] = true := h

/-- The mixed coefficients of order at most `3`. -/
def zeroFrMixed (t : QPoly) : Bool := zeroAt 1 1 t && (zeroAt 2 1 t && zeroAt 1 2 t)

/-- The coefficients of `1`, `S`, `T`, `T²`. -/
def zeroS2Low (t : QPoly) : Bool :=
  zeroAt 0 0 t && (zeroAt 1 0 t && (zeroAt 0 1 t && zeroAt 0 2 t))

theorem zeroFrMixed_ok : zeroFrMixed (toSh frq) = true := by native_decide

theorem zeroS2Low_ok : zeroS2Low (toSh sig2q) = true := by native_decide

theorem zeroFr11_ok : zeroAt 1 1 (toSh frq) = true := band_left zeroFrMixed_ok

theorem zeroFr21_ok : zeroAt 2 1 (toSh frq) = true := band_left (band_right zeroFrMixed_ok)

theorem zeroFr12_ok : zeroAt 1 2 (toSh frq) = true := band_right (band_right zeroFrMixed_ok)

theorem zeroS00_ok : zeroAt 0 0 (toSh sig2q) = true := band_left zeroS2Low_ok

theorem zeroS10_ok : zeroAt 1 0 (toSh sig2q) = true := band_left (band_right zeroS2Low_ok)

theorem zeroS01_ok : zeroAt 0 1 (toSh sig2q) = true :=
  band_left (band_right (band_right zeroS2Low_ok))

theorem zeroS02_ok : zeroAt 0 2 (toSh sig2q) = true :=
  band_right (band_right (band_right zeroS2Low_ok))

end NahmDR.D24
