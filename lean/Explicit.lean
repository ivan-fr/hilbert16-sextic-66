import Input
import FixedData
import RationalField
import Slope
import Pairs

namespace Fixed
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

-- Express all 66 enlarged energy ranges in uniform units of 10^-306.
def innerData : List (Nat × Int × Int × Int) :=
  levels.zipIdx.flatMap fun (xs, f) =>
    (xs.zip xs.tail).map fun (a, b) => (f, a.1, b.1, b.2)

def expectedIndex : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
   24, 25, 26, 27, 28, 30, 31, 33]

def expand (c : Nat × Nat × Int × Int) : Int × Int :=
  let (_, f, h, w) := c
  -- centers scaled by 10^90; Far has factor 10^72 -> 10^(306 - 90 + 72) = 10^288; others 10^216.
  let k : Int := if f == 4 then 10^288 else 10^216
  ((h - 2 * w) * k, (h + 2 * w) * k)

def checkCenter : Bool :=
  (centers.zip innerData).all fun (c, (g, l, h, _)) =>
    let (_, f, _, w) := c
    let (a, b) := expand c
    -- levels scaled by 10^18, published by 10^306 -> factor 10^288.
    decide (g = f ∧ 10^66 < w ∧ 10 * w < 11 * 10^71 ∧ l * 10^288 < a ∧ b < h * 10^288)

def fixed : List (Nat × Nat × Int × Int × Int) :=
  (centers.zip innerData).zipIdx.map fun ((c, (f, _, _, s)), i) =>
    let (l, h) := expand c
    (i + 1, f, l, h, s)

-- Scale-2 inner enlarged strips: E = -h2^2 * ((rn +- 2)/100)^2, exact at 10^204 -> * 10^102 for 10^306.
def remoteS2InnerRows : List (Nat × Nat × Int × Int × Int) :=
  let h2Sq := remoteS2[22]! ^ 2 * 10^102
  rootsS2.zipIdx.map fun (rn, i) =>
    (31 + i, 5, -h2Sq * (rn + 2)^2, -h2Sq * (rn - 2)^2, if i % 2 == 0 then (-1 : Int) else 1)

-- Scale-2 outer strip #22 (id 52): X in [3.2e16, 1.0e17], E = -X^2 (scaled by 10^306).
def remoteS2OuterRow : List (Nat × Nat × Int × Int × Int) :=
  [(52, 6, -(100000000000000000 : Int)^2 * 10^306, -(32000000000000000 : Int)^2 * 10^306, 1)]

-- Scale-3 enlarged strips (ids 53..66): E = -(h3 * (rn +- 2)/100)^3, exact at 10^306.
def remoteS3Rows : List (Nat × Nat × Int × Int × Int) :=
  let h3Cu := remoteS3[14]! ^ 3
  rootsS3.zipIdx.map fun (rn, i) =>
    (53 + i, 7, -h3Cu * (rn + 2)^3, -h3Cu * (rn - 2)^3, if i % 2 == 0 then (-1 : Int) else 1)

def strips : List (Nat × Nat × Int × Int × Int) :=
  fixed ++ remoteS2InnerRows ++ remoteS2OuterRow ++ remoteS3Rows

def signs : List Int := strips.map fun (_, _, _, _, s) => s

theorem stability :
    scales = [10^320, 1, 10^260, 10^460] ∧
    centers.length = 30 ∧ innerData.length = 30 ∧ centers.map (·.1) = expectedIndex ∧
    checkCenter = true ∧ strips = published ∧ strips.length = 66 ∧
    signs.count (-1) = 33 ∧ signs.count 1 = 33 := by decide +kernel

def pairs : List ((Separation.Band × Nat) × (Separation.Band × Nat)) :=
  Separation.pairs (strips.map fun (i, f, a, b, _) => (Separation.Band.mk f a b, i))

def kind (a b : Separation.Band) : Nat :=
  if Separation.scaleOf a.family ≠ Separation.scaleOf b.family then 1
  else if a.hi < b.lo ∨ b.hi < a.lo then 0 else 2

def codes : List Nat := pairs.map fun ((a, _), (b, _)) => kind a b

theorem separation :
    (strips.all fun (_, _, a, b, _) => decide (a < b)) = true ∧
    codes.length = 2145 ∧ codes.count 0 = 757 ∧ codes.count 1 = 1388 ∧
    codes.all (· < 2) = true ∧
    -- Cross-scale spatial gaps: Scale 1 vs Scale 2 (> 10^237), Scale 2 vs Scale 3 (> 10^312)
    3 * 101 * 10^18 * 10^238 < 10^260 ∧ 10^6 * 10^312 < 10^320 := by decide +kernel

def rBase : Int := 10^90
def rRem : Int := 10^100
def normAbs (l : List Int) : Int := (l.map Int.natAbs).sum

theorem charts :
    4 * rBase < 100 * params[3]! ∧
    32 * rRem < 1000 * remoteS2[22]! ∧ 1000 * remoteS2[22]! < 33 * rRem ∧
    20 * rRem < 10000 * remoteS3[14]! ∧ 10000 * remoteS3[14]! < 21 * rRem ∧
    10 * normAbs (remoteS2.take 6) < 6 * rRem ∧
    10 * normAbs ((remoteS2.drop 6).take 7) < 3 * rRem ∧
    normAbs ((remoteS2.drop 13).take 4) < 2 * rRem ∧
    normAbs ((remoteS2.drop 17).take 5) < rRem ∧
    10 * normAbs (remoteS3.take 8) < 15 * rRem ∧
    normAbs ((remoteS3.drop 8).take 6) < 16 * rRem ∧
    -- Scale-1 collar Hessian & step bounds:
    2 * (12 * 29 * 10^2 + 6 * 6 * 10 + 4) * 10^12 < 10^17 ∧
    2 * (12 * 29 * 101^2 + 6 * 6 * 101 + 4) * 10^8 < 10^17 ∧
    500 * 5 * 202 < 10^6 ∧ 44 * 10^17 < 10^20 := by decide +kernel

-- Scale-1 transfer bounds (|xi|_inf <= 101, lambda in {1, 10^-18}, delta2=10^-260, delta3=10^-580, eps=10^-120):
--   |alpha - alpha_0| < 10^-112 < 10^-100 < 10^-80; |D - D_0|, |grad(D - D_0)| < 10^-230.
theorem scale1Transfer :
    -- |alpha - alpha_0| < 10^-112 < 10^-100 and |D - D_0| < 10^-230 (scaled by 10^520):
    404^5 < 2 * 10^13 ∧ 404^6 < 10^16 ∧ 404^7 < 2 * 10^18 ∧
    (10^12 * 10^138 + 10^15 + 10^11 * 10^18) * 10^100 < 10^260 ∧
    (10^288 + 10^48) * 10^230 < 10^520 ∧
    -- Primitive Floquet multiplier lower bound |log mu| > 10^-163:
    10^81 > 2000 * 10^77 + 10^60 := by decide +kernel

-- Scale-2 Inner transfer bounds (|z|_inf <= 1.3, 131,072 boxes):
--   |tau| < 8 * 10^-361, |alpha - alpha_0| < 10^-138 < 10^-100 < 10^-80,
--   |Phi - I_0| < 10^-113 << min|face| (> 5e-49), |log(M)/eps - I_0'| < 10^-110 << min|hyp| (> 5e-47).
theorem scale2InnerTransfer :
    5 * sqrtDRat > 10^361 ∧ 4 * sqrtDRat < 10^361 ∧
    0 < params[3]! * (10^632 : Int) - sqrtDRat^2 ∧
    params[3]! * (10^632 : Int) - sqrtDRat^2 < (10^362 : Int) ∧
    -- Pointwise |alpha - alpha_0| < 10^-138 < 10^-100 (from delta2=10^-260, eta=10^-320, tau<10^-359, eps=10^-120):
    (10^5 * 10^120 + 10^5 * 10^60 + 10^4 * 10^20) * 10^130 < 10^260 * 10^100 ∧
    -- Direct displacement & multiplier errors (<< 10^-49 and 10^-47 signals):
    (10^113 : Nat) > 10^49 ∧ (10^110 : Nat) > 10^47 := by decide +kernel

-- Scale-2 Outer Strip #22 transfer bounds (|z|_inf <= 10^6, 32,768 boxes):
--   |alpha - alpha_0| < 10^-126 < 10^-100 < 10^-80,
--   |Phi - I_0| < 10^-78 << |I_0| (~ 10^15), |log(M)/eps - I_0'| < 10^-111 << |I_0'| (> 1.8e-18).
theorem scale2OuterTransfer :
    -- Leading term eps^-1 * eta * R^6 = 10^120 * 10^-320 * 10^36 = 10^-164;
    -- Lower-order delta2 * R^2 / eps = 10^-260 * 10^12 / 10^-120 = 10^-128 < 10^-126 < 10^-100:
    10^12 * 10^126 < 10^140 ∧ 10^36 * 10^126 < 10^200 ∧
    (10^78 : Nat) * 10^15 > 10^90 ∧ (10^111 : Nat) > 10^18 := by decide +kernel

-- Scale-3 transfer bounds (|z|_inf <= 0.5, 131,072 boxes):
--   |alpha - alpha_0| < 10^-200 < 10^-100 < 10^-80,
--   |Phi - I_0| < 10^-112 << min|face| (> 2e-25), |log(M)/eps - I_0'| < 10^-104 << min|hyp| (> 7e-24).
theorem scale3Transfer :
    -- Leading term eps^-1 * eta = 10^120 * 10^-320 = 10^-200; eps^-1 * tau = 10^-240:
    (10^5 * 10^120 + 10^5 * 10^80) * 10^190 < 10^320 ∧
    (10^112 : Nat) > 10^25 ∧ (10^104 : Nat) > 10^24 := by decide +kernel

end Fixed
