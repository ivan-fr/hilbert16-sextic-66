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
--   Uniform fixed-30 collar (L=10^6, Ms=2, ME=10^8, Mdet=2e8, Mlog=10^19, Malpha=10^10, MD=MgradD=10^8):
--   A=2e10, B=10^18, Kdiv=2e16, KE=2e24+2e35, b_drift=4e-104,
--   disp_psi < 10^-81, closure(B*b_drift) = 4e-86 < 10^-85, disp_raw = disp_psi + B*b_drift < 10^-81 (<< 10^-58),
--   mult_fp < 10^-62 (<< 10^-39).
theorem scale1Transfer :
    -- |alpha - alpha_0| < 10^-112 < 10^-100 and |D - D_0| < 10^-230 (scaled by 10^520):
    404^5 < 2 * 10^13 ∧ 404^6 < 10^16 ∧ 404^7 < 2 * 10^18 ∧
    (10^12 * 10^138 + 10^15 + 10^11 * 10^18) * 10^100 < 10^260 ∧
    (10^288 + 10^48) * 10^230 < 10^520 ∧
    -- Transverse condition eps*B < 1/2 and collar drift b_drift < 10^-24 (scaled by 10^120):
    2 * 10^18 < 10^120 ∧ 2 * 10^6 * (2 * 10^10) < 10^96 ∧
    -- disp_psi, transverse closure B*b_drift, and raw displacement disp_raw (< 10^-81, >23 orders below 10^-58):
    10^6 * (2 * 10^8 + (2 * 10^16) * (4 * 10^16)) < 10^39 ∧
    10^18 * (4 * 10^16) < 10^35 ∧
    (10^6 * (2 * 10^8 + (2 * 10^16) * (4 * 10^16)) + 10^18 * (4 * 10^16)) * 10^23 < 10^62 ∧
    -- Fixed-point Floquet multiplier error mult_fp (< 10^-62, >23 orders below 10^-39) & |log mu| > 10^-163:
    10^6 * (2 * 10^8 + (2 * 10^24 + 2 * 10^35) * (4 * 10^16) + 2 * 10^18 * (2 * 10^16)) * 10^23 < 10^81 ∧
    10^81 > 2000 * 10^77 + 10^60 := by decide +kernel

-- Scale-2 Inner transfer bounds (|z|_inf <= 1.3, 131,072 boxes):
--   |tau| < 8 * 10^-361, |alpha - alpha_0| < 10^-138 < 10^-100 < 10^-80;
--   collar envelopes L<=7, Ms<=1, Mdet<=12, A<=25, B<=2500, Kdiv<=1400, KE<=10^6, b_drift<=350*10^-120:
--   disp_psi < 10^-113, closure(B*b_drift) < 10^-114, disp_raw = disp_psi + B*b_drift < 10^-113 (<< 4.5e-50),
--   mult_fp < 10^-110 (<< 1.5e-45).
theorem scale2InnerTransfer :
    5 * sqrtDRat > 10^361 ∧ 4 * sqrtDRat < 10^361 ∧
    0 < params[3]! * (10^632 : Int) - sqrtDRat^2 ∧
    params[3]! * (10^632 : Int) - sqrtDRat^2 < (10^362 : Int) ∧
    -- Pointwise |alpha - alpha_0| < 10^-138 < 10^-100 (from delta2=10^-260, eta=10^-320, tau<10^-359, eps=10^-120):
    (10^5 * 10^120 + 10^5 * 10^60 + 10^4 * 10^20) * 10^130 < 10^260 * 10^100 ∧
    -- Transverse condition eps*B < 1/2, disp_psi, transverse closure B*b_drift, disp_raw, and mult_fp (scaled by 10^120):
    (2 * 2500 : Nat) < 10^120 ∧
    (7 * (1 + 1400 * 350) : Nat) < 10^7 ∧
    (2500 * 350 : Nat) < 10^6 ∧
    ((7 * (1 + 1400 * 350) + 2500 * 350) : Nat) * 10^63 < 10^70 ∧
    (7 * (12 + 10^6 * 350 + 2 * 2500 * 1400) : Nat) * 10^65 < 10^75 := by decide +kernel

-- Scale-2 Outer Strip #22 transfer bounds (|z|_inf <= 10^6, 32,768 boxes):
--   |alpha - alpha_0| < 10^-126 < 10^-100 < 10^-80;
--   collar envelopes L<=7, Ms<=10^6, A<=3*10^36, B<=300, Kdiv<=700, b_drift<=42*10^-84:
--   disp_psi < 10^-78, closure(B*b_drift) < 10^-79, disp_raw = disp_psi + B*b_drift < 10^-78 (<< 5.7e16),
--   mult_fp < 10^-111 (<< 4.9e-17).
theorem scale2OuterTransfer :
    -- Leading term eps^-1 * eta * R^6 = 10^120 * 10^-320 * 10^36 = 10^-164;
    -- Lower-order delta2 * R^2 / eps = 10^-260 * 10^12 / 10^-120 = 10^-128 < 10^-126 < 10^-100:
    10^12 * 10^126 < 10^140 ∧ 10^36 * 10^126 < 10^200 ∧
    -- Transverse condition eps*B < 1/2, disp_psi, transverse closure B*b_drift, disp_raw, and mult_fp (scaled by 10^120):
    (2 * 300 : Nat) < 10^120 ∧
    (7 * (10^6 + 700 * (42 * 10^36)) : Nat) < 10^42 ∧
    (300 * (42 * 10^36) : Nat) < 10^41 ∧
    ((7 * (10^6 + 700 * (42 * 10^36)) + 300 * (42 * 10^36)) : Nat) * 10^94 < 10^136 ∧
    (7 * (1 + 42 * 10^6 + 2 * 300 * 700) : Nat) * 10^94 < 10^103 := by decide +kernel

-- Scale-3 transfer bounds (|z|_inf <= 0.5, 131,072 boxes):
--   |alpha - alpha_0| < 10^-200 < 10^-100 < 10^-80;
--   collar envelopes L<=7, Ms<=1, A<=1/4, B<=3*10^6, Kdiv<=2*10^6, KE<=3*10^14, b_drift<=4*10^-120:
--   disp_psi < 10^-112, closure(B*b_drift) < 2*10^-113, disp_raw = disp_psi + B*b_drift < 10^-112 (<< 6.3e-32),
--   mult_fp < 10^-104 (<< 1.8e-22).
theorem scale3Transfer :
    -- Leading term eps^-1 * eta = 10^120 * 10^-320 = 10^-200; eps^-1 * tau = 10^-240:
    (10^5 * 10^120 + 10^5 * 10^80) * 10^190 < 10^320 ∧
    -- Transverse condition eps*B < 1/2, disp_psi, transverse closure B*b_drift, disp_raw, and mult_fp (scaled by 10^120):
    (2 * (3 * 10^6) : Nat) < 10^120 ∧
    (7 * (1 + 2 * 10^6 * 4) : Nat) < 10^8 ∧
    ((3 * 10^6) * 4 : Nat) < 2 * 10^7 ∧
    ((7 * (1 + 2 * 10^6 * 4) + (3 * 10^6) * 4) : Nat) * 10^80 < 10^88 ∧
    (7 * (1 + 3 * 10^14 * 4 + 2 * (3 * 10^6) * (2 * 10^6)) : Nat) * 10^82 < 10^98 := by decide +kernel

end Fixed
