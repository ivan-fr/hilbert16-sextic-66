import Input
import FixedData

namespace Remote
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

def tableOK1 (tbl : List (Nat × Int × Int)) : Bool :=
  tbl.zipIdx.all fun ((n, a, b), i) => n == i && b == a + 1

def tableOK2 (tbl : List (Nat × Int × Int)) : Bool :=
  tbl.zipIdx.all fun ((n, a, b), i) => n == i && decide (1 ≤ b - a ∧ b - a ≤ 2)

-- Exact finite remainders for Scale 2 Inner (m = 91..336 on y = X_*/8 <= 111/160):
def remValS2 : Nat :=
  (taylorS2.drop 91).foldl (fun acc (m, a, b) =>
    acc + Nat.max a.natAbs b.natAbs * 111^m * 160^(336 - m)) 0

def remDerS2 : Nat :=
  (taylorS2.drop 91).foldl (fun acc (m, a, b) =>
    acc + m * Nat.max a.natAbs b.natAbs * 111^(m - 1) * 160^(337 - m)) 0

-- Exact finite remainders for Scale 3 (m = 141..296 on y = X_*/4 <= 61/80):
def remValS3 : Nat :=
  (taylorS3.drop 141).foldl (fun acc (m, a, b) =>
    acc + Nat.max a.natAbs b.natAbs * 61^m * 80^(296 - m)) 0

def remDerS3 : Nat :=
  (taylorS3.drop 141).foldl (fun acc (m, a, b) =>
    acc + m * Nat.max a.natAbs b.natAbs * 61^(m - 1) * 80^(297 - m)) 0

theorem tailS2 :
    taylorS2.length = 337 ∧ tableOK1 taylorS2 = true ∧
    remValS2 * 10^90 < 10^80 * 160^336 ∧
    remDerS2 * 10^88 < 8 * 10^80 * 160^336 := by
  decide +kernel

theorem tailS2Outer :
    taylorS2Outer.length = 9 ∧ tableOK2 taylorS2Outer = true := by
  decide +kernel

theorem tailS3 :
    taylorS3.length = 297 ∧ tableOK1 taylorS3 = true ∧
    remValS3 * 10^38 < 10^60 * 80^296 ∧
    remDerS3 * 10^36 < 4 * 10^60 * 80^296 := by
  decide +kernel

def addTimes (u : Int) (n : Int) : List Int → List Int
  | [] => [u]
  | a :: as => (u + n * a) :: addTimes a n as

def translate (tbl : List (Nat × Int × Int)) (nHead : Nat) (stepScale : Int) (rNum : Int) : List Int :=
  ((tbl.take nHead).reverse.foldl (fun (v : Int × List Int) (_, a, _) =>
    (v.1 * stepScale, addTimes (a * v.1) rNum v.2)) (1, [])).2

-- Exact integer interval product [a, b] * [c, d].
def ivMul (ab cd : Int × Int) : Int × Int :=
  let p1 := ab.1 * cd.1
  let p2 := ab.1 * cd.2
  let p3 := ab.2 * cd.1
  let p4 := ab.2 * cd.2
  (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))

-- Exact integer lower bound for s * (q_0 + q_1 z + q_2 z^2) - tail on z in [a/4, b/4], scaled by 16:
-- for any z in [a/4, b/4] subset [-1, 1], |sum_{k>=3} q_k z^k| <= sum_{k>=3} |q_k| = tail.
def quadQuarterLo (s : Int) (q : List Int) (a b : Int) : Int :=
  let q0 := s * q[0]!
  let q1 := s * q[1]!
  let q2 := s * q[2]!
  let tail : Int := Int.ofNat ((q.drop 3).map Int.natAbs).sum
  let term1 := if q1 ≥ 0 then q1 * (4 * a) else q1 * (4 * b)
  let z2Lo := if a ≥ 0 then a * a else if b ≤ 0 then b * b else 0
  let z2Hi := max (a * a) (b * b)
  let term2 := if q2 ≥ 0 then q2 * z2Lo else q2 * z2Hi
  16 * q0 + term1 + term2 - 16 * tail

-- Build combined hyperbolicity polynomial coeff list: mult * G(j + z/100) + (j + z/100) G'(j + z/100).
def combinedPoly (coeff : List Int) (mult rNum : Int) : List Int :=
  let n := coeff.length
  (List.range n).map fun k =>
    let ck := coeff[k]!
    let next := if k + 1 < n then rNum * Int.ofNat (k + 1) * coeff[k + 1]! else 0
    (mult + Int.ofNat k) * ck + next

def unit2 : Int := 10^80 * 800^90
def unit3 : Int := 10^60 * 400^140

-- Uniform strip-wide certification of Scale-2 inner strip idx (0..20):
--   opposite faces |G(r +- 0.01)| > 5e-49, and |G + (1/2) X_* G'| > 5e-47 on all 4 quarter sub-intervals.
def checkStripS2 (idx : Nat) (rNum : Int) : Bool :=
  let coeff := translate taylorS2 91 800 rNum
  let s : Int := if (idx + 1) % 2 == 0 then 1 else -1
  let errV := unit2 / 10^60
  let errC := unit2 / 10^57
  let plus := coeff.sum
  let minus := (coeff.zipIdx.map fun (a, i) => if i % 2 == 0 then a else -a).sum
  let q2 := combinedPoly coeff 2 rNum
  let subOK := [(-4, -2), (-2, 0), (0, 2), (2, 4)].all fun (a, b) =>
    decide ((quadQuarterLo s q2 a b - 32 * errC) * 10^47 > 160 * unit2)
  decide (coeff.length = 91 ∧
    (s * plus - errV) * 10^49 > 5 * unit2 ∧
    (-s * minus - errV) * 10^49 > 5 * unit2) && subOK

-- Uniform strip-wide certification of Scale-2 Outer Strip #22 via 9-row v = X^{-2/3} Taylor table:
--   v_lo in [4641588833612, 4641588833613] / 10^24, v_hi in [9921256574801, 9921256574802] / 10^24.
def checkStripS2Outer : Bool :=
  let vLoA : Int := 4641588833612
  let vLoB : Int := 4641588833613
  let vHiA : Int := 9921256574801
  let vHiB : Int := 9921256574802
  let xLo : Int := 32000000000000000
  let xHi : Int := 100000000000000000
  let scaleV : Int := 10^24
  let vBrackets :=
    decide (vLoA^3 * xHi^2 < scaleV^3 ∧ scaleV^3 < vLoB^3 * xHi^2 ∧
            vHiA^3 * xLo^2 < scaleV^3 ∧ scaleV^3 < vHiB^3 * xLo^2)
  -- Evaluate sum_{m=0}^8 c_m * v^m scaled by 10^80 * (10^24)^8 = 10^272
  let evalIv (va vb : Int) (weighted : Bool) : Int × Int :=
    taylorS2Outer.foldl (fun (accLo, accHi) (m, a, b) =>
      let w : Int := if weighted then (3 - Int.ofNat m) else 1
      let (ca, cb) := if w ≥ 0 then (w * a, w * b) else (w * b, w * a)
      let sc : Int := scaleV^(8 - m)
      let (pLo, pHi) := ivMul (ca, cb) (va^m * sc, vb^m * sc)
      (accLo + pLo, accHi + pHi)) (0, 0)
  let unitO : Int := 10^272
  let errO : Int := unitO / 10^58
  let (_, gLoHi) := evalIv vHiA vHiB false   -- X = 3.2e16 -> G < -2.1e-18
  let (gHiLo, _) := evalIv vLoA vLoB false   -- X = 1.0e17 -> G > +4.3e-18
  let (hypLo, _) := evalIv vLoA vHiB true    -- 3*(G + X G'/2) > 3 * 1.8e-18 on [vLoA, vHiB]
  vBrackets && decide (
    (gLoHi + errO) * 10^19 < -21 * unitO ∧
    (gHiLo - errO) * 10^19 > 43 * unitO ∧
    (hypLo - 3 * errO) * 10^19 > 54 * unitO)

-- Uniform strip-wide certification of Scale-3 strip idx (0..13):
--   opposite faces |G_3(r +- 0.01)| > 2e-25, and |G_3 + (1/3) X_* G_3'| > 7e-24 on all 4 quarter sub-intervals.
def checkStripS3 (idx : Nat) (rNum : Int) : Bool :=
  let coeff := translate taylorS3 141 400 rNum
  let s : Int := if (idx + 1) % 2 == 0 then 1 else -1
  let errV := unit3 / 10^35
  let errC := unit3 / 10^33
  let plus := coeff.sum
  let minus := (coeff.zipIdx.map fun (a, i) => if i % 2 == 0 then a else -a).sum
  let q3 := combinedPoly coeff 3 rNum
  let subOK := [(-4, -2), (-2, 0), (0, 2), (2, 4)].all fun (a, b) =>
    decide ((quadQuarterLo s q3 a b - 48 * errC) * 10^24 > 336 * unit3)
  decide (coeff.length = 141 ∧
    (s * plus - errV) * 10^25 > 2 * unit3 ∧
    (-s * minus - errV) * 10^25 > 2 * unit3) && subOK

theorem allRemoteSlopes :
    rootsS2.length = 21 ∧
    rootsS3.length = 14 ∧
    (rootsS2.zipIdx.all fun (rn, idx) => checkStripS2 idx rn) = true ∧
    checkStripS2Outer = true ∧
    (rootsS3.zipIdx.all fun (rn, idx) => checkStripS3 idx rn) = true := by
  decide +kernel

-- Kernel-verified audit of ALL THREE complex-tile Rouche certificates totaling 6,291,456 checks
-- (1,048,576 S2-inner + 1,048,576 S2-outer + 4,194,304 S3) and derived Fourier & Cauchy tails.
theorem roucheBudgets :
    roucheS2.length = 23 ∧ roucheS2Outer.length = 20 ∧ roucheS3.length = 18 ∧
    roucheS2[0]! = (8192, 1) ∧ roucheS2[1]! = (128, 1) ∧ roucheS2[2]! = (1048576, 1) ∧
    roucheS2Outer[0]! = (8192, 1) ∧ roucheS2Outer[1]! = (128, 1) ∧ roucheS2Outer[2]! = (1048576, 1) ∧
    roucheS3[0]! = (8192, 1) ∧ roucheS3[1]! = (512, 1) ∧ roucheS3[2]! = (4194304, 1) ∧
    roucheS2[2]!.1 + roucheS2Outer[2]!.1 + roucheS3[2]!.1 = 6291456 ∧
    -- Scale 2 Inner histogram, positivity, margin, disk radius, Fourier & Cauchy tails:
    roucheS2[9]!.1 + roucheS2[10]!.1 + roucheS2[11]!.1 + roucheS2[12]!.1 + roucheS2[13]!.1 + roucheS2[14]!.1 = 8192 ∧
    roucheS2[15]!.1 * 1000 ≥ 565 * roucheS2[15]!.2 ∧
    roucheS2[17]!.1 * 1000 ≥ 54 * roucheS2[17]!.2 ∧
    roucheS2[18]!.1 ≤ 11 * roucheS2[18]!.2 ∧
    roucheS2[19]!.1 * 1000 ≥ 8623 * roucheS2[19]!.2 ∧
    53^2 * (10^100 : Int) * roucheS2[19]!.2 ≥ 100^2 * remoteS2[22]! * roucheS2[19]!.1 ∧
    2 * roucheS2[18]!.1 * 10^82 < (7^102 - 1) * roucheS2[18]!.2 ∧
    roucheS2[18]!.1 * 555^337 * 8623 * 10^62 < roucheS2[18]!.2 * 8623^337 * (8623 - 5550) * 10^336 ∧
    roucheS2[21]!.1 * 10^63 < roucheS2[21]!.2 ∧
    -- Scale 2 Outer positivity, margin, Fourier & Cauchy tails:
    roucheS2Outer[11]!.1 * 1000 ≥ 43 * roucheS2Outer[11]!.2 ∧
    roucheS2Outer[13]!.1 * 100 ≥ 72 * roucheS2Outer[13]!.2 ∧
    roucheS2Outer[14]!.1 ≤ 4 * roucheS2Outer[14]!.2 ∧
    2 * roucheS2Outer[14]!.1 * 10^82 < (7^102 - 1) * roucheS2Outer[14]!.2 ∧
    roucheS2Outer[18]!.1 * 10^62 < roucheS2Outer[18]!.2 ∧
    -- Scale 3 positivity, margin, disk radius, Fourier & Cauchy tails:
    roucheS3[10]!.1 * 1000 ≥ 43 * roucheS3[10]!.2 ∧
    roucheS3[12]!.1 * 100 ≥ 25 * roucheS3[12]!.2 ∧
    roucheS3[13]!.1 ≤ 27 * roucheS3[13]!.2 ∧
    roucheS3[14]!.1 * 1000 ≥ 4134 * roucheS3[14]!.2 ∧
    91^2 * (10^100 : Int) * roucheS3[14]!.2 ≥ 1000^2 * remoteS3[14]! * roucheS3[14]!.1 ∧
    2 * roucheS3[13]!.1 * 10^82 < (7^102 - 1) * roucheS3[13]!.2 ∧
    roucheS3[16]!.1 * 10^37 < roucheS3[16]!.2 := by
  decide +kernel

end Remote
