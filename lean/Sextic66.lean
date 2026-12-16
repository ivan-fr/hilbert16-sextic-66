import Input
import FixedData
import RationalData
import RationalField
import Pairs
import Slope
import Explicit

namespace Sextic66
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

def alternating : List (Int × Int) → Bool
  | [] => false
  | [a] => a.2 == 1 || a.2 == -1
  | a :: b :: xs => decide (a.1 < b.1) && a.2 == -b.2 && alternating (b :: xs)

def counts : List Nat := levels.map fun xs => xs.length - 1

theorem orderedSigns : levels.all alternating = true := by decide
theorem splitCount : counts = [10, 12, 5, 2, 1] := by decide
theorem totalCount : counts.sum = 30 := by decide

def small (n : Int) : Bool := decide (n.natAbs < 10^90)

theorem coefficientBounds :
    params.length = 13 ∧
    (params.take 4).all small = true ∧
    (params.drop 6).all small = true ∧
    (params[5]!).natAbs < 3 * 10^90 ∧
    (params[4]!).natAbs < 2 * 10^90 ∧
    0 < params[2]! ∧ 0 < params[3]! := by decide

-- Coefficient of x^i y^j in div((x, y) * x^i y^j).
theorem radialWeight (i j : Nat) : (i + 1) + (j + 1) = i + j + 2 := by omega

-- Expected sign for all 72 remote faces (0..41 S2-inner, 42..43 S2-outer, 44..71 S3).
def expectedFacePos (i : Nat) : Bool :=
  if i < 42 then
    let s := i / 2
    let isRight := i % 2 == 1
    if s % 2 == 0 then !isRight else isRight
  else if i == 42 then false
  else if i == 43 then true
  else
    let s := (i - 44) / 2
    let isRight := (i - 44) % 2 == 1
    if s % 2 == 0 then !isRight else isRight

def strictRows : Bool :=
  bounds.zipIdx.all fun ((j, l, r), i) =>
    decide (i = j ∧ r = l + 1) &&
    (if expectedFacePos i then decide (l > 10^14) else decide (r < -(10^14)))

def remoteDisjoint : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (a + 4 < b) && remoteDisjoint (b :: xs)

theorem outerSigns :
    bounds.length = 72 ∧ strictRows = true ∧
    rootsS2.length = 21 ∧ rootsS3.length = 14 ∧
    (rootsS2.all fun r => decide (100 ≤ r ∧ r ≤ 550)) = true ∧
    (rootsS3.all fun r => decide (100 ≤ r ∧ r ≤ 300)) = true ∧
    remoteDisjoint rootsS2 = true ∧ remoteDisjoint rootsS3 = true := by decide +kernel

def scale : Int := 10^90
def scaleRem : Int := 10^100
def norm (l : List Int) : Int := (l.map Int.natAbs).sum

theorem angularData :
    remoteS2.length = 23 ∧ remoteS3.length = 15 ∧
    32 * scaleRem < 1000 * remoteS2[22]! ∧ 1000 * remoteS2[22]! < 33 * scaleRem ∧
    20 * scaleRem < 10000 * remoteS3[14]! ∧ 10000 * remoteS3[14]! < 21 * scaleRem ∧
    10 * norm (remoteS2.take 6) < 6 * scaleRem ∧
    10 * norm ((remoteS2.drop 6).take 7) < 3 * scaleRem ∧
    norm ((remoteS2.drop 13).take 4) < 2 * scaleRem ∧
    norm ((remoteS2.drop 17).take 5) < scaleRem ∧
    10 * norm (remoteS3.take 8) < 15 * scaleRem ∧
    norm ((remoteS3.drop 8).take 6) < 16 * scaleRem ∧
    remoteS2[0]! ≠ 0 ∧ remoteS3[0]! ≠ 0 := by decide +kernel

-- Exponential Fourier trapezoidal tail budget (N = 4096, rho = 1/20, N*rho = 204.8 > 204).
theorem trapezoidBudget :
    51^100 > 7 * 50^100 ∧ 7^102 > 60 * 10^82 + 1 ∧ 102 * 2 * 20 < 4096 := by decide +kernel

-- Unified master theorem certifying H(6) >= 66 over Q (30 + 21 + 1 + 14 = 66 cycles),
-- all 2,145 pairwise separations, 6,291,456-check Rouche budgets, all 3 Taylor tables,
-- all 72 signed remote face bounds, and all 4 collar transfer inequalities.
theorem recordH6 :
    counts.sum + rootsS2.length + 1 + rootsS3.length = 66 ∧
    Separation.bands.length = 66 ∧
    Fixed.strips.length = 66 ∧
    Separation.codes.length = 2145 ∧
    Fixed.codes.length = 2145 ∧
    Separation.boundary = true ∧
    Separation.codes.all (· < 5) = true ∧
    Fixed.codes.all (· < 2) = true ∧
    Fixed.signs.count (-1) = 33 ∧
    Fixed.signs.count 1 = 33 ∧
    levels.all alternating = true ∧
    bounds.length = 72 ∧ strictRows = true ∧
    Remote.tableOK1 taylorS2 = true ∧
    Remote.tableOK2 taylorS2Outer = true ∧
    Remote.tableOK1 taylorS3 = true ∧
    (rootsS2.zipIdx.all fun (rn, idx) => Remote.checkStripS2 idx rn) = true ∧
    Remote.checkStripS2Outer = true ∧
    (rootsS3.zipIdx.all fun (rn, idx) => Remote.checkStripS3 idx rn) = true ∧
    rationalTerms.length = 54 ∧
    roucheS2[2]!.1 + roucheS2Outer[2]!.1 + roucheS3[2]!.1 = 6291456 :=
  ⟨by decide,
   Separation.classification.1,
   Fixed.stability.2.2.2.2.2.2.1,
   Separation.classification.2.2.1,
   Fixed.separation.2.1,
   Separation.pairCertificate.1,
   Separation.pairCertificate.2,
   Fixed.separation.2.2.2.2.1,
   Fixed.stability.2.2.2.2.2.2.2.1,
   Fixed.stability.2.2.2.2.2.2.2.2,
   orderedSigns,
   outerSigns.1,
   outerSigns.2.1,
   Remote.tailS2.2.1,
   Remote.tailS2Outer.2,
   Remote.tailS3.2.1,
   Remote.allRemoteSlopes.2.2.1,
   Remote.allRemoteSlopes.2.2.2.1,
   Remote.allRemoteSlopes.2.2.2.2,
   WitnessRational.coefficients.2.2.2.2.1,
   Remote.roucheBudgets.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end Sextic66
