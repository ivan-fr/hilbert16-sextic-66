import Input
import FixedData
import RationalData

namespace WitnessRational
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

def r : Int := 10^90
def rRem : Int := 10^100
def rq : Int := 10^361
def rShift : Int := 10^271
def Mq : Int := 60 * 10^3730
def epsDen : Int := 10^120
def del2Den : Int := 10^260
def del3Den : Int := 10^580

-- In direction (1, t), U_r(1, t) = (r_d, t - p) scaled by rq = 10^361.
-- Returns (P5, P6, P7, B3, B4, B5) scaled by rRem * rq^deg.
def harmonics (t : Int) : Int × Int × Int × Int × Int × Int :=
  let z1 := sqrtDRat
  let z2 := (t * r - params[0]!) * rShift
  let t1 := z1^2
  let t2 := z2^2
  let l := t1 + t2
  let c2 := t1 - t2
  let s2 := 2 * z1 * z2
  let c3 := z1 * (t1 - 3 * t2)
  let s3 := z2 * (3 * t1 - t2)
  let c4 := c3 * z1 - s3 * z2
  let s4 := s3 * z1 + c3 * z2
  let c5 := c4 * z1 - s4 * z2
  let s5 := s4 * z1 + c4 * z2
  let c6 := c5 * z1 - s5 * z2
  let s6 := s5 * z1 + c5 * z2
  let c7 := c6 * z1 - s6 * z2
  let s7 := s6 * z1 + c6 * z2
  let p5 := (remoteS2[0]! * z1 + remoteS2[1]! * z2) * l^2 +
            (remoteS2[2]! * c3 + remoteS2[3]! * s3) * l +
            (remoteS2[4]! * c5 + remoteS2[5]! * s5)
  let p6 := remoteS2[6]! * l^3 +
            (remoteS2[7]! * c2 + remoteS2[8]! * s2) * l^2 +
            (remoteS2[9]! * c4 + remoteS2[10]! * s4) * l +
            (remoteS2[11]! * c6 + remoteS2[12]! * s6)
  let b3 := (remoteS2[13]! * z1 + remoteS2[14]! * z2) * l +
            (remoteS2[15]! * c3 + remoteS2[16]! * s3)
  let b4 := remoteS2[17]! * l^2 +
            (remoteS2[18]! * c2 + remoteS2[19]! * s2) * l +
            (remoteS2[20]! * c4 + remoteS2[21]! * s4)
  let p7 := (remoteS3[0]! * z1 + remoteS3[1]! * z2) * l^3 +
            (remoteS3[2]! * c3 + remoteS3[3]! * s3) * l^2 +
            (remoteS3[4]! * c5 + remoteS3[5]! * s5) * l +
            (remoteS3[6]! * c7 + remoteS3[7]! * s7)
  let b5 := (remoteS3[8]! * z1 + remoteS3[9]! * z2) * l^2 +
            (remoteS3[10]! * c3 + remoteS3[11]! * s3) * l +
            (remoteS3[12]! * c5 + remoteS3[13]! * s5)
  (p5, p6, p7, b3, b4, b5)

-- Expected (x*g - y*f, f_x + g_y) at (1, t) for homogeneous degree m = 1..6, scaled by Mq.
def expected (m : Nat) (t : Int) : Int × Int :=
  let p := params[0]!
  let q := ((t * r - p) * (t * r - params[1]!) - params[3]! * r)^2 +
           (params[2]! * (t * r - p))^2
  let (P5, P6, P7, B3, B4, B5) := harmonics t
  let angular := match m with
    | 1 => 2 * (r - params[6]! * t^2) * (Mq / r)
    | 2 => 3 * (params[4]! + params[5]! * t + r * t^3) * (Mq / r)
    | 3 => -4 * q * (Mq / r^4)
    | 4 => 5 * P5 * (Mq / (del2Den * rRem * rq^5))
    | 5 => 6 * P6 * (Mq / (del2Den^2 * rRem * rq^6))
    | _ => 7 * P7 * (Mq / (del2Den^2 * del3Den * rRem * rq^7))
  let density := match m with
    | 1 => params[12]! * (Mq / (epsDen * r))
    | 2 => (params[7]! + params[8]! * t) * (Mq / (epsDen * r))
    | 3 => (params[9]! + params[10]! * t + params[11]! * t^2) * (Mq / (epsDen * r))
    | 4 => 5 * B3 * (Mq / (4 * epsDen * del2Den * rRem * rq^3))
    | 5 => 6 * B4 * (Mq / (5 * epsDen * del2Den^2 * rRem * rq^4))
    | _ => 7 * B5 * (Mq / (6 * epsDen * del2Den^2 * del3Den * rRem * rq^5))
  (angular, density)

def check (m : Nat) (t : Int) : Bool :=
  let sub := rationalTerms.filter fun (_, i, j, _) => i + j == m
  let sums := sub.map fun (n, i, j, a) =>
    let val := if n == 0 then -t^(j + 1) else t^j
    let dv := if n == 0 then Int.ofNat i * t^j else Int.ofNat j * t^(j - 1)
    (val * a, dv * a)
  ((sums.map (·.1)).sum, (sums.map (·.2)).sum) == expected m t

theorem coefficients :
    5 * sqrtDRat > rq ∧ 4 * sqrtDRat < rq ∧
    params[3]! * 10^632 > sqrtDRat^2 ∧
    params[3]! * 10^632 - sqrtDRat^2 < 10^362 ∧
    rationalTerms.length = 54 ∧
    (rationalTerms.map fun (n, i, j, _) => (n, i, j)).Nodup ∧
    (rationalTerms.filter fun (_, i, j, _) => i + j == 6).length = 14 ∧
    (rationalTerms.all fun (n, i, j, a) => decide (n < 2 ∧ 1 ≤ i + j ∧ i + j ≤ 6 ∧ a ≠ 0)) = true ∧
    ([1, 2, 3, 4, 5, 6].all fun m => ([0, 1, 2, 3, 4, 5, 6, 7].all (check m))) = true := by
  decide +kernel

end WitnessRational
