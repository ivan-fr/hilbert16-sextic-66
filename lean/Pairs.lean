import Input

namespace Separation
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

-- x and y in hundredths. The result is H multiplied by 100^4 * s^4.
def energy (x y : Int) : Int :=
  let s : Int := 10^90
  let p := params[0]!
  let k := params[1]!
  let g := params[2]!
  let d := params[3]!
  let u := params[4]!
  let v := params[5]!
  let b := params[6]!
  let a := y * s - p * x
  let q := a * (y * s - k * x) - d * s * x * x
  (10000 * (s * x * x - b * y * y) + 100 * (u * x^3 + v * x * x * y + s * y^3)) * s^3 -
    q^2 - (g * x * a)^2

-- Invert the quartic Bernstein evaluation matrix at i/4, clearing 36.
def edge (x y dx dy : Int) : Bool :=
  let a := energy x y
  let b := energy (x + dx) (y + dy)
  let c := energy (x + 2 * dx) (y + 2 * dy)
  let d := energy (x + 3 * dx) (y + 3 * dy)
  let e := energy (x + 4 * dx) (y + 4 * dy)
  [36 * a, -39 * a + 144 * b - 108 * c + 48 * d - 9 * e,
   26 * a - 128 * b + 240 * c - 128 * d + 26 * e,
   -9 * a + 48 * b - 108 * c + 144 * d - 39 * e, 36 * e].all (fun n => decide (0 ≤ n))

def boundary : Bool :=
  edge (-4) 0 0 3 && edge 4 0 0 3 && edge (-4) 12 2 0 &&
  edge (-4) 0 1 0 && edge 0 0 1 0 &&
  decide ((0 : Int) < 5 ∧ 5 < 7 ∧ 7 < 12 ∧ 12 < 85 ∧ 85 < 150)

theorem rectangle : boundary = true := by decide +kernel

structure Band where
  family : Nat
  lo : Int
  hi : Int

def brackets (f : Nat) : List (Int × Int) → List Band
  | a :: b :: xs => ⟨f, a.1, b.1⟩ :: brackets f (b :: xs)
  | _ => []

def inner : List Band := levels.zipIdx.flatMap fun (xs, f) => brackets f xs

-- Open Scale-2 brackets in X (scaled by 100 * 10^100):
--   Inner (family 5): h2 * (rn +- 1)/100
--   Outer (family 6): X in (3.2e16, 1.0e17)
def outerS2 : List Band :=
  let h2 := remoteS2[22]!
  (rootsS2.map fun rn => ⟨5, (rn - 1) * h2, (rn + 1) * h2⟩) ++
  [⟨6, 32000000000000000 * 10^102, 100000000000000000 * 10^102⟩]

-- Open Scale-3 brackets in X (family 7, scaled by 100 * 10^100): h3 * (rn +- 1)/100
def outerS3 : List Band :=
  let h3 := remoteS3[14]!
  rootsS3.map fun rn => ⟨7, (rn - 1) * h3, (rn + 1) * h3⟩

def bands : List Band := inner ++ outerS2 ++ outerS3

def pairs : List (Band × Nat) → List ((Band × Nat) × (Band × Nat))
  | [] => []
  | a :: rest => rest.map (fun b => (a, b)) ++ pairs rest

def scaleOf (f : Nat) : Nat :=
  if f < 5 then 1 else if f < 7 then 2 else 3

-- Separation classes:
--   0 = gap (fixed-fixed disjoint energy)
--   1 = touch (fixed-fixed adjacent shared level)
--   2 = rectangle (Pocket vs Outer separated by barrier rectangle)
--   3 = scale (cross-scale: S1-S2, S1-S3, or S2-S3)
--   4 = remote (same remote scale S2-S2 or S3-S3 disjoint energy)
--   5 = invalid
def reason (a b : Band) : Nat :=
  let sa := scaleOf a.family
  let sb := scaleOf b.family
  if sa ≠ sb then 3
  else if sa ≥ 2 then
    if a.hi < b.lo ∨ b.hi < a.lo then 4 else 5
  else if a.hi < b.lo ∨ b.hi < a.lo then 0
  else if a.hi = b.lo ∨ b.hi = a.lo then 1
  else if a.family = 0 ∧ b.family = 1 ∧ a.hi < 0 ∧ b.hi < 0 then 2
  else 5

def codes : List Nat := (pairs bands.zipIdx).map fun ((a, _), (b, _)) => reason a b

theorem classification :
    bands.length = 66 ∧ bands.all (fun a => decide (a.lo < a.hi)) = true ∧
    codes.length = 2145 ∧ codes.count 0 = 381 ∧ codes.count 1 = 44 ∧
    codes.count 2 = 10 ∧ codes.count 3 = 1388 ∧ codes.count 4 = 322 ∧
    codes.all (· < 5) = true := by decide +kernel

theorem pairCertificate : boundary = true ∧ codes.all (· < 5) = true :=
  ⟨rectangle, classification.2.2.2.2.2.2.2.2⟩

end Separation
