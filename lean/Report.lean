import Pairs
open Separation

def main : IO Unit := do
  for ((a, i), (b, j)) in pairs bands.zipIdx do
    let label := ["gap", "touch", "rectangle", "scale", "remote", "invalid"][reason a b]!
    IO.println s!"{i + 1},{j + 1},{label}"
