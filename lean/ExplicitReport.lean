import Explicit

def main : IO Unit := do
  IO.println "i\tj\treason"
  for ((a, i), (b, j)) in Fixed.pairs do
    let label := ["energy", "spatial", "invalid"][Fixed.kind a b]!
    IO.println s!"{i}\t{j}\t{label}"
