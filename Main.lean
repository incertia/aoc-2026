import AOC

def main : IO Unit := do
  let input ← IO.FS.readFile "input/04.txt"
  IO.println $ P04.solveA' input
  IO.println $ P04.solveB' input
