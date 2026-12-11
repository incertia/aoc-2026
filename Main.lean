import AOC

def main : IO Unit := do
  let input ← IO.FS.readFile "input/10.txt"
  IO.println $ P10.solveA input
  IO.println $ P10.solveB input
