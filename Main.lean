import AOC

def main : IO Unit := do
  let input ← IO.FS.readFile "input/03.txt"
  IO.println $ P03.solveA input
  IO.println $ P03.solveB input
