import AOC

def main : IO Unit := do
  let input ← IO.FS.readFile "input/09.txt"
  IO.println $ P09.solveA input
  IO.println $ P09.solveB input
