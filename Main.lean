import AOC

def main : IO Unit := do
  let input ← IO.FS.readFile "input/06.txt"
  IO.println $ P06.solveA input
  IO.println $ P06.solveB input
