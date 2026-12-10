import AOC

def main : IO Unit := do
  let input ← IO.FS.readFile "input/07.txt"
  IO.println $ P07.solveA input
  IO.println $ P07.solveB input
