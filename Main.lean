import AOC

def main : IO Unit := do
  let input ← IO.FS.readFile "input/05.txt"
  IO.println $ P05.solveA input
  IO.println $ P05.solveB input
