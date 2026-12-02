import AOC

def main : IO Unit := do
  let input ← IO.FS.readFile "input/02.txt"
  IO.println $ P02.solveA input
  IO.println $ P02.solveB input
