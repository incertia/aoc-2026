import AOC

def main : IO Unit := do
  let input ← IO.FS.readFile "input/08.txt"
  IO.println $ P08.solveA input
  IO.println $ P08.solveB input
