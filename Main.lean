import AOC

def main : IO Unit := do
  let input ← IO.FS.readFile "input/11.txt"
  IO.println $ P11.solveA input
  IO.println $ P11.solveB input
