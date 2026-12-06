namespace P04

private def shuffleString (n : Nat) (s : Array Char) : List (List Char) := Id.run do
  if n ≤ 1 then return [s.filter (· ≠ '?') |>.toList]
  let chars := s
  let getChar (i : Nat) :=
    let c := chars[i]!
    if c == '?' then none else some c
  let group (r : Nat) :=
    let len := (chars.size - r + n - 1) / n
    List.range' r len n |>.filterMap getChar
  return group <$> List.range (min n chars.size)

private def allEqual [BEq α] (xs : List α) : Bool :=
  match xs[0]? with
  | none => true
  | some x => xs.all (· == x)

private def goodShuffle [BEq α] : (List (List α)) → Bool := flip List.all allEqual

private def minPrinter (input : String.Slice) : Nat := Id.run do
  let chars := input.chars.toArray
  for n in [1:chars.size] do
    if goodShuffle $ shuffleString n chars then return n
  return max 1 chars.size

def solveA (input : String) : String :=
  input.trimAscii.lines
  |>.map minPrinter
  |>.fold (· + ·) 0
  |> toString
def solveB (input : String) : String :=
  input.trimAscii.lines.joinString.toSlice
  |> minPrinter
  |> toString

private def goodShuffle' (n : Nat) (s : Array Char) : Bool := Id.run do
  let n := max 1 n
  for r in [0:min n (s.size - n)] do
    let mut seen := s[r]!
    let mut i := r
    while i < s.size do
      let c := s[i]!
      if c != '?' && c != seen then
        if seen != '?' then return false
        seen := c
      i := i + n
  return true

private def minPrinter' (input : String.Slice) : Nat := Id.run do
  let chars := input.chars.toArray
  for n in [1:chars.size] do
    if goodShuffle' n chars then return n
  return max 1 chars.size

def solveA' (input : String) : String :=
  input.trimAscii.lines
  |>.map minPrinter'
  |>.fold (· + ·) 0
  |> toString
def solveB' (input : String) : String :=
  input.trimAscii.lines.joinString.toSlice
  |> minPrinter'
  |> toString

end P04
