import Std.Data.HashSet

namespace P05

private inductive Cmd : Type u where
  | key : Nat → Cmd
  | mul : Nat → Cmd
  | div : Nat → Cmd
  | change : Nat → Nat → Cmd
  | oct : Cmd
  | bksp : Cmd
  deriving Inhabited

instance : ToString Cmd where
  toString
    | .oct        => "[oct]"
    | .bksp       => "[bksp]"
    | .key n      => s!"[{n}]"
    | .change a b => s!"[{a}->{b}]"
    | .mul n      => s!"[*{n}]"
    | .div n      => s!"[/{n}]"

private def interpret (cmd : Cmd) (state : Nat) : Nat := match cmd with
  | .key x => state * 10 + x
  | .mul x => state * x
  | .div x => state / x
  | .change x y =>
    toString state |>.replace (toString x) (toString y) |> String.toNat!
  | .oct => state |> Nat.toDigits 8 |> String.ofList |> String.toNat!
  | .bksp => state / 10
private def interpret' (cmd : Cmd) (state : Nat) : Nat :=
  let newState := interpret cmd state
  if newState > 9999 then state else newState
private def step (cmds : Array Cmd) (xs : Std.HashSet Nat) := Id.run do
  let mut results := Std.HashSet.emptyWithCapacity
  for cmd in cmds do
    for x in xs do
      results := results.insert (interpret cmd x)
  return xs.union results
private def explore (cmds : Array Cmd) (xs : Std.HashSet Nat) (seen : Std.HashSet Nat) : Std.HashSet Nat := Id.run do
  let mut results := Std.HashSet.emptyWithCapacity xs.size
  let explore := xs \ seen
  for cmd in cmds do
    for x in explore do
      results := results.insert (interpret' cmd x)
  return xs.union results

private def dropBrackets (s : String.Slice) : String.Slice :=
  s.drop 1 |>.dropEnd 1
private def parseCmd (s : String.Slice) : Cmd :=
  let positions := s.positions
  if s == "oct" then Cmd.oct
  else if s == "bksp" then Cmd.bksp
  else if positions.length == 1 then Cmd.key (s.front.toNat - '0'.toNat)
  else if positions.length == 4 then Cmd.change (s.front.toNat - '0'.toNat) (s.back.toNat - '0'.toNat)
  else match s.front with
  | '*' => Cmd.mul (s.back.toNat - '0'.toNat)
  | '/' => Cmd.div (s.back.toNat - '0'.toNat)
  | _ => unreachable!

def solveA (input : String) : String :=
  let strs := input.trimAscii.split Char.isWhitespace
  let cmds := strs.map (parseCmd ∘ dropBrackets) |>.toArray
  {0} |> step cmds |> step cmds |> step cmds |>.iter.fold (·+·) 0 |> toString
def solveB (input : String) : String := Id.run do
  let strs := input.trimAscii.split Char.isWhitespace
  let cmds := strs.map (parseCmd ∘ dropBrackets) |>.toArray
  let mut prev := {}
  let mut reachable := {0}
  while prev != reachable do
    let new_reachable := explore cmds reachable prev
    prev := reachable
    reachable := new_reachable
  reachable.iter.fold (·+·) 0 |> toString

end P05
