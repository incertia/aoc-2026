import Std.Data.Iterators

namespace P08

-- [s+0:s+1] comes from [0:1]
-- [s+1:s+3] comes from [1:3]
-- [s+3:s+6] comes from [2:5]
-- [s+6:s+10] comes from [3:7]
-- [s+Tp:s+Tn] comes from [p:p+n]
-- here s = len, p + 1 = n, Tn = n (n + 1) / 2
private partial def sourceFor (len idx : Nat) : Nat :=
  if len ≤ 1 then 0
  else if idx < len then idx
  else
    let triIdx := idx - len
    let p := (Nat.sqrt (8 * triIdx + 1) - 1) / 2
    let sIdx := triIdx - (p * (p + 1)) / 2
    let reversed := p + p - sIdx
    sourceFor len reversed

private def find (s : String.Slice) (n : Nat) : Char :=
  let source := sourceFor s.positions.length n
  s.pos! ⟨source⟩ |>.get!

def solveA (input : String) : String := Id.run do
  let [a, b, c] := input.trimAscii.split '\n' |>.toList
    | unreachable!
  let [_, seed] := a.split Char.isWhitespace |>.toList
    | unreachable!
  let [_, _, start] := b.split Char.isWhitespace |>.toList
    | unreachable!
  let [_, _, length] := c.split Char.isWhitespace |>.toList
    | unreachable!
  let start := start.toNat! - 1
  let length := length.toNat!
  (start...(start+length)).iter.map (find seed) |>.fold String.push ""
def solveB (input : String) : String := Id.run do
  let [a, b, c] := input.trimAscii.split '\n' |>.toList
    | unreachable!
  let [_, seed] := a.split Char.isWhitespace |>.toList
    | unreachable!
  let [_, _, start] := b.split Char.isWhitespace |>.toList
    | unreachable!
  let [_, _, length] := c.split Char.isWhitespace |>.toList
    | unreachable!
  let start := start.toNat! - 1 + 100000000000000
  let length := length.toNat!
  (start...(start+length)).iter.map (find seed) |>.fold String.push ""

end P08
