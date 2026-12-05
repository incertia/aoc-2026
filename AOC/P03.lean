import Std.Data.HashSet

namespace P03

-- for some reason trying to extract the lambda out of chars makes lean explode
private def buildMap (input : String) : Std.HashSet (Int × Int) :=
  points.toHashSet
where
  lines := input.trimAscii.lines.zip ((0 : Int)...*).iter
  chars := lines.flatMap (fun (str, row) => (str.bytes.zip ((Std.Iter.repeat id row).zip ((0 : Int)...*).iter)))
  points := chars.filter (·.1 == '#'.toUInt8)
    |>.map (·.2)

-- we omit typing : Std.Iter (α × α) here because lean has to infer some state type for the iterator
private def pairs [BEq α] [Hashable α] (s : Std.HashSet α) :=
  s.iter
    |>.flatMap (fun x => (Std.Iter.repeat id x).zip s.iter)
    |>.filter (fun (x, y) => x != y)

private def axisAligned (vec : Int × Int) : Bool :=
  let (dx, dy) := vec
  dx == 0 ^^ dy == 0

local instance [Add α] [Add β] : Add (α × β) where
  add a b := (a.1 + b.1, a.2 + b.2)
local instance [Sub α] [Sub β] : Sub (α × β) where
  sub a b := (a.1 - b.1, a.2 - b.2)

private def isSquare (points : Std.HashSet (Int × Int)) (pair : (Int × Int) × (Int × Int)) : Bool :=
  let (p₁, p₂) := pair
  let v₁ := p₂ - p₁
  let v₂ := (v₁.2, -v₁.1)
  points.contains (p₁ + v₂) && points.contains (p₂ + v₂)

def solveA (input : String) : String :=
  let map := buildMap input
  let ans := pairs map
    |>.filter (fun (p₁, p₂) => axisAligned (p₂ - p₁))
    |>.filter (isSquare map)
    |>.length
  toString (ans / 4)
def solveB (input : String) : String :=
  let map := buildMap input
  let ans := pairs map
    |>.filter (isSquare map)
    |>.length
  toString (ans / 4)

end P03
