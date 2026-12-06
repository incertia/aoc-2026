import Std.Data.HashMap
import Std.Data.HashSet
import Init.Data.Queue

namespace P06

private abbrev Graph := Std.HashMap Nat (Std.HashSet Nat)
private abbrev Plot := Std.HashMap (Int × Int) Nat

namespace Graph
private def insert (g : Graph) (x y : Nat) : Graph := Id.run do
  g
  |>.alter x (fun s => some $ s.getD {} |>.insert y)
  |>.alter y (fun s => some $ s.getD {} |>.insert x)

private def remove (g : Graph) (x : Nat) : Graph := Id.run do
  let mut g := g
  let toEdit := g.getD x {}
  g := g.erase x
  for y in toEdit do
    g := g.modify y (·.erase x)
  return g

private def build {α}
  [Std.Iterator α Id String.Slice]
  [Std.IteratorLoop α Id Id]
  (lines : Std.Iter (α := α) String.Slice) : Graph := Id.run do
  let mut g := Std.HashMap.emptyWithCapacity
  for line in lines do
    let a := (line.takeWhile (· != '-')).toNat!
    let bs := (line.dropWhile (· != '-')).drop 1
    for b in bs.split ',' do
      g := insert g a b.toNat!
  return g

private def distances (g : Graph) (n : Nat) : Std.HashMap Nat Nat := Id.run do
  let mut ds := {(n, 0)}
  let mut q : Std.Queue Nat := ∅
  q := q.enqueue n

  while !q.isEmpty do
    let (v, rest) := q.dequeue?.get!
    q := rest
    let d := ds[v]!
    for u in g[v]! do
      if !ds.contains u then
        ds := ds.insert u (d + 1)
        q := q.enqueue u

  return ds

private def coordinates (g : Graph) : Std.HashMap Nat (Int × Int) := Id.run do
  let #[p, a, q, _] := g.iter.filter (·.2.size == 2)
    |>.map (·.1)
    |>.toArray | unreachable!

  let da := g.distances a
  let b := if da[p]! ≤ da[q]! then p else q
  let db := g.distances b
  let l := da[b]!

  let mut result := Std.HashMap.emptyWithCapacity g.size
  for (v, d) in da do
    let x := (d + l - db[v]!) / 2
    let y := d - x
    result := result.insert v (↑x, ↑y)
  return result
end Graph

local instance [Add α] [Add β] : Add (α × β) where
  add a b := (a.1 + b.1, a.2 + b.2)
local instance [Sub α] [Sub β] : Sub (α × β) where
  sub a b := (a.1 - b.1, a.2 - b.2)

def solveA (input : String) : String := Id.run do
  let mut g := input.trimAscii.split '\n' |> Graph.build
  let size := g.size.sqrt
  assert! size * size == g.size
  while g.size ≠ 1 do
    for (v, _) in g.iter.filter (·.2.size != 4) do
      g := g.remove v
  g.iter.first?.get!.1 |> toString
def solveB (input : String) : String := Id.run do
  let mut g := input.trimAscii.split '\n' |> Graph.build
  let size := g.size.sqrt
  assert! size * size == g.size
  let coords := g.coordinates
  let o12 : Int × Int := (29, 59) - (47, 30)
  let o13 : Int × Int := (56, 35) - (47, 30)
  let a12 := coords[2]! - coords[1]!
  let a13 := coords[3]! - coords[1]!
  dbg_trace s!"{[o12, o13, a12, a13]}"
  let offset := ↑(47, 30) - coords[1]!
  let desired := coords[2026]! + offset
  desired |> toString

end P06
