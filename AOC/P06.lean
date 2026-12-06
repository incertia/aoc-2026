import Std.Data.HashMap
import Std.Data.HashSet
import Init.Data.Queue

namespace P06

private abbrev Graph := Std.HashMap Nat (Std.HashSet Nat)

namespace Graph
private def insert (g : Graph) (x y : Nat) : Graph := Id.run do
  g
  |>.alter x (some $ ·.getD {} |>.insert y)
  |>.alter y (some $ ·.getD {} |>.insert x)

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

private def distances
    (g : Graph) (n : Nat) : Std.HashMap Nat Nat := Id.run do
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

structure CoordCache where
  l : Nat
  da : Std.HashMap Nat Nat
  db : Std.HashMap Nat Nat
  deriving Inhabited

namespace CoordCache
private def lookup (c : CoordCache) (n : Nat) : Int × Int :=
  let da := c.da[n]!
  let db := c.db[n]!
  let x := (da + c.l - db) / 2
  let y := da - x
  (x, y)
end CoordCache

private def coordinates
    (g : Graph) : CoordCache := Id.run do
  let #[a, p, q, _] := g.iter.filter (·.2.size == 2)
    |>.map (·.1)
    |>.toArray | unreachable!

  let da := g.distances a
  let b := if da[p]! ≤ da[q]! then p else q
  let db := g.distances b
  let l := da[b]!

  return ⟨l, da, db⟩
end Graph

local instance [Add α] [Add β] : Add (α × β) where
  add a b := (a.1 + b.1, a.2 + b.2)
local instance [Sub α] [Sub β] : Sub (α × β) where
  sub a b := (a.1 - b.1, a.2 - b.2)

structure D4 where
  rot : Fin 4
  refl : Bool
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

namespace D4
private def identity : D4 := ⟨0, false⟩
private def rotate : D4 := ⟨1, false⟩
private def reflect : D4 := ⟨0, true⟩

instance : Mul D4 where
  mul a b :=
    ⟨a.rot + (if a.refl then -b.rot else b.rot),
     a.refl ^^ b.refl⟩

instance : OfNat D4 1 where
  ofNat := identity

private def inv (a : D4) : D4 :=
  ⟨if a.refl then a.rot else -a.rot, a.refl⟩

private def apply (a : D4) (p : Int × Int) : Int × Int :=
  let (x, y) := p
  let y := if a.refl then -y else y
  match a.rot.val with
  | 0 => (x, y)
  | 1 => (-y, x)
  | 2 => (-x, -y)
  | 3 => (y, -x)
  | _ => unreachable!
end D4

private def find_orientation
    (a b : (Int × Int) × (Int × Int)) : Option D4 := Id.run do
  let (a₀, a₁) := a
  let (b₀, b₁) := b
  for refl in [false, true] do
    for rot in List.finRange 4 do
      let t : D4 := ⟨rot, refl⟩
      if t.apply a₀ == b₀ && t.apply a₁ == b₁ then
        return some t
  return none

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
  let a12 := coords.lookup 2 - coords.lookup 1
  let a13 := coords.lookup 3 - coords.lookup 1
  let t := find_orientation (a12, a13) (o12, o13) |>.get!
  let transform p := t.apply p
  let offset := ↑(47, 30) - transform (coords.lookup 1)
  let desired := transform (coords.lookup 2026) + offset
  s!"{desired.1},{desired.2}"

end P06
