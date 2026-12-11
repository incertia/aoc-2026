import Std.Data.HashSet

namespace P09

local instance [Add α] [Add β] : Add (α × β) where
  add a b := (a.1 + b.1, a.2 + b.2)

private abbrev Pos := Int × Int

inductive Dir where
  | up | down | left | right
  deriving Inhabited, BEq
namespace Dir
private def opp : Dir → Dir
  | .up => .down
  | .down => .up
  | .left => .right
  | .right => .left
private def delta : Dir → Pos
  | .up => (0, -1)
  | .down => (0, 1)
  | .left => (-1, 0)
  | .right => (1, 0)
end Dir

inductive Trace where
  | bad : Trace
  | dmg : Trace
  | vert : Trace
  | horz : Trace
  | topleft : Trace
  | topright : Trace
  | botleft : Trace
  | botright : Trace
  deriving Inhabited, BEq

namespace Trace
private def parse : Char → Trace
  | '#' => .bad
  | '.' => .dmg
  | '|' => .vert
  | '-' => .horz
  | 'F' => .topleft
  | '7' => .topright
  | 'L' => .botleft
  | 'J' => .botright
  | _ => unreachable!
private def directions : Trace → Option (Dir × Dir)
  | .vert => some (.up, .down)
  | .horz => some (.left, .right)
  | .topleft => some (.down, .right)
  | .topright => some (.down, .left)
  | .botleft => some (.up, .right)
  | .botright => some (.up, .left)
  | _ => none
private def cost : Trace → Nat
  | .bad | .dmg => 0
  | .vert => 2
  | .horz => 3
  | .topleft => 5
  | .topright => 7
  | .botleft => 11
  | .botright => 13
private def orientations : Array Trace :=
  #[.vert, .horz, .topleft, .topright, .botleft, .botright]
end Trace

-- disjoint set union
-- in particular we allocate for bad vertices, but ignore them in the DSU
private structure Dsu where
  width : Nat
  parents : Array Nat
  sizes : Array Nat
  total : Nat
  deriving Inhabited, BEq
namespace Dsu
private def index (d : Dsu) (pos : Pos) : Nat :=
  pos.2.toNat * d.width + pos.1.toNat
private def root (d : Dsu) (i : Nat) : Nat := Id.run do
  let mut i := i
  while d.parents[i]! != i do
    i := d.parents[i]!
  i
private def rootAt (d : Dsu) (pos : Pos) : Nat := d.root (d.index pos)
private def join (d : Dsu) (a b : Pos) : Dsu :=
  let ra := d.rootAt a; let rb := d.rootAt b
  if ra == rb then d
  else
    let (large, small) :=
      if d.sizes[ra]! >= d.sizes[rb]! then (ra, rb)
      else (rb, ra)
    let size := d.sizes[large]! + d.sizes[small]!
    -- structure update syntax
    { d with
      parents := d.parents.set! small large
      sizes := d.sizes.set! large size }

-- performs the DSU joins at pos with the connections given by t
private def joinTrace (d : Dsu) (pos : Pos) (t : Trace) : Dsu :=
  match t.directions with
  | some (a, b) => (d.join pos (pos + a.delta)).join pos (pos + b.delta)
  | none => d

-- the critical function
-- if two roots are unequal, then we cannot possibly form a cycle so we can join
-- otherwise, it woudld close the circuit and we need to check that it is the
-- last connection to be made (ra/rb contains the number of not bad vertices)
private def canJoin (d : Dsu) (a b : Pos) : Bool :=
  let ra := d.rootAt a; let rb := d.rootAt b
  ra != rb || d.sizes[ra]! == d.total
end Dsu

private abbrev Board := Array (Array Trace)
namespace Board
private def build (s : String.Slice) : Board :=
  s.split '\n'
  |>.map (· |>.chars.map Trace.parse |>.toArray)
  |>.toArray
private def dim (m : Board) : Nat × Nat := (m[0]!.size, m.size)
private def inBounds (m : Board) : Pos → Bool
  | (x, y) =>
    let (n, m) := m.dim
    x >= 0 && y >= 0 && x < n && y < m
private def get (m : Board) (pos : Pos) : Option Trace := do
  let x ← pos.1.toNat?; let y ← pos.2.toNat?
  let r ← m[y]?
  r[x]?
private def get! (m : Board) (pos : Pos) : Trace := m[pos.2.toNat]![pos.1.toNat]!

-- asks if a trace at a position connects in the specified direction
-- i.e. L connects upwards and to the right
private def connects (m : Board) (dir : Dir) (pos : Pos) : Option Bool :=
  if m.inBounds pos then match m.get! pos with
    | .dmg => none
    | t => match t.directions with
      | some (a, b) => dir == a || dir == b
      | none => false
  else false

-- asks if a trace has incoming connections in a direction
-- i.e. L has incoming from up and right
private def incoming (m : Board) (dir : Dir) (pos : Pos) : Option Bool :=
  m.connects dir.opp (pos + dir.delta)

-- the connections the trace at the position has
private def neighbors (m : Board) (pos : Pos) : Option (Pos × Pos) :=
  let (x, y) := pos
  let (u, d, l, r) := ((x, y - 1), (x, y + 1), (x - 1, y), (x + 1, y))
  match m.get! pos with
  | .vert => some (u, d)
  | .horz => some (l, r)
  | .topleft => some (d, r)
  | .topright => some (d, l)
  | .botleft => some (u, r)
  | .botright => some (u, l)
  | .bad | .dmg => none

-- for a given position, find the possible trace configurations that can satisfy
-- its known neighbor configuration
private def candidates (m : Board) (pos : Pos) : Array Trace :=
  let dirs : List Dir:= [.up, .down, .left, .right]
  let cs := dirs.map fun d => (d, m.incoming d pos)
  Trace.orientations.filter fun t =>
    cs.all fun (d, c) => match c with
      | none => true
      | some b => b == t.directions.any (fun (a₁, a₂) => d == a₁ || d == a₂)

-- deduces traces when only one trace satisfies the constraints
private def deriveAll? (m : Board) : Option Board := Id.run do
  let mut m := m
  let (dx, dy) := m.dim
  let mut changed := true
  while changed do
    changed := false
    for y in [0:dy] do
      for x in [0:dx] do
        if m[y]![x]! != .dmg then continue
        match m.candidates (x, y) with
        | #[] => return none
        | #[t] =>
          m := m.modify y (·.set! x t)
          changed := true
        | _ => ()
  some m
private def deriveAll! (m : Board) : Board := m.deriveAll?.get!

private def buildDsu (m : Board) : Option Dsu := Id.run do
  let (dx, dy) := m.dim
  let mut total := 0
  let mut d : Dsu := {
    width := dx
    parents := Array.range (dx * dy)
    sizes := Array.replicate (dx * dy) 1
    total := 0
  }
  for y in [0:dy] do
    for x in [0:dx] do
      let t := m[y]![x]!
      let pos : Pos := (↑x, ↑y)
      if t != .bad then total := total + 1
      if let some (a, b) := t.directions then
        if m.incoming a pos == some false || m.incoming b pos == some false then
          return none
        d := d.joinTrace pos t
  some { d with total := total }

-- given a locally compatible t, ensure t does not prematurely close the circuit
private def cycleCompatible (m : Board) (d : Dsu) (pos : Pos) (t : Trace) :
    Bool := match t.directions with
  | none => false
  | some (a, b) =>
    let qa := pos + a.delta; let qb := pos + b.delta
    let ka := m.get! qa != .dmg; let kb := m.get! qb != .dmg

    -- this is trivially true
    if ka && kb then true
    -- 
    else if ka then d.canJoin pos qb
    else if kb then d.canJoin pos qa
    else
      let ra := d.rootAt qa
      let rb := d.rootAt qb
      ra != rb || d.sizes[ra]! + 1 == d.total

-- candidates but augmented with Dsu
private def candidatesClosed (m : Board) (d : Dsu) (pos : Pos) : Array Trace :=
  (m.candidates pos).filter (m.cycleCompatible d pos)

-- checks if the board is a closed loop
private def isClosed (m : Board) : Bool := Id.run do
  let (dx, dy) := m.dim
  let mut start? := none
  let mut total := 0

  -- find a suitable start spot
  for y in [0:dy] do
    for x in [0:dx] do
      let t := m[y]![x]!
      if t == .dmg then return false
      if t != .bad then
        if start? == none then
          start? := some (↑x, ↑y)
        total := total + 1

  let some start := start? | return false
  let some (a, b) := m.neighbors start | return false
  let mut prev := start
  let mut cur := a

  -- walk the completed board
  for _ in [1:total] do
    if cur == start then return false
    let some (p, q) := m.neighbors cur | return false
    if prev != p && prev != q then return false
    let next := if prev == p then q else p
    prev := cur
    cur := next
  cur == start && prev == b

-- emulates deriveAll? (see propagate) but is augmented with DSU
-- in particular, it also selects the best candidate (pos, options) when
-- deriveAll? would terminate
private def deduceClosed (m : Board) (d : Dsu) :
    Option (Board × Dsu × Option (Nat × Nat × Array Trace)) := Id.run do
  let mut m := m; let mut d := d
  let (dx, dy) := m.dim
  let mut changed := true
  let mut best? := none
  while changed do
    changed := false
    best? := none
    let mut count := 7
    for y in [0:dy] do
      for x in [0:dx] do
        if m[y]![x]! != .dmg then continue
        match m.candidatesClosed d (x, y) with
        | #[] => return none
        | #[t] =>
          m := m.modify y (·.set! x t)
          d := d.joinTrace (x, y) t
          changed := true
        | ts =>
          if ts.size < count then
            best? := some (x, y, ts)
            count := ts.size
  some (m, d, best?)

-- recursive driver to search for a closed loop circuit
-- for each candidate returned by deduceClosed, we test if the searching with
-- the candidate is good
private partial def searchClosed (m : Board) (d : Dsu) :
    Option Board := do
  let (board, dsu, best?) ← m.deduceClosed d
  match best? with
  | none => if board.isClosed then board else none
  | some (x, y, ts) =>
    for t in ts do
      let next := board.modify y (·.set! x t)
      let nextDsu := dsu.joinTrace (x, y) t
      if let some solved := searchClosed next nextDsu then
        return solved
    none

private def deriveClosed (m : Board) : Option Board :=
  m.buildDsu.bind m.searchClosed

private def cost (m : Board) : Nat := Id.run do
  let (dx, dy) := m.dim
  let mut total := 0
  for y in [0:dy] do
    for x in [0:dx] do
      let scale := 1 + y + 1000 * x
      total := total + scale * (m.get! (x, y)).cost
  total
end Board

def solveA (input : String) : String := Id.run do
  let mut board := Board.build input.trimAscii |>.deriveAll!
  board.cost |> toString
def solveB (input : String) : String := Id.run do
  let mut board := Board.build input.trimAscii |>.deriveClosed
  board.get!.cost |> toString

end P09
