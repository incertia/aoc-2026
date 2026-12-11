import Batteries.Data.BinaryHeap
import Std.Data.HashMap
import Std.Data.HashSet

private abbrev BinHeap := Batteries.BinaryHeap
namespace BinHeap
export Batteries.BinaryHeap (singleton insert extractMax size)
end BinHeap

private abbrev Pos := Nat × Nat

namespace P10
private structure SearchNode where
  actors : Array Pos
  cost : Nat
  estimate : Nat

private instance : Ord SearchNode where
  compare a b :=
    match compare (b.cost + b.estimate) (a.cost + a.estimate) with
    | .eq => compare a.cost b.cost
    | ord => ord

private abbrev Input := Array (Array Char)
namespace Input
private def build (input : String.Slice) : Input :=
  input.lines.map (·.chars.toArray) |>.toArray
end Input

private abbrev Graph := Std.HashMap Pos (Std.HashSet Pos)
namespace Graph
private def component (g : Graph) (start : Pos) : Graph := Id.run do
  let mut component : Graph := {}
  let mut stack := #[start]
  while !stack.isEmpty do
    let a := stack.back!
    stack := stack.pop
    if component.contains a then continue
    let adj := g[a]!
    component := component.insert a adj
    for b in adj do
      unless component.contains b do
        stack := stack.push b
  component
private def step? (g : Graph) (a : Pos) (d : Int × Int) : Option Pos := do
  let x := ↑a.1 + d.1
  let y := ↑a.2 + d.2
  if x < 0 || y < 0 then none
  else
    let b := (x.toNat, y.toNat)
    if g[a]!.contains b then b else none
end Graph

private structure PathNode where
  cost : Nat
  actors : Std.HashSet Pos

private instance : Ord PathNode where
  compare a b := compare b.cost a.cost

private def stateKey (actors : Array Pos) : Array Pos :=
  actors.mergeSort fun a b =>
      a.1 < b.1 || (a.1 == b.1 && a.2 <= b.2)

structure Maze where
  graph : Graph
  inits : Std.HashSet Pos
  goals : Std.HashSet Pos
  deriving Inhabited

structure Submaze where
  graph : Graph
  init : Pos
  goal : Pos
  deriving Inhabited

namespace Maze
private def fromInput (i : Input) : Maze := Id.run do
  let (dx, dy) := (i[0]!.size, i.size)
  let tile? (p : Pos) :=
    let (x, y) := p
    if x < dx && y < dy then
      let t := i[y]![x]!
      if t == '#' then none
      else some t
    else none
  let mut inits : Std.HashSet Pos := ∅
  let mut goals : Std.HashSet Pos := ∅
  let mut g : Graph := ∅

  let tryConnect (g : Graph) (a b : Pos) : Graph :=
    match (tile? a, tile? b) with
    | (some _, some _) => g
      |>.alter a (fun s => s.getD {} |> insert b |> some)
      |>.alter b (fun s => s.getD {} |> insert a |> some)
    | _ => g

  for y in [0:dy] do
    for x in [0:dx] do
      let t := tile? (x, y)
      if let some t := t then
        g := g.insertIfNew (x, y) ∅
        g := tryConnect g (x, y) (x + 1, y)
        g := tryConnect g (x, y) (x, y + 1)
        if t == '@' then
          inits := inits.insert (x, y)
        else if t == 'S' then
          goals := goals.insert (x, y)
  ⟨g, inits, goals⟩
private def split (m : Maze) : Array Submaze :=
  m.inits.toArray.map fun init =>
    let graph := m.graph.component init
    let goal := (m.goals.toArray.find? graph.contains).get!
    ⟨graph, init, goal⟩
end Maze

namespace Submaze
private def pathfind? (m : Submaze) : Option Nat := Id.run do
  let mut cur := #[m.init]
  let mut seen : Std.HashSet Pos := {m.init}
  let mut cost := 0
  while !cur.isEmpty do
    let mut next := #[]
    for a in cur do
      if a == m.goal then return some cost
      for b in m.graph[a]! do
        unless seen.contains b do
          seen := seen.insert b
          next := next.push b
    cur := next
    cost := cost + 1
  none
private def distances (m : Submaze) : Std.HashMap Pos Nat := Id.run do
  let mut dist : Std.HashMap Pos Nat := ∅
  dist := dist.insert m.goal 0
  let mut cur := #[m.goal]
  let mut cost := 0
  while !cur.isEmpty do
    let mut next := #[]
    for a in cur do
      for b in m.graph[a]! do
        unless dist.contains b do
          dist := dist.insert b (cost + 1)
          next := next.push b
    cur := next
    cost := cost + 1
  dist
end Submaze

-- A*
private def pathfindParallel? (ms : Array Submaze) : Option Nat := Id.run do
  let graphs := ms.map (·.graph)
  let inits := ms.map (·.init)
  let goals := ms.map (·.goal)
  let dists := ms.map Submaze.distances
  let dirs : Array (Int × Int) := #[(1, 0), (-1, 0), (0, 1), (0, -1)]
  let h (actors : Array Pos) : Nat := dists.iter.zip actors.iter
    |>.fold (fun h (dist, a) => max h dist[a]!) 0
  let mut q := BinHeap.singleton (⟨inits, 0, h inits⟩ : SearchNode)
  let mut best := Std.HashMap.emptyWithCapacity.insert inits 0

  while q.size > 0 do
    let (node?, rest) := q.extractMax
    q := rest
    let some node := node? | break
    if node.cost > best[node.actors]! then continue
    if node.actors == goals then return some node.cost
    let cost := node.cost + 1
    for d in dirs do
      let as := node.actors.mapIdx fun i a => (graphs[i]!.step? a d).getD a
      if let some old := best[as]? then
        if old <= cost then continue
      best := best.insert as cost
      q := q.insert ⟨as, cost, h as⟩
  none

def solveA (input : String) : String := Id.run do
  let mazes := input.split "\n\n"
  |>.map Input.build
  |>.map Maze.fromInput
  |>.map Maze.split
  let infos := mazes.map (·.map Submaze.pathfind? |>.map (·.get!)) |>.toArray
  infos.map (·.foldl (·+·) 0) |>.foldl (·*·) 1 |> toString
def solveB (input : String) : String := Id.run do
  let mazes := input.split "\n\n"
  |>.map Input.build
  |>.map Maze.fromInput
  |>.map Maze.split
  let infos := mazes.map pathfindParallel? |>.map (·.get!) |>.toArray
  infos.foldl (·*·) 1 |> toString
end P10
