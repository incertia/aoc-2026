import Std.Data.HashMap

namespace P07

def _root_.Std.Iter.next? {α β : Type}
    [Std.Iterator α Id β]
    [Std.Iterators.Productive α Id]
    (it : Std.Iter (α := α) β) :
    Option (β × Std.Iter (α := α) β) :=
  match it.step with
  | .yield it' x _ => some (x, it')
  | .skip it' _ => it'.next?
  | .done _ => none
termination_by it.finitelyManySkips

private inductive Location where
  | exact : Rat × Rat → Location
  | offset : String.Slice → (Rat × Rat) → Location
  | between : String.Slice × String.Slice → Location
  deriving Inhabited

private def parseLine
    (line: String.Slice) :
    String.Slice × Location := Id.run do
  let words := line.split Char.isWhitespace |>.map toString |>.toList
  let parseVec (v : String.Slice) : Rat × Rat := (do
    let it := v.split ','
    let mut (x, it) ← it.next?
    let mut (y, _) ← it.next?
    if x.front == '+' then
      x := x.drop 1
    if y.front == '+' then
      y := y.drop 1
    some (Rat.ofInt x.toInt!, Rat.ofInt y.toInt!)
  ).get!
  match words with
  | name :: "is" :: "at" :: loc :: [] =>
    (name, Location.exact $ parseVec loc)
  | name :: "is" :: rel :: "from" :: ref :: [] =>
    (name, Location.offset ref $ parseVec rel)
  | name :: "is" :: "between" :: ref₁ :: "and" :: ref₂ :: [] =>
    (name, Location.between (ref₁, ref₂))
  | x => panic! s!"{x}"

private abbrev Env := Std.HashMap String.Slice Nat
private def Env.var (env : Env) (x : String.Slice) : Nat × Env :=
  match env[x]? with
  | some n => (n, env)
  | none =>
    let new := env.size
    (new, env.insert x new)

private def parseMatrix
    (input : String.Slice) :
    Env × Array (Array Rat) := Id.run do
  let equations := input.split '\n' |>.map parseLine |>.toArray

  let mut env : Env := ∅
  for (s, loc) in equations do
    (_, env) := env.var s
    match loc with
    | .exact _ => ()
    | .offset x _ => (_, env) := env.var x
    | .between (x, y) => do
      (_, env) := env.var x
      (_, env) := env.var y

  let n := env.size
  let mat := equations.map fun (s, loc) => Id.run do
    let s := env[s]!
    let mut row := Array.replicate (n + 2) (0 : Rat)

    match loc with
    | .exact (x, y) =>
      row := row.set! s 1
      row := row.set! n x
      row := row.set! (n + 1) y
    | .offset x v =>
      row := row.set! s 1
      row := row.modify env[x]! (·-1)
      row := row.set! n v.1
      row := row.set! (n + 1) v.2
    | .between (x, y) =>
      row := row.set! s 2
      row := row.modify env[x]! (·-1)
      row := row.modify env[y]! (·-1)
    row
  (env, mat)

private def gaussJordan
    (mat : Array (Array Rat)) (n : Nat) :
    Nat × Array (Array Rat) := Id.run do
  let mut mat := mat
  let rows := mat.size
  let cols := if mat.isEmpty then n else mat[0]!.size

  let mut r := 0
  for c in [0:n] do
    () ← do
      if r == rows then break
      let mut p := r
      while p < rows && mat[p]![c]! == 0 do
        p := p + 1
      if p == rows then continue
      mat := mat.swapIfInBounds r p

    let p := mat[r]![c]!
    let pr := mat[r]!.map (· / p)
    mat := mat.set! r pr

    for i in [0:rows] do
      if i == r then continue
      let mut row := mat[i]!
      let factor := row[c]!
      if factor == 0 then continue

      for j in [c:cols] do
        row := row.set! j (row[j]! - factor * pr[j]!)
      mat := mat.set! i row
    r := r + 1
  (r, mat)

private def find
    (mat : Array (Array Rat)) (i : Nat) :
    Option (Rat × Rat) := Id.run do
  for row in mat.iter do
    let n := row.size - 2
    if i ≥ n then return none
    if row[i]! != 1 then continue

    let mut unique := true
    for j in [0:n] do
      if j != i && row[j]! != 0 then
        unique := false
        break
    if unique then return some (row[n]!, row[n + 1]!)
  return none

def solveA (input : String) : String := Id.run do
  let (env, map) := parseMatrix input.trimAscii
  let n := env.size
  let (_, solved) := gaussJordan map n
  let i := env["SHOVEL".toSlice]!
  let ans := find solved i |>.get!
  s! "{ans.1},{ans.2}"
def solveB (input : String) : String := Id.run do
  let (env, map) := parseMatrix input.trimAscii
  let n := env.size
  let (_, solved) := gaussJordan map n
  let i := env["X".toSlice]!
  let ans := find solved i |>.get!
  s! "{ans.1},{ans.2}"

end P07
