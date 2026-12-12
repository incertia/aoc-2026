namespace P11
private inductive Cond where
  | lt : Int → Cond
  | gt : Int → Cond
  deriving Repr, Inhabited
namespace Cond
private def parse (s : String.Slice) : Option Cond :=
  if s.isEmpty then none
  else
    -- " if acc "
    let s := s.drop 8
    let n := (s.drop 2).toInt!
    match s.front with
    | '<' => some (.lt n)
    | '>' => some (.gt n)
    | _ => unreachable!
private def eval (c : Cond) (acc : Int) : Bool :=
  match c with
  | .lt n => acc < n
  | .gt n => acc > n
end Cond

private inductive RangeTree where
  | empty
  | leaf (lo hi : Int)
  | node
      (lo hi shift : Int)
      (height count : Nat)
      (rev : Bool)
      (l r : RangeTree)
  deriving Inhabited

namespace RangeTree
private def height : RangeTree → Nat
  | .empty => 0
  | .leaf .. => 1
  | .node _ _ _ h .. => h
private def cardinality : RangeTree → Nat
  | .empty => 0
  | .leaf lo hi => (hi - lo + 1).toNat
  | .node _ _ _ _ c .. => c
private def bounds : RangeTree → Int × Int
  | .empty => (0, -1)
  | .leaf lo hi => (lo, hi)
  | .node lo hi .. => (lo, hi)
private def branch (l r : RangeTree) : RangeTree :=
  match l, r with
  | .empty, _ => r
  | _, .empty => l
  | _, _ => .node
    l.bounds.1 r.bounds.2 0
    (max l.height r.height + 1)
    (l.cardinality + r.cardinality)
    false l r
private def affine (t : RangeTree) (rev : Bool) (shift : Int) : RangeTree :=
  if !rev && shift == 0 then t
  else match t with
    | .empty => .empty
    | .leaf lo hi =>
      if rev then .leaf (shift - hi) (shift - lo)
      else .leaf (lo + shift) (hi + shift)
    | .node lo hi s h c v l r =>
      if rev then
        .node (shift - hi) (shift - lo) (shift - s) h c (!v) l r
      else
        .node (lo + shift) (hi + shift) (s + shift) h c v l r
private def translate (t : RangeTree) (n : Int) : RangeTree := t.affine false n
private def reflect (t : RangeTree) (n : Int) : RangeTree := t.affine true n
private def children : RangeTree → RangeTree × RangeTree
  | .node _ _ s _ _ rev l r =>
    if rev then (r.reflect s, l.reflect s)
    else (l.translate s, r.translate s)
  | _ => unreachable!
private def balance (l r : RangeTree) : RangeTree :=
  if l.height > r.height + 1 then
    let (ll, lr) := l.children
    if ll.height ≥ lr.height then branch ll (branch lr r)
    else
      let (lrl, lrr) := lr.children
      branch (branch ll lrl) (branch lrr r)
  else if r.height > l.height + 1 then
    let (rl, rr) := r.children
    if rr.height ≥ rl.height then branch (branch l rl) rr
    else
      let (rll, rlr) := rl.children
      branch (branch l rll) (branch rlr rr)
  else branch l r
private partial def join (l r : RangeTree) : RangeTree :=
  match l, r with
  | .empty, _ => r
  | _, .empty => l
  | _, _ =>
    if l.height > r.height + 1 then
      let (ll, lr) := l.children
      balance ll (join lr r)
    else if r.height > l.height + 1 then
      let (rl, rr) := r.children
      balance (join l rl) rr
    else branch l r
private partial def split (t : RangeTree) (k : Int) : RangeTree × RangeTree :=
  match t with
  | .empty => (.empty, .empty)
  | _ =>
    let (lo, hi) := t.bounds
    if k ≤ lo then (.empty, t)
    else if hi < k then (t, .empty)
    else match t with
      | .leaf a b => (.leaf a (k - 1), .leaf k b)
      | .node .. =>
        let (l, r) := t.children
        if k ≤ r.bounds.1 then
          let (a, b) := l.split k
          (a, join b r)
        else
          let (a, b) := r.split k
          (join l a, b)
      | .empty => unreachable!
private partial def edge (t : RangeTree) (last : Bool) : Int × Int :=
  match t with
  | .leaf lo hi => (lo, hi)
  | .node .. =>
    let (l, r) := t.children
    edge (if last then r else l) last
  | .empty => unreachable!
private def concat (l r : RangeTree) : RangeTree :=
  match l, r with
  | .empty, _ => r
  | _, .empty => l
  | _, _ =>
    if l.bounds.2 + 1 == r.bounds.1 then
      let (a, _) := l.edge true
      let (_, b) := r.edge false
      let (l, _) := l.split a
      let (_, r) := r.split (b + 1)
      join (join l (.leaf a b)) r
    else join l r
end RangeTree

private inductive Inst where
  | add : Int → Option Cond → Inst
  | sub : Int → Option Cond → Inst
  deriving Repr, Inhabited
namespace Inst
private def parse (s : String.Slice) : Inst :=
  -- "acc = "
  let s := s.drop 6
  let add := s.front == 'a'
  -- "acc + "
  let s := if add then s.drop 6 else s
  let n := (s.takeWhile (· != ' ')).toInt!
  let rest := s.dropWhile (· != ' ')
  if add then .add n (Cond.parse rest)
  -- " - acc"
  else .sub n (Cond.parse (rest.drop 6))
private def eval (i : Inst) (acc : Int) : Int :=
  match i with
  | .add n c => if c.all (·.eval acc) then acc + n else acc
  | .sub n c => if c.all (·.eval acc) then n - acc else acc
private def preimages (i : Inst) (cur : RangeTree) : RangeTree :=
  let (active, cond) := match i with
    | .add n c => (cur.translate (-n), c)
    | .sub n c => (cur.reflect n, c)
  match cond with
  | none => active
  | some (.lt k) => RangeTree.concat (active.split k).1 (cur.split k).2
  | some (.gt k) => RangeTree.concat (cur.split (k + 1)).1 (active.split (k + 1)).2
end Inst

private abbrev Input := Array Inst
private def Input.eval (input : Input) (acc : Int) : Int :=
  input.foldl (fun acc i => i.eval acc) acc
private def Input.preimages (input : Input) (target : Int) : RangeTree :=
  input.foldr (fun i cur => i.preimages cur) (.leaf target target)

def solveA (input : String) : String :=
  let insts : Input := input.lines.map Inst.parse |>.toArray
  insts.eval 2026 |> toString
def solveB (input : String) : String :=
  let insts : Input := input.lines.map Inst.parse |>.toArray
  insts.preimages 2026 |>.cardinality |> toString
end P11
