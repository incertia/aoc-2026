# Advent of Code 2026 in Lean

## 1

There are two main approaches here. One is to use a histogram. This results in
an `O(n)` approach. However, it is not that nice to write in a functional way.
Therefore, we just sort, which is `O(n log(n))`. With a dataset this small,
unless you are using a perfect hash function for the data (requires analyzing
the data and allocating just the right size), sorting likely has the better
runtime. We then use `splitBy`, `head`, and `length` to split the sorted list
into groups, and then obtain its run length encoding. With its run length
encoding we can sort for the most frequent (part A) or least frequent (part B)
numbers and multiply the top 3.

## 2

Map the characters `ROYGBV` to offsets `012345`. The distance travelled is just
`next - cur % 6`. To get the distance from `[0, 6)` to `[1, 6]`, we do `(next -
cur - 1) % 6 + 1`. Just add these together. This resolve part A. For part B, our
goal is to reverse sort the input to match the regex `R*V*B*G*Y*O*`. Again, we
can do some histogram shenanigans to not incur `O(n log(n))` but whatever the
input is small. To do this, we can promote `0` to `6` in the offset mapping and
this does not change anything in part A. Then a reverse sort and running part A
again yields the answer.

## 3

Build a set of points, and for every pair of distinct points check if the
oriented square exists. This ends up overcounting by a factor of 4 by checking
the following squares.

```
A ---- B      C ---- A      D ---- C      B ---- D
|      |      |      |      |      |      |      |
|      |      |      |      |      |      |      |
C ---- D      D ---- B      B ---- A      A ---- C
```

Filter by axis alignment for part A and don't for part B.

## 4

For each `n`, we iterate the string in residue classes mod `n` and determine if
we obtain a satisfactory grouping. We can improve the performance by short
circuiting when reordering the input, without explicitly constructing each
group. Additionally, residue classes with 1 character can never cause conflicts.

There are some additional gains to be made by noticing that divisors of
distances between unequal characters are also invalid, to further pre-filter the
search space. i.e. if we have the string `012345612345`, because `0 != 6`, the
distances 1, 2, 3, 6 would all be invalid since they necessarily place `0` and
`6` into the same group. This is a bit too involved to implement succinctly.

## 5

Pretty self explanatory, but don't get fooled by `Nat.toDigits` it takes the
base first so you want `Nat.toDigits 8 num` to translate `num` to octal (I spent
40 minutes trying to debug this, oops). It turns out that the optimization to
only explore new values is unnecessary, the code runs plenty fast without it
(measure by using `explore cmds reachable {}`).

## 6

For part A, we just keep removing the outer vertices until we are left with one,
which is the center.

For part B, it turns out running BFS x2 is enough to determine a coordinate
system. We brute force the required `D4` transform to correctly reorient our
randomized (`HashMet`/`HashSet` dependent ordering) and use the transformed
coords to find the answer.

## 7

What an absolute garbage problem. It is clear that the quality of Advent of Code
has gone down. Just plug everything into Z3 or roll your own Gauss-Jordan. At
least part A was initially somewhat ok by repeated inference.

```lean
private def KnownMap.reduce
    (km : KnownMap) (m : Map) :
    Bool × KnownMap := Id.run do
  let matcher1 (a : String.Slice × Location) :=
    if km.contains a.1 then none
    else match a with
    | (_, .exact _) => none
    | (s, .offset x v) => km[x]?.map (· + v) |>.map (s, ·)
    | (s, .between (x, y)) => do
      let x ← km[x]?
      let y ← km[y]?
      let z := x + y
      (s, (z.1 / 2, z.2 / 2))
  let matcher2 (a : String.Slice × Location) :=
    match a with
    | (_, .exact _) => none
    | (s, .offset x v) =>
      -- matcher 1 derived s from x
      -- matcher 2 derives x from s
      -- x + v = s
      if km.contains x then none
      else km[s]?.map (· - v) |>.map (x, ·)
    | (s, .between (x, y)) =>
      -- matcher 1 derived s from x and y
      -- matcher 2 will derive x from s and y
      if km.contains x then none
      else do
        let s ← km[s]?
        let y ← km[y]?
        some (x, s + s - y)
  let matcher3 (a : String.Slice × Location) :=
    match a with
    | (_, .exact _) => none
    | (_, .offset _ _) => none
    | (s, .between (x, y)) =>
      -- matcher 1 derived s from x and y
      -- matcher 2 derived x from s and y
      -- matcher 3 derives y from s and x
      if km.contains y then none
      else do
        let s ← km[s]?
        let x ← km[x]?
        some (y, s + s - x)
  let stage1 := m.iter.filterMap matcher1
  let stage2 := m.iter.filterMap matcher2
  let stage3 := m.iter.filterMap matcher3
  let mut modified := false
  let mut km := km
  for new in stage1 do
    km := km.insert new.1 new.2
    modified := true
  for new in stage2 do
    km := km.insert new.1 new.2
    modified := true
  for new in stage3 do
    km := km.insert new.1 new.2
    modified := true
  (modified, km)
```

Interestingly enough my input never triggered stage 2 or stage 3.

## 08

Why is this problem so much easier than day 6 or 7? 1 + 2 + 3 + ... obviously
leads to triangular numbers and the goal is to find the original source of the
`n`th character because part B is obviously going to look far into the future
with a setup this simple.

## 09

Part A is relatively simple. Follow the duduction directions from the problem.
Part B is a DSU (disjoint set union) knowledge check. A DSU is a collection of
uptrees that we can use to represent the circuit segments. In particular, a
closed circuit implies the board's DSU contains one set containing all the
traces. We then implement a standard backtracking solver. We first deduce all
forced positions, and then search the trace with the least possible options to
not blow up the recursion factor.

## 10

Very simple. Just use BFS and A\*. It is clear that the maximum single-actor
distance is consistent and thus admissible as a heuristic, so A\* will not
return the wrong answer.

## 11

Incredibly easy. Because the numbers are large we should represent preimages as
intervals so large amounts of consecutive numbers are compressed, but we should
be careful because there are adversarial inputs (sadly not tested).

```python
n = 1000 # ADJUST THIS
target = 2026

for i in reversed(range(n)):
    d = 2 ** (i + 1)
    k = target - d + 2
    print(f"acc = acc + {d} if acc < {k}")
```

The example above produces `2^1000` valid initial values in `2^1000` disjoint
intervals.

Because of that, we compress the interval information into an AVL type
`RangeTree`. This solution is much harder to come up with than the naive
interval joining of preimages.
