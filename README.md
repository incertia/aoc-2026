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
