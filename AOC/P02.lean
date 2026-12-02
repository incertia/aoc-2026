import Std.Data.HashMap

namespace P02

private def indices : Std.HashMap Char Int :=
  {('r', 6), ('o', 1), ('y', 2), ('g', 3), ('b', 4), ('v', 5)}

private def accum (acc : Int × Int) (c : Char) :=
    let (total, offset) := acc;
    let cur := indices.get! c;
    (total + ((cur - offset - 1) % 6 + 1), cur)

def solveA (input : String) : String := toString ans.1
where
  ans := input.trimAscii.chars.fold accum (0, 0)

def solveB (input : String) : String := toString ans.1
where
  input' := input.trimAscii.chars.toList.mergeSort (indices[·]! ≥ indices[·]!)
  ans := input'.iter.fold accum (0, 0)

end P02
