namespace P01

private def ansWith (cmp: Int → Int → Bool) (input : String) : String :=
  toString ans
where
  lines := String.Slice.toInt! <$> (input.trimAscii.split '\n').toList
  sorted := lines.mergeSort
  groups := sorted.splitBy (· == ·)
  heads := (fun x => (x.head!, x.length)) <$> groups
  sorted_heads := heads.mergeSort (cmp ·.2 ·.2)
  first_three := sorted_heads.take 3
  ans := ((·.1) <$> first_three).prod

def solveA : String → String := ansWith (· ≥ ·)
def solveB : String → String := ansWith (· ≤ ·)

end P01
