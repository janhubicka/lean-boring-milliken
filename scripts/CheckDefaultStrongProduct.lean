import BoringMilliken.DefaultStrongProduct

namespace BoringMilliken.DefaultStrongProductExample
open LevelEvolution

def evenLevels (n : Nat) : Nat := 2 * n + 2

theorem evenLevels_strict : StrictMono evenLevels := by
  intro m n h
  change 2 * m + 2 < 2 * n + 2
  omega

/-- In a two-coordinate forest with arbitrary ordered safety, the selected
root lies at ambient level two and every later gap has length one. -/
example (T : Forest 2) (O : OrderedForest T) (B : O.BoringSystem)
    (a : Fin (O.width 5)) (z : Fin (O.width 6))
    (hz : (O.strongBoundaryMap B (O.defaultStrongProduct B evenLevels evenLevels_strict)
      evenLevels (O.defaultStrongProduct_levels B evenLevels evenLevels_strict) 1 1 (by rfl)).endpoint a = some z) :
    ((O.toLevelEvolution B).tail 5).defaultPath a 1 = z := by
  simpa only [OrderedForest.strongGap, evenLevels, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] using
    O.defaultStrongProduct_boundary_default B evenLevels evenLevels_strict 1 a z hz

end BoringMilliken.DefaultStrongProductExample
