import BoringMilliken.DefaultStrongReflect

namespace BoringMilliken.StrongReflectExample
open LevelEvolution

/-- The selected root is above the ambient root and each gap is nontrivial. -/
def oddLevels (n : Nat) : Nat := 2 * n + 1

theorem oddLevels_strict : StrictMono oddLevels := by
  intro m n h
  change 2 * m + 1 < 2 * n + 1
  omega

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) {x y : U} (hxy : x ≤ y) (hy : O.NodeBoring B y) :
    O.NodeBoring B x := O.nodeBoring_ancestor B hxy hy

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) (n : Nat)
    (j : Fin (O.selectedNodes (O.defaultStrongVector B oddLevels oddLevels_strict) oddLevels n).card) :
    let S := O.defaultStrongVector B oddLevels oddLevels_strict
    let hs := O.defaultStrongVector_levels B oddLevels oddLevels_strict
    let E := O.strongEvolution B S oddLevels hs oddLevels_strict
    O.NodeBoring B (O.defaultStrongEvolutionNode B oddLevels oddLevels_strict n j) ↔
      RootTuple.Boring E (fun _ => j) :=
  O.defaultStrongEvolution_nodeBoring_iff B oddLevels oddLevels_strict n j

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) (n : Nat)
    (x : (O.strongEvolution B (O.defaultStrongVector B oddLevels oddLevels_strict) oddLevels
      (O.defaultStrongVector_levels B oddLevels oddLevels_strict) oddLevels_strict).RootTuple n) :
    let E := O.strongEvolution B (O.defaultStrongVector B oddLevels oddLevels_strict) oddLevels
      (O.defaultStrongVector_levels B oddLevels oddLevels_strict) oddLevels_strict
    let r := O.defaultStrongEvolutionRoot B oddLevels oddLevels_strict
    RootTuple.Boring E x ↔ O.NodeBoring B (O.defaultStrongEvolutionNode B oddLevels oddLevels_strict n (x r)) :=
  O.defaultStrongEvolution_boring_iff_ambient B oddLevels oddLevels_strict n x

end BoringMilliken.StrongReflectExample
