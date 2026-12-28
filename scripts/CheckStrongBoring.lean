import BoringMilliken.DefaultStrongChild

namespace BoringMilliken.StrongBoringExample
open LevelEvolution

/-- A nonzero root level and nontrivial gaps. -/
def oddLevels (n : Nat) : Nat := 2 * n + 1

theorem oddLevels_strict : StrictMono oddLevels := by
  intro m n h
  change 2 * m + 1 < 2 * n + 1
  omega

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) (x : U) (hx : O.NodeBoring B x) :
    let F := ((O.toLevelEvolution B).tail 0).tail (U.level x)
    O.NodeBoring B ((O.enum (0 + (U.level x + 3))
      (F.defaultPathFamily.node (O.nodeIndex B x) 3)).2.1) := by
  let F := ((O.toLevelEvolution B).tail 0).tail (U.level x)
  exact O.nodeBoring_of_boring_path B x 3 F.defaultPathFamily hx
    (F.defaultPathFamily_boring (fun a => a = O.nodeIndex B x) 3)

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) (n : Nat)
    (x : (O.strongEvolution B (O.defaultStrongVector B oddLevels oddLevels_strict) oddLevels
      (O.defaultStrongVector_levels B oddLevels oddLevels_strict) oddLevels_strict).BoringRootTuple n) :
    O.NodeBoring B (O.defaultStrongEvolutionNode B oddLevels oddLevels_strict n
      (x.1 (O.defaultStrongEvolutionRoot B oddLevels oddLevels_strict))) :=
  O.defaultStrongEvolution_boringTuple_node B oddLevels oddLevels_strict n x

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) (colour : O.BoringNode B → Bool) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels),
      let S := O.defaultStrongVector B levels hlevels
      let hs := O.defaultStrongVector_levels B levels hlevels
      let E := O.strongEvolution B S levels hs hlevels
      let D := O.strongEvolutionParentEdges B S levels hs hlevels
      let χ := O.defaultStrongBoringColour B levels hlevels colour
      ∃ (m : Nat) (base : E.BoringRootTuple m) (c : Bool),
        RootTuple.HasHomogeneous E D m base χ 1 c :=
  O.exists_defaultStrongEvolution_boring_homogeneous B colour

end BoringMilliken.StrongBoringExample
