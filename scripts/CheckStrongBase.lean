import BoringMilliken.DefaultStrongBase

namespace BoringMilliken.StrongBaseExample
open LevelEvolution

/-- The selected tree starts above the ambient root and skips each even level. -/
def oddLevels (n : Nat) : Nat := 2 * n + 1

theorem oddLevels_strict : StrictMono oddLevels := by
  intro m n h
  change 2 * m + 1 < 2 * n + 1
  omega

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) :
    let S := O.defaultStrongVector B oddLevels oddLevels_strict
    let hs := O.defaultStrongVector_levels B oddLevels oddLevels_strict
    (O.strongEvolution B S oddLevels hs oddLevels_strict).width 0 = 1 :=
  O.strongEvolution_width_zero (O.defaultStrongVector B oddLevels oddLevels_strict)
    oddLevels (O.defaultStrongVector_levels B oddLevels oddLevels_strict) B oddLevels_strict

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) (n : Nat)
    (i : Fin ((O.strongEvolution B (O.defaultStrongVector B oddLevels oddLevels_strict) oddLevels
      (O.defaultStrongVector_levels B oddLevels oddLevels_strict) oddLevels_strict).width n))
    (v : (O.strongEvolution B (O.defaultStrongVector B oddLevels oddLevels_strict) oddLevels
      (O.defaultStrongVector_levels B oddLevels oddLevels_strict) oddLevels_strict).child n i) :
    let S := O.defaultStrongVector B oddLevels oddLevels_strict
    let hs := O.defaultStrongVector_levels B oddLevels oddLevels_strict
    let E := O.strongEvolution B S oddLevels hs oddLevels_strict
    let D := O.strongEvolutionParentEdges B S oddLevels hs oddLevels_strict
    D.parent n (E.target n i v) = i := by
  exact (O.strongEvolutionParentEdges B (O.defaultStrongVector B oddLevels oddLevels_strict)
    oddLevels (O.defaultStrongVector_levels B oddLevels oddLevels_strict) oddLevels_strict).parent_target n i v

example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem) (colour : O.BoringNode B → Bool) :
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels),
      let S := O.defaultStrongVector B levels hlevels
      let hs := O.defaultStrongVector_levels B levels hlevels
      let E := O.strongEvolution B S levels hs hlevels
      let D := O.strongEvolutionParentEdges B S levels hs hlevels
      let χ := O.defaultStrongEvolutionColour B levels hlevels (O.extendBoringNodeColour B colour)
      ∃ (m : Nat) (base : E.BoringRootTuple m) (c : Bool),
        RootTuple.HasHomogeneous E D m base χ 1 c :=
  O.exists_defaultStrongEvolution_homogeneous_boringColour B colour

end BoringMilliken.StrongBaseExample
