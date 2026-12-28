import BoringMilliken.DefaultStrongLiftPaths

namespace BoringMilliken.StrongLiftExample
open LevelEvolution

/-- The selected root lies above the ambient root; consecutive selected
levels are separated by an intermediate ambient level. -/
def oddLevels (n : Nat) : Nat := 2 * n + 1

theorem oddLevels_strict : StrictMono oddLevels := by
  intro m n h
  change 2 * m + 1 < 2 * n + 1
  omega

/-- Lift two selected gaps starting at selected level one, with all selected
source nodes active. The ambient paths run from ambient level three to seven. -/
example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem)
    (Q : ((O.strongEvolution B (O.defaultStrongVector B oddLevels oddLevels_strict) oddLevels
      (O.defaultStrongVector_levels B oddLevels oddLevels_strict) oddLevels_strict).tail 1).PathFamily)
    (hQ : Q.Boring (fun _ => True) 2) :
    let S := O.defaultStrongVector B oddLevels oddLevels_strict
    let hs := O.defaultStrongVector_levels B oddLevels oddLevels_strict
    let E := O.strongEvolution B S oddLevels hs oddLevels_strict
    let F := (O.toLevelEvolution B).tail (oddLevels 1)
    let e := O.selectedSublevel S oddLevels 1
    let A : Fin (F.width 0) → Prop := fun a => ∃ (i : Fin ((E.tail 1).width 0)), e.index i = a
    ∃ P : F.PathFamily, P.Boring A 4 ∧
      ∀ (i : Fin ((E.tail 1).width 0)), HEq (P.node (e.index i) 4) ((O.selectedSublevel S oddLevels 3).index (Q.node i 2)) := by
  dsimp only
  obtain ⟨P, hP, hend⟩ :=
    O.defaultStrongEvolution_lift_paths B oddLevels oddLevels_strict 1 Q (fun _ => True) 2 hQ
  refine ⟨P, ?_, ?_⟩
  · simpa only [true_and, OrderedForest.strongOffset, oddLevels, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] using hP
  · intro i
    exact hend i trivial

end BoringMilliken.StrongLiftExample
