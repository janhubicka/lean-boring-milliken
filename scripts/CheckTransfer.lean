import BoringMilliken.DefaultStrongTransfer

namespace BoringMilliken.TransferExample
open LevelEvolution

def oddLevels (n : Nat) : Nat := 2 * n + 1

theorem oddLevels_strict : StrictMono oddLevels := by
  intro m n h
  change 2 * m + 1 < 2 * n + 1
  omega

/-- A selected path following the boundary at ambient level four is
completed to a full boring ambient family ending at level seven. -/
example (U : Milliken.AmbientTree) (O : OrderedForest (singletonForest U))
    (B : O.BoringSystem)
    (Q : ((O.strongEvolution B (O.defaultStrongVector B oddLevels oddLevels_strict) oddLevels
      (O.defaultStrongVector_levels B oddLevels oddLevels_strict) oddLevels_strict).tail 2).PathFamily)
    (hQ : Q.Boring (fun _ => True) 1) :
    let S := O.defaultStrongVector B oddLevels oddLevels_strict
    let hs := O.defaultStrongVector_levels B oddLevels oddLevels_strict
    let E := O.strongEvolution B S oddLevels hs oddLevels_strict
    let e := O.selectedSublevel S oddLevels 1
    ∃ P : ((O.toLevelEvolution B).tail 4).PathFamily, P.Boring (fun _ => True) 3 ∧
      ∀ (i : Fin (E.width 1)) (v : E.child 1 i),
        HEq (P.node (((O.toLevelEvolution B).tail 3).target 0 (e.index i) v) 3)
          ((O.selectedSublevel S oddLevels 3).index (Q.node (E.target 1 i v) 1)) := by
  simpa only [OrderedForest.strongGap, OrderedForest.strongOffset, oddLevels,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] using
    O.defaultStrongEvolution_fullLift_from_boundary B oddLevels oddLevels_strict 1 Q 1 hQ

end BoringMilliken.TransferExample

namespace BoringMilliken.TransferExample

/-- The same nontrivial gap construction works for two synchronized
strong trees, with no independence assumption on boring prescriptions. -/
example (T : Forest 2) (O : OrderedForest T) (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
    (hs : ∀ i, (S i).levels = oddLevels)
    (hbound : ∀ n, let h := OrderedForest.strongGap oddLevels n
      let hh := OrderedForest.strongGap_eq oddLevels oddLevels_strict n
      (O.strongBoundaryMap B S oddLevels hs n h hh).Boring B)
    (Q : ((O.strongEvolution B S oddLevels hs oddLevels_strict).tail 2).PathFamily)
    (hQ : Q.Boring (fun _ => True) 1) :
    let E := O.strongEvolution B S oddLevels hs oddLevels_strict
    let e := O.selectedSublevel S oddLevels 1
    ∃ P : ((O.toLevelEvolution B).tail 4).PathFamily, P.Boring (fun _ => True) 3 ∧
      ∀ (i : Fin (E.width 1)) (v : E.child 1 i),
        HEq (P.node (((O.toLevelEvolution B).tail 3).target 0 (e.index i) v) 3)
          ((O.selectedSublevel S oddLevels 3).index (Q.node (E.target 1 i v) 1)) := by
  simpa only [OrderedForest.strongGap, OrderedForest.strongOffset, oddLevels,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] using
    O.strongEvolution_fullLift_from_boundary B S oddLevels hs oddLevels_strict hbound 1 Q 1 hQ

end BoringMilliken.TransferExample
