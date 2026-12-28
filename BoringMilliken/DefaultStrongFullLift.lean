import BoringMilliken.NodeBoringIndex
import BoringMilliken.StrongFullLift

/-! # Completing a selected-tree lift on the ambient source level -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

/-- A full boring selected path family lifts and then safely completes to a
full boring ambient path family, retaining every selected endpoint. -/
theorem defaultStrongEvolution_fullLift (levels : Nat → Nat) (hlevels : StrictMono levels)
    (s : Nat)
    (Q : ((O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).tail s).PathFamily)
    (h : Nat) (hQ : Q.Boring (fun _ => True) h) :
    let S := O.defaultStrongVector B levels hlevels
    let F := (O.toLevelEvolution B).tail (levels s)
    let e := O.selectedSublevel S levels s
    ∃ P : F.PathFamily, P.Boring (fun _ => True) (strongOffset levels s h) ∧
      ∀ i, HEq (P.node (e.index i) (strongOffset levels s h))
        ((O.selectedSublevel S levels (s + h)).index (Q.node i h)) := by
  exact O.strongEvolution_fullLift B (O.defaultStrongVector B levels hlevels) levels
    (O.defaultStrongVector_levels B levels hlevels) hlevels
    (fun n => O.defaultStrongTree_boundary_boring B levels hlevels n) s Q h hQ

/-- Precompose a lifted selected path family with the preceding boring
boundary map and safely complete it on the entire ambient source level.
For every selected parent and every one of its ambient immediate children,
the resulting ambient endpoint is the selected path's endpoint. -/
theorem defaultStrongEvolution_fullLift_from_boundary (levels : Nat → Nat) (hlevels : StrictMono levels)
    (m : Nat)
    (Q : ((O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).tail (m + 1)).PathFamily)
    (h : Nat) (hQ : Q.Boring (fun _ => True) h) :
    let S := O.defaultStrongVector B levels hlevels
    let hs := O.defaultStrongVector_levels B levels hlevels
    let E := O.strongEvolution B S levels hs hlevels
    let F := (O.toLevelEvolution B).tail (levels m + 1)
    let e := O.selectedSublevel S levels m
    let gap := strongGap levels m
    let off := strongOffset levels (m + 1) h
    ∃ P : F.PathFamily, P.Boring (fun _ => True) (gap + off) ∧
      ∀ (i : Fin ((O.strongEvolution B S levels hs hlevels).width m))
        (v : (O.strongEvolution B S levels hs hlevels).child m i),
        HEq (P.node (((O.toLevelEvolution B).tail (levels m)).target 0 (e.index i) v) (gap + off))
          ((O.selectedSublevel S levels (m + 1 + h)).index (Q.node (E.target m i v) h)) := by
  exact O.strongEvolution_fullLift_from_boundary B (O.defaultStrongVector B levels hlevels) levels
    (O.defaultStrongVector_levels B levels hlevels) hlevels
    (fun n => O.defaultStrongTree_boundary_boring B levels hlevels n) m Q h hQ

end OrderedForest
end BoringMilliken
