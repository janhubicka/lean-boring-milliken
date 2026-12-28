import BoringMilliken.StrongLiftPaths
import BoringMilliken.DefaultStrongBoring

/-! # Lifting paths in a one-coordinate default strong tree -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

/-- Every finite boring path family in the induced default-tree evolution
lifts to ambient boring paths with the same active selected endpoints. -/
theorem defaultStrongEvolution_lift_paths (levels : Nat → Nat) (hlevels : StrictMono levels)
    (s : Nat)
    (Q : ((O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).tail s).PathFamily)
    (C : Fin (((O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).tail s).width 0) → Prop) :
    ∀ t, Q.Boring C t →
      let S := O.defaultStrongVector B levels hlevels
      let F := (O.toLevelEvolution B).tail (levels s)
      let e := O.selectedSublevel S levels s
      let A : Fin (F.width 0) → Prop := fun a => ∃ i, C i ∧ e.index i = a
      ∃ P : F.PathFamily, P.Boring A (strongOffset levels s t) ∧
        ∀ i, C i → HEq (P.node (e.index i) (strongOffset levels s t))
          ((O.selectedSublevel S levels (s + t)).index (Q.node i t)) := by
  exact O.strongEvolution_lift_paths B (O.defaultStrongVector B levels hlevels) levels
    (O.defaultStrongVector_levels B levels hlevels) hlevels s
    (fun n => O.defaultStrongTree_boundary_boring B levels hlevels n) Q C

end OrderedForest
end BoringMilliken
