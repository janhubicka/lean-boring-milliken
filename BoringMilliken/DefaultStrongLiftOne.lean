import BoringMilliken.StrongLiftOne
import BoringMilliken.DefaultStrongBoring

/-! # Lifting one selected-tree extension to the ambient tree -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {U : Milliken.AmbientTree}
  (O : OrderedForest (singletonForest U)) (B : O.BoringSystem)

/-- A boring basic prescription on a selected default-tree level lifts to
a boring ambient path family on exactly its selected domain, preserving all
prescribed endpoints at the next selected level. -/
theorem defaultStrongEvolution_lift_one (levels : Nat → Nat) (hlevels : StrictMono levels)
    (n : Nat)
    (f : Prescription ((O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).child n))
    (hf : ((O.strongEvolution B (O.defaultStrongVector B levels hlevels) levels
      (O.defaultStrongVector_levels B levels hlevels) hlevels).safety n).boring f) :
    let S := O.defaultStrongVector B levels hlevels
    let hs := O.defaultStrongVector_levels B levels hlevels
    let E := O.strongEvolution B S levels hs hlevels
    let F := (O.toLevelEvolution B).tail (levels n)
    let e := O.selectedSublevel S levels n
    let h := strongGap levels n
    let ambient := Prescription.liftSublevel (Child := O.Child (levels n)) e f
    ∃ P : F.PathFamily, P.Boring (fun a => ambient a ≠ none) (h + 1) ∧
      ∀ i v, f i = some v →
        HEq (P.node (e.index i) (h + 1))
          ((O.selectedSublevel S levels (n + 1)).index (E.target n i v)) := by
  exact O.strongEvolution_lift_one B (O.defaultStrongVector B levels hlevels) levels
    (O.defaultStrongVector_levels B levels hlevels) hlevels n
    (O.defaultStrongTree_boundary_boring B levels hlevels n) f hf

end OrderedForest
end BoringMilliken
