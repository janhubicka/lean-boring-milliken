import BoringMilliken.StrongApproximationDensity
import BoringMilliken.EmptyStrongApproximationDensity

/-! # Branching bounds for strong approximation density

The strong approximation theorems already accept actual finite
approximation families. These names expose their relevant good forests
without requiring clients to unfold the boundary-cone construction.
-/
namespace BoringMilliken.OrderedForest
open Milliken Milliken.GeneralTree Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Number of coordinates of the boundary cone forest at the last
level of the nonempty prefix. -/
noncomputable abbrev strongStepArity (S : O.BoringStrongPoint B) (n : ℕ) : ℕ :=
  (O.boundaryRootSet B (S.val.levels n) (fun i => (S.val.coordinate i).sourceLevel n)).card

/-- The good forest on the boundary cones of a nonempty prefix. -/
noncomputable abbrev strongStepGoodForest (S : O.BoringStrongPoint B) (n : ℕ) :
    Forest (O.strongStepArity B S n) :=
  let M := O.rootSetConeModel B (S.val.levels n+1)
    (O.boundaryRootSet B (S.val.levels n) (fun i => (S.val.coordinate i).sourceLevel n))
  goodForest (M.ordered.singletonEdges M.boringSystem)

/-- The branching premise of the nonempty-prefix density theorems. -/
abbrev StrongStepBranchingBound (S : O.BoringStrongPoint B) (n : ℕ)
    (b : Fin (O.strongStepArity B S n) → ℕ) : Prop :=
  ForestBranchingBound (O.strongStepGoodForest B S n) b

/-- The good forest for an empty prefix. -/
noncomputable abbrev strongRootGoodForest : Forest d :=
  goodForest (O.singletonEdges B)

/-- The branching premise of the empty-prefix density theorems. -/
abbrev StrongRootBranchingBound (b : Fin d → ℕ) : Prop :=
  ForestBranchingBound (O.strongRootGoodForest B) b

end BoringMilliken.OrderedForest
