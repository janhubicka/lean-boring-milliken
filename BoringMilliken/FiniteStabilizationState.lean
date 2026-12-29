import BoringMilliken.PartialConeTupleEquiv
import BoringMilliken.SelectedForestStableAt

/-! # States and protected steps for finite stabilization

A state is an actual ordered forest with an actual colouring. A refinement
has a synchronized boring strong product and its induced selected forest.
The protected step records bijections of all protected tuple levels, with
actual ambient ancestry and preservation of earlier stability.
-/
namespace BoringMilliken
open LevelEvolution
open Milliken.GeneralTree

universe u

/-- An ordered forest carrying a distinguished first root and a colouring. -/
structure StabilizationState (d : Nat) (κ : Type u) where
  forest : Forest (d + 1)
  ordered : OrderedForest forest
  boring : ordered.BoringSystem
  first : Fin (ordered.width 0)
  first_min : ∀ b, b ≠ first → first < b
  colour : (m : Nat) → (ordered.toLevelEvolution boring).BoringRootTuple m → κ

namespace StabilizationState
variable {d : Nat} {κ : Type u} (X : StabilizationState d κ)

abbrev evolution := X.ordered.toLevelEvolution X.boring
abbrev Tuple (m : Nat) := X.evolution.BoringRootTuple m

/-- A tuple requirement in the current state. -/
def Stable (m : Nat) (x : X.Tuple m) : Prop :=
  X.evolution.DefaultStableAt (X.ordered.parentEdges X.boring) X.first X.colour m x

/-- The actual strong-product data for one refinement. -/
structure Refinement where
  levels : Nat → Nat
  strictMono : StrictMono levels
  trees : ∀ i, StrongSubtree (X.forest i)
  levels_eq : ∀ i, (trees i).levels = levels
  isBoring : X.ordered.BoringStrongProduct X.boring trees levels levels_eq strictMono

namespace Refinement
variable {X} (R : X.Refinement)

noncomputable abbrev selectedEvolution :=
  X.ordered.strongEvolution X.boring R.trees R.levels R.levels_eq R.strictMono

noncomputable abbrev roots :=
  X.ordered.strongRootToAmbient R.trees R.levels R.levels_eq X.boring R.strictMono

/-- Restrict the colour to the actual refined strong evolution. -/
noncomputable def selectedColour :
    (m : Nat) → R.selectedEvolution.BoringRootTuple m → κ :=
  X.ordered.strongSelectedRootColour X.boring R.trees R.levels R.levels_eq R.strictMono
    R.isBoring.ambient_root_boring R.isBoring.boundary_boring X.colour

/-- The next state is the actual forest of the selected strong trees,
with the transported safety, first root and original restricted colouring. -/
noncomputable def target : StabilizationState d κ where
  forest := X.forest.selectedStrongForest R.trees
  ordered := X.ordered.selectedStrongOrdered X.boring R.trees R.levels R.levels_eq R.strictMono
  boring := X.ordered.selectedStrongBoringSystem X.boring R.trees R.levels R.levels_eq R.strictMono
  first := R.roots.symm X.first
  first_min := X.ordered.strongRootToAmbient_first X.boring R.trees R.levels R.levels_eq R.strictMono
    X.first X.first_min
  colour := X.ordered.selectedForestRootColour X.boring R.trees R.levels R.levels_eq R.strictMono
    R.selectedColour

/-- The same tuple in the actual next-state forest. -/
noncomputable def selectedTupleEquiv (m : Nat) :
    R.selectedEvolution.BoringRootTuple m ≃ R.target.Tuple m :=
  X.ordered.selectedForestBoringTupleEquiv X.boring R.trees R.levels R.levels_eq R.strictMono m

/-- Read a tuple of the next-state forest at its original ambient level. -/
noncomputable def ambientTuple (m : Nat) (x : R.target.Tuple m) : X.Tuple (R.levels m) :=
  X.ordered.strongBoringRootTupleToAmbient X.boring R.trees R.levels R.levels_eq R.strictMono
    R.isBoring.ambient_root_boring R.isBoring.boundary_boring m ((R.selectedTupleEquiv m).symm x)

/-- In particular, the colouring in the next state is exactly the original
colouring evaluated at the actual ambient tuple. -/
theorem target_colour (m : Nat) (x : R.target.Tuple m) :
    R.target.colour m x = X.colour (R.levels m) (R.ambientTuple m x) := rfl

/-- Stability is invariant under passage to the actual selected forest. -/
theorem target_stable_iff (m : Nat) (x : R.selectedEvolution.BoringRootTuple m) :
    R.target.Stable m (R.selectedTupleEquiv m x) ↔
      R.selectedEvolution.DefaultStableAt
        (X.ordered.strongEvolutionParentEdges X.boring R.trees R.levels R.levels_eq R.strictMono)
        (R.roots.symm X.first) R.selectedColour m x :=
  X.ordered.selectedForest_defaultStableAt_iff X.boring R.trees R.levels R.levels_eq R.strictMono
    R.selectedColour (R.roots.symm X.first) m x

end Refinement

/-- A step at frontier n protects each strictly earlier level and
bijectively transports each requirement through level n. The tuple
transport is required to follow actual ambient ancestry, not an arbitrary
permutation of a finite index set. -/
structure ProtectedStep (n : Nat) where
  refinement : X.Refinement
  levels_fixed : ∀ m < n, refinement.levels m = m
  transport : ∀ m, m ≤ n → X.Tuple m ≃ refinement.target.Tuple m
  ancestor : ∀ m (hm : m ≤ n) (x : X.Tuple m) a,
    X.forest.Ancestor (X.ordered.enum m (x.1 a))
      (X.ordered.enum (refinement.levels m)
        ((refinement.ambientTuple m (transport m hm x)).1 a))
  preserves : ∀ m (hm : m ≤ n) (x : X.Tuple m),
    X.Stable m x → refinement.target.Stable m (transport m hm x)

/-- The next state of a protected step. -/
noncomputable def ProtectedStep.target {n : Nat} (P : X.ProtectedStep n) : StabilizationState d κ :=
  P.refinement.target

end StabilizationState
end BoringMilliken
