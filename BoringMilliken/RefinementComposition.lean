import BoringMilliken.RefinementTupleGeometry
import BoringMilliken.StrongCompositionBoundaryGeometry

/-! # Closure of actual boring refinements under composition -/
namespace BoringMilliken
namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} {X : StabilizationState d κ}

namespace Refinement
variable (R : X.Refinement) (Q : R.target.Refinement)

/-- All joint boundary maps of the actual geometric composite are boring. -/
theorem composeTrees_boundary_boring (n : Nat) :
    (X.ordered.strongBoundaryMap X.boring (R.composeTrees Q)
      (R.levels ∘ Q.levels) (R.composeTrees_levels Q) n
      (OrderedForest.strongGap (R.levels ∘ Q.levels) n)
      (OrderedForest.strongGap_eq (R.levels ∘ Q.levels)
        (R.strictMono.comp Q.strictMono) n)).Boring X.boring :=
  X.ordered.composeStrong_boundary_boring X.boring R.trees R.levels R.levels_eq
    R.strictMono Q.trees Q.levels Q.levels_eq Q.strictMono
    R.isBoring.boundary_boring Q.isBoring.boundary_boring n

/-- Boring strong products are closed under geometric strong refinement.
The common levels are the composite level map, and the trees are the
actual coordinatewise projected strong subtrees. -/
noncomputable def compose : X.Refinement where
  levels := R.levels ∘ Q.levels
  strictMono := R.strictMono.comp Q.strictMono
  trees := R.composeTrees Q
  levels_eq := R.composeTrees_levels Q
  isBoring := {
    root_boring :=
      (X.ordered.strongAmbientRootTuple_boring_iff_endpoint X.boring (R.composeTrees Q)
        (R.levels ∘ Q.levels) (R.composeTrees_levels Q)
        (R.strictMono.comp Q.strictMono)).1 (R.composeTrees_root_boring Q)
    boundary_boring := R.composeTrees_boundary_boring Q
  }

/-- Iterated geometric refinement retains only nodes of the first
refinement; no additional ambient nodes are introduced. -/
theorem compose_carrier_subset (i : Fin (d + 1)) :
    ((R.compose Q).trees i).carrier ⊆ (R.trees i).carrier :=
  StrongComposition.compose_subset (R.trees i) (Q.trees i)

end Refinement
end StabilizationState
end BoringMilliken
