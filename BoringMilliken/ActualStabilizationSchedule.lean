import BoringMilliken.ActualStabilization

/-! # Nested actual stable refinements in one original forest -/
namespace BoringMilliken
namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} [Fintype κ] (X : StabilizationState d κ)

/-- A stage consists of a single actual boring refinement of the
original forest with stability through its current frontier. -/
structure ActualStage (n : Nat) where
  refinement : X.Refinement
  stable : ∀ m ≤ n, ∀ x : refinement.target.Tuple m, refinement.target.Stable m x

namespace ActualStage
variable {X}

/-- The first stage stabilizes level zero in an actual refinement. -/
noncomputable def initial (hstrong : VectorStrong d κ) : X.ActualStage 0 := by
  let h := X.exists_actual_stabilization 0 hstrong (by omega)
  exact ⟨Classical.choose h, (Classical.choose_spec h).2⟩

/-- A new refinement inside the current actual forest, with all earlier
levels protected. -/
noncomputable def nextRefinement {n : Nat} (P : X.ActualStage n) (hstrong : VectorStrong d κ) :
    P.refinement.target.Refinement :=
  Classical.choose (P.refinement.target.exists_actual_stabilization (n+1) hstrong
    (fun m hm => P.stable m (by omega)))

theorem nextRefinement_levels {n : Nat} (P : X.ActualStage n) (hstrong : VectorStrong d κ)
    (m : Nat) (hm : m ≤ n) : (P.nextRefinement hstrong).levels m = m :=
  (Classical.choose_spec (P.refinement.target.exists_actual_stabilization (n+1) hstrong
    (fun m hm => P.stable m (by omega)))).1 m (by omega)

theorem nextRefinement_stable {n : Nat} (P : X.ActualStage n) (hstrong : VectorStrong d κ)
    (m : Nat) (hm : m ≤ n+1) :
    ∀ x : (P.nextRefinement hstrong).target.Tuple m, (P.nextRefinement hstrong).target.Stable m x :=
  (Classical.choose_spec (P.refinement.target.exists_actual_stabilization (n+1) hstrong
    (fun m hm => P.stable m (by omega)))).2 m hm

/-- Compose the new local refinement back into the single original forest. -/
noncomputable def next {n : Nat} (P : X.ActualStage n) (hstrong : VectorStrong d κ) :
    X.ActualStage (n+1) where
  refinement := P.refinement.compose (P.nextRefinement hstrong)
  stable := fun m hm => (P.refinement.compositeStableLevel_iff _ m).2
    (P.nextRefinement_stable hstrong m hm)

end ActualStage

/-- An infinite schedule of actual refinements of the same original forest.
At each stage the next forest is geometrically contained in its predecessor. -/
noncomputable def actualSchedule (hstrong : VectorStrong d κ) : (n : Nat) → X.ActualStage n
  | 0 => ActualStage.initial hstrong
  | n + 1 => (actualSchedule hstrong n).next hstrong

theorem actualSchedule_carrier_subset (hstrong : VectorStrong d κ) (n : Nat) (i : Fin (d+1)) :
    ((X.actualSchedule hstrong (n+1)).refinement.trees i).carrier ⊆
      ((X.actualSchedule hstrong n).refinement.trees i).carrier :=
  (X.actualSchedule hstrong n).refinement.compose_carrier_subset _ i

/-- Every protected level number is frozen in the original forest. -/
theorem actualSchedule_level_fixed (hstrong : VectorStrong d κ) (n m : Nat) (hm : m ≤ n) :
    (X.actualSchedule hstrong (n+1)).refinement.levels m =
      (X.actualSchedule hstrong n).refinement.levels m := by
  let P := X.actualSchedule hstrong n
  change P.refinement.levels ((P.nextRefinement hstrong).levels m) = P.refinement.levels m
  rw [P.nextRefinement_levels hstrong m hm]

end StabilizationState
end BoringMilliken
