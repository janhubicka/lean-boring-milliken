import BoringMilliken.FrozenStrongFusion

/-! # Boringness of the root map of the geometric fusion -/
namespace BoringMilliken
namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} [Fintype κ] (X : StabilizationState d κ)

/-- The common original level sequence for the geometric fusion. -/
noncomputable abbrev actualFusionLevels (hstrong : VectorStrong d κ) : Nat → Nat :=
  fun n => (X.actualSchedule hstrong n).refinement.levels n

/-- The actual fusion has precisely the first stage's root product. -/
theorem actualFusion_rootProduct_eq (hstrong : VectorStrong d κ) :
    OrderedForest.strongRootProduct (X.actualFusionTrees hstrong) (X.actualFusionLevels hstrong)
      (X.actualFusionTrees_levels hstrong) =
    OrderedForest.strongRootProduct (X.actualSchedule hstrong 0).refinement.trees
      (X.actualSchedule hstrong 0).refinement.levels (X.actualSchedule hstrong 0).refinement.levels_eq := by
  funext i
  apply Subtype.ext
  rfl

/-- The root tuple of the actual fusion is jointly boring. -/
theorem actualFusion_root_boring (hstrong : VectorStrong d κ) :
    (X.ordered.strongAmbientRootTuple X.boring (X.actualFusionTrees hstrong)
      (X.actualFusionLevels hstrong) (X.actualFusionTrees_levels hstrong)
      (X.actualSchedule_diagonal_strictMono hstrong)).Boring := by
  let R := (X.actualSchedule hstrong 0).refinement
  apply (X.ordered.strongAmbientRootTuple_boring_iff_product X.boring
    (X.actualFusionTrees hstrong) (X.actualFusionLevels hstrong)
    (X.actualFusionTrees_levels hstrong) (X.actualSchedule_diagonal_strictMono hstrong)).2
  rw [X.actualFusion_rootProduct_eq hstrong]
  exact (X.ordered.strongAmbientRootTuple_boring_iff_product X.boring R.trees R.levels R.levels_eq
    R.strictMono).1 R.isBoring.ambient_root_boring

end StabilizationState
end BoringMilliken
