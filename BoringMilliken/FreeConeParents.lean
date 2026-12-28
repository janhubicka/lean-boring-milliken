import BoringMilliken.FreeConeSelection

/-! # Parent decoding on a selected free cone system -/
namespace BoringMilliken
namespace LevelEvolution
namespace FreeConeSelection
variable {E : LevelEvolution} (F : E.FreeConeSelection)

/-- Every selected node after the root level has an actual selected parent. -/
theorem target_surjective (k : Nat) (j : Fin (F.width (k + 1))) :
    ∃ (i : Fin (F.width k)) (v : F.unconditionedEvolution.child k i),
      F.unconditionedEvolution.target k i v = j := by
  obtain ⟨i, v, hv⟩ := F.predecessor k j
  refine ⟨i, v, ?_⟩
  apply (F.index (k + 1)).injective
  exact (F.target_index k i v).trans hv

/-- The selected free system has a parent-and-child decoder. -/
noncomputable def parentEdges : F.unconditionedEvolution.ParentEdges where
  parent k j := Classical.choose (F.target_surjective k j)
  child k j := Classical.choose (Classical.choose_spec (F.target_surjective k j))
  target_eq k j := Classical.choose_spec (Classical.choose_spec (F.target_surjective k j))

end FreeConeSelection
end LevelEvolution
end BoringMilliken
