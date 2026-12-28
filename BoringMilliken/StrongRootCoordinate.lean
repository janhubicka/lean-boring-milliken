import BoringMilliken.StrongEvolutionRoots
import BoringMilliken.ForestTuples

/-! # Coordinates of the roots of a synchronized strong forest -/
namespace BoringMilliken
namespace OrderedForest

variable {d : Nat} {T : Forest d} (O : OrderedForest T)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)

/-- A selected root index determines its original tree coordinate. -/
noncomputable def strongRootCoord (j : Fin (O.selectedNodes S levels 0).card) : Fin d :=
  (O.enum (levels 0) ((O.selectedSublevel S levels 0).index j)).1

/-- Every selected root index names the root of its own coordinate. -/
theorem selectedRoot_index_eq (j : Fin (O.selectedNodes S levels 0).card) :
    (O.selectedSublevel S levels 0).index j =
      O.strongRootIndex S levels hs (O.strongRootCoord S levels j) := by
  let e := O.selectedSublevel S levels 0
  have hm : e.index j ∈ O.selectedNodes S levels 0 := by
    apply (OrderedSublevel.mem_range_ofFinset (O.selectedNodes S levels 0) (e.index j)).1
    exact ⟨j, rfl⟩
  have hm' : e.index j ∈ Finset.univ.image (O.strongRootIndex S levels hs) :=
    (Iff.of_eq (congrArg (fun z : Finset (Fin (O.width (levels 0))) => e.index j ∈ z)
      (O.selectedNodes_zero_eq_roots S levels hs))).1 hm
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm'
  have hc : O.strongRootCoord S levels j = i := by
    change (O.enum (levels 0) (e.index j)).1 = i
    rw [← hi]
    change (O.enum (levels 0) ((O.enum (levels 0)).symm
      ⟨i, ⟨(S i).root, _⟩⟩)).1 = i
    rw [(O.enum (levels 0)).apply_symm_apply]
  rw [hc]
  exact hi.symm

include hs in
/-- The selected root indices are in bijection with the original trees. -/
theorem strongRootCoord_bijective : Function.Bijective (O.strongRootCoord S levels) := by
  constructor
  · intro j k hjk
    apply (O.selectedSublevel S levels 0).injective
    rw [O.selectedRoot_index_eq S levels hs j, O.selectedRoot_index_eq S levels hs k, hjk]
  · intro i
    have hm : O.strongRootIndex S levels hs i ∈ O.selectedNodes S levels 0 := by
      rw [O.selectedNodes_zero_eq_roots S levels hs]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨j, hj⟩ := (OrderedSublevel.mem_range_ofFinset (O.selectedNodes S levels 0)
      (O.strongRootIndex S levels hs i)).2 hm
    refine ⟨j, ?_⟩
    change (O.enum (levels 0) ((O.selectedSublevel S levels 0).index j)).1 = i
    change (O.selectedSublevel S levels 0).index j = _ at hj
    rw [hj]
    change (O.enum (levels 0) ((O.enum (levels 0)).symm ⟨i, ⟨(S i).root, _⟩⟩)).1 = i
    rw [(O.enum (levels 0)).apply_symm_apply]

/-- Relabel the roots of the selected evolution by the original forest
coordinates, including zero and arbitrary finite dimension. -/
noncomputable def strongRootCoordEquiv (B : O.BoringSystem) (hlevels : StrictMono levels) :
    Fin ((O.strongEvolution B S levels hs hlevels).width 0) ≃ Fin d :=
  Equiv.ofBijective (O.strongRootCoord S levels) (O.strongRootCoord_bijective S levels hs)

/-- Relabel the selected roots by the original level-zero root indices. -/
noncomputable def strongRootToAmbient (B : O.BoringSystem) (hlevels : StrictMono levels) :
    Fin ((O.strongEvolution B S levels hs hlevels).width 0) ≃
      Fin ((O.toLevelEvolution B).width 0) :=
  (O.strongRootCoordEquiv S levels hs B hlevels).trans O.rootIndexEquiv.symm

@[simp] theorem strongRootToAmbient_coord (B : O.BoringSystem) (hlevels : StrictMono levels)
    (j : Fin ((O.strongEvolution B S levels hs hlevels).width 0)) :
    O.rootIndexEquiv (O.strongRootToAmbient S levels hs B hlevels j) =
      O.strongRootCoord S levels j := by
  change O.rootIndexEquiv (O.rootIndexEquiv.symm (O.strongRootCoord S levels j)) = _
  exact O.rootIndexEquiv.apply_symm_apply _

end OrderedForest
end BoringMilliken
