import BoringMilliken.StrongEvolutionParents

/-! # The roots of a synchronized selected evolution -/
namespace BoringMilliken
namespace OrderedForest

variable {d : Nat} {T : Forest d} (O : OrderedForest T)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)

/-- The selected root in each coordinate, represented in ambient level order. -/
noncomputable def strongRootIndex (i : Fin d) : Fin (O.width (levels 0)) :=
  (O.enum (levels 0)).symm ⟨i, ⟨(S i).root, (S i).root_level.trans (congrFun (hs i) 0)⟩⟩

theorem strongRootIndex_injective : Function.Injective (O.strongRootIndex S levels hs) := by
  intro i j he
  have h := congrArg (O.enum (levels 0)) he
  change (O.enum (levels 0)) ((O.enum (levels 0)).symm ⟨i, ⟨(S i).root, _⟩⟩) =
    (O.enum (levels 0)) ((O.enum (levels 0)).symm ⟨j, ⟨(S j).root, _⟩⟩) at h
  rw [(O.enum (levels 0)).apply_symm_apply, (O.enum (levels 0)).apply_symm_apply] at h
  exact congrArg Sigma.fst h

/-- The first selected level consists exactly of one root per coordinate. -/
theorem selectedNodes_zero_eq_roots : O.selectedNodes S levels 0 =
    Finset.univ.image (O.strongRootIndex S levels hs) := by
  classical
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro ha
    have hz := (O.selectedNodes_mem S levels 0 a).1 ha
    rcases hz': (O.enum (levels 0) a) with ⟨i, ⟨x, hx⟩⟩
    rw [hz'] at hz
    have hxroot : x = (S i).root := by
      apply ((T i).eq_of_le_of_level_eq ((S i).root_below x hz) ?_).symm
      exact (S i).root_level.trans ((congrFun (hs i) 0).trans hx.symm)
    refine ⟨i, ?_⟩
    apply (O.enum (levels 0)).injective
    change (O.enum (levels 0)) ((O.enum (levels 0)).symm ⟨i, ⟨(S i).root, _⟩⟩) = _
    rw [(O.enum (levels 0)).apply_symm_apply, hz']
    cases hxroot
    rfl
  · rintro ⟨i, rfl⟩
    apply (O.selectedNodes_mem S levels 0 _).2
    change (O.enum (levels 0)) ((O.enum (levels 0)).symm ⟨i, ⟨(S i).root, _⟩⟩) |>.2.1 ∈
      (S ((O.enum (levels 0)) ((O.enum (levels 0)).symm ⟨i, ⟨(S i).root, _⟩⟩)).1).carrier
    rw [(O.enum (levels 0)).apply_symm_apply]
    exact (S i).root_mem

/-- The selected evolution has precisely one root for each forest coordinate. -/
theorem strongEvolution_width_zero (B : O.BoringSystem) (hlevels : StrictMono levels) :
    (O.strongEvolution B S levels hs hlevels).width 0 = d := by
  change (O.selectedNodes S levels 0).card = d
  rw [O.selectedNodes_zero_eq_roots S levels hs,
    Finset.card_image_of_injective _ (O.strongRootIndex_injective S levels hs)]
  simp

end OrderedForest
end BoringMilliken
