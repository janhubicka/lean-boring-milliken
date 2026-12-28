import BoringMilliken.FreeConeBoundary

/-! # Completing the roots of a free-cone strong product

The root product of a boring strong product is a boring free tuple. Complete
its paths on the whole ambient root level, keeping the selected endpoints and
following defaults to their left. This supplies a real ambient root tuple
for the completed-gap strong-product construction.
-/
namespace BoringMilliken
namespace LevelEvolution.FreeConeSelection.ForestModel
open OrderedForest

variable {E : LevelEvolution} {F : E.FreeConeSelection} {d : Nat} (M : F.ForestModel d)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (M.forest i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
  (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels)

/-- The actual selected strong roots as a boring product tuple. -/
noncomputable def freeStrongRootProduct : M.ordered.BoringProductTuple M.boringSystem (levels 0) :=
  ⟨strongRootProduct S levels hs,
    (M.ordered.product_boring_iff_endpoint M.boringSystem (strongRootProduct S levels hs)).2 hS.root_boring⟩

/-- The same roots as a free-evolution tuple, in zero-shifted notation. -/
noncomputable def freeStrongRootTuple :
    (F.unconditionedEvolution.tail 0).BoringRootTuple (levels 0) :=
  (Equiv.cast (congrArg (fun G : LevelEvolution => G.BoringRootTuple (levels 0))
    F.unconditionedEvolution.tail_zero)).symm
      (M.boringProductEquiv (levels 0) (M.freeStrongRootProduct S levels hs hlevels hS))

/-- A path witness for the selected boring root tuple. -/
noncomputable def freeStrongRootPaths : (F.unconditionedEvolution.tail 0).PathFamily :=
  Classical.choose (M.freeStrongRootTuple S levels hs hlevels hS).2

/-- Safely complete the selected free-root paths at the ambient root level. -/
noncomputable def completedStrongRootPaths : (E.tail 0).PathFamily :=
  F.completedFreePaths 0 (M.freeStrongRootPaths S levels hs hlevels hS) (fun _ => True)

/-- The completed ambient root tuple is jointly boring. -/
noncomputable def completedStrongRootTuple : (E.tail 0).BoringRootTuple (levels 0) := by
  let x := M.freeStrongRootTuple S levels hs hlevels hS
  let P := M.freeStrongRootPaths S levels hs hlevels hS
  let Q := M.completedStrongRootPaths S levels hs hlevels hS
  have hP : P.Boring (fun _ => True) (levels 0) := (Classical.choose_spec x.2).2
  refine ⟨fun a => Q.node a (levels 0), Q, (fun _ => rfl), ?_⟩
  exact F.completedFreePaths_boring 0 P (fun _ => True) (levels 0) hP

/-- Every chosen free-root endpoint is retained by the ambient completion. -/
theorem completedStrongRootTuple_selected
    (a : Fin ((F.unconditionedEvolution.tail 0).width 0)) :
    (M.completedStrongRootTuple S levels hs hlevels hS).1 ((F.index 0).index a) =
      (F.index (0 + levels 0)).index ((M.freeStrongRootTuple S levels hs hlevels hS).1 a) := by
  let x := M.freeStrongRootTuple S levels hs hlevels hS
  let P := M.freeStrongRootPaths S levels hs hlevels hS
  have hp := (Classical.choose_spec x.2).1 a
  have he := F.completedFreePaths_selected 0 P (fun _ => True) a trivial
    (levels 0) (levels 0) (le_refl _)
  exact he.trans (congrArg (F.index (0 + levels 0)).index hp)

/-- Any ambient root to the left of the selected free roots follows its
original default path to the common root level. -/
theorem completedStrongRootTuple_left (t : Fin ((E.tail 0).width 0))
    (ht : ∀ a, t < (F.index 0).index a) :
    (M.completedStrongRootTuple S levels hs hlevels hS).1 t =
      (E.tail 0).defaultPath t (levels 0) := by
  exact F.completedFreePaths_left 0 (M.freeStrongRootPaths S levels hs hlevels hS)
    (fun _ => True) t (fun a _ => ht a) (levels 0) (levels 0) (le_refl _)

end LevelEvolution.FreeConeSelection.ForestModel
end BoringMilliken
