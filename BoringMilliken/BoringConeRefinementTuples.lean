import BoringMilliken.BoringConeRefinement
import BoringMilliken.SelectedPathTuples

/-! # Tuples under the protected cone refinement

The root extension maps the original protected level onto the first tail
level of the graft. Its tuple image is represented in the actual selected
strong product, with the same boring tuples in both directions.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

variable {d q : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (n : Nat) (F : ((O.toLevelEvolution B).tail n).FreeConeSelection)
  (M : F.ForestModel q) (S : ∀ i, StrongSubtree (M.forest i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
  (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hl)

/-- Full paths giving the root extension of the protected refinement. -/
noncomputable def boringConeRefinementRootPaths : ((O.toLevelEvolution B).tail n).PathFamily :=
  O.protectedRootPaths B n levels
    (O.allConeOriginalRootTuple B n (O.allLevelCompletedProduct B n F M S levels hs hl hS) levels
      (O.allLevelCompletedProduct_levels B n F M S levels hs hl hS) hl
      (O.allLevelCompletedProduct_boring B n F M S levels hs hl hS))

theorem boringConeRefinementRootPaths_boring :
    (O.boringConeRefinementRootPaths B n F M S levels hs hl hS).Boring (fun _ => True) (levels 0) :=
  O.protectedRootPaths_boring B n levels _

theorem boringConeRefinementRootPaths_selected (a : Fin (O.width n)) :
    (O.enum (n + levels 0) ((O.boringConeRefinementRootPaths B n F M S levels hs hl hS).node a (levels 0))).2.1 ∈
      (O.boringConeRefinement B n F M S levels hs hl hS
        (O.enum (n + levels 0) ((O.boringConeRefinementRootPaths B n F M S levels hs hl hS).node a (levels 0))).1).carrier := by
  apply (O.boringConeRefinementRootMap_image_iff B n F M S levels hs hl hS _).1
  exact ⟨a, rfl⟩

/-- The image of an original tuple under the root extension, expressed as
a tuple on the refined strong product. -/
noncomputable def boringConeRefinementTuple (x : (O.toLevelEvolution B).RootTuple n) :
    (O.strongEvolution B (O.boringConeRefinement B n F M S levels hs hl hS)
      (ProtectedInitialLevels.levels n levels) (O.boringConeRefinement_levels B n F M S levels hs hl hS)
      (ProtectedInitialLevels.levels_strictMono n levels hl)).RootTuple n :=
  O.selectedPathTuple B (O.boringConeRefinement B n F M S levels hs hl hS)
    (ProtectedInitialLevels.levels n levels) (O.boringConeRefinement_levels B n F M S levels hs hl hS)
    (ProtectedInitialLevels.levels_strictMono n levels hl) n n (levels 0)
    (by simpa using ProtectedInitialLevels.levels_tail n levels 0)
    (O.boringConeRefinementRootPaths B n F M S levels hs hl hS)
    (O.boringConeRefinementRootPaths_selected B n F M S levels hs hl hS) x

/-- The tuple represented in the refined product has the exact ambient
endpoints of the root extension. -/
theorem boringConeRefinementTuple_ambient (x : (O.toLevelEvolution B).RootTuple n) :
    HEq (O.strongRootTupleToAmbient B (O.boringConeRefinement B n F M S levels hs hl hS)
      (ProtectedInitialLevels.levels n levels) (O.boringConeRefinement_levels B n F M S levels hs hl hS)
      (ProtectedInitialLevels.levels_strictMono n levels hl) n
      (O.boringConeRefinementTuple B n F M S levels hs hl hS x))
      (fun a => (O.boringConeRefinementRootPaths B n F M S levels hs hl hS).node (x a) (levels 0) :
        (O.toLevelEvolution B).RootTuple (n + levels 0)) :=
  O.selectedPathTuple_ambient B (O.boringConeRefinement B n F M S levels hs hl hS)
    (ProtectedInitialLevels.levels n levels) (O.boringConeRefinement_levels B n F M S levels hs hl hS)
    (ProtectedInitialLevels.levels_strictMono n levels hl) n n (levels 0)
    (by simpa using ProtectedInitialLevels.levels_tail n levels 0)
    (O.boringConeRefinementRootPaths B n F M S levels hs hl hS)
    (O.boringConeRefinementRootPaths_selected B n F M S levels hs hl hS) x

/-- Root extension preserves and reflects boringness in the actual refined
strong product. -/
theorem boringConeRefinementTuple_boring_iff (x : (O.toLevelEvolution B).RootTuple n) :
    (O.boringConeRefinementTuple B n F M S levels hs hl hS x).Boring ↔ x.Boring :=
  O.selectedPathTuple_boring_iff B (O.boringConeRefinement B n F M S levels hs hl hS)
    (ProtectedInitialLevels.levels n levels) (O.boringConeRefinement_levels B n F M S levels hs hl hS)
    (ProtectedInitialLevels.levels_strictMono n levels hl) n n (levels 0)
    (by simpa using ProtectedInitialLevels.levels_tail n levels 0)
    (O.boringConeRefinementRootPaths B n F M S levels hs hl hS)
    (O.boringConeRefinementRootPaths_boring B n F M S levels hs hl hS)
    (O.boringConeRefinementRootPaths_selected B n F M S levels hs hl hS)
    (O.boringConeRefinement_boring B n F M S levels hs hl hS) x

end OrderedForest
end BoringMilliken
