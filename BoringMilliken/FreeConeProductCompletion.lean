import BoringMilliken.FreeConeRootCompletion
import BoringMilliken.ProtectedInitialLevels

/-! # Completing a boring free-cone strong product

Complete the actual selected root tuple and every selected boundary gap,
then build an ambient boring strong product. Selected boundary endpoints
are retained whenever their sources are on the ambient product boundary;
earlier left-hand boundaries use the original default paths. The general
identification of the resulting product with a prescribed cone product is
proved separately in `FreeConeInclusion`. The local refinement and fusion at
an arbitrary ambient level remain separate obligations.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

variable {d q : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (F : (O.toLevelEvolution B).FreeConeSelection) (M : F.ForestModel q)
  (S : ∀ i, StrongSubtree (M.forest i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)
  (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels)

/-- The selected free roots completed to an actual ambient boring product. -/
noncomputable def freeConeCompletedRoot : O.BoringProductTuple B (levels 0) :=
  (O.boringProductTailEquiv B (levels 0)).symm
    (M.completedStrongRootTuple S levels hs hlevels hS)

theorem freeConeCompletedRoot_tuple :
    O.boringProductTailEquiv B (levels 0) (O.freeConeCompletedRoot B F M S levels hs hlevels hS) =
      M.completedStrongRootTuple S levels hs hlevels hS := by
  exact (O.boringProductTailEquiv B (levels 0)).apply_symm_apply _

/-- The ambient root tuple retains every selected free root endpoint. -/
theorem freeConeCompletedRoot_selected
    (a : Fin ((F.unconditionedEvolution.tail 0).width 0)) :
    (O.boringProductTailEquiv B (levels 0) (O.freeConeCompletedRoot B F M S levels hs hlevels hS)).1
        ((F.index 0).index a) =
      (F.index (0 + levels 0)).index ((M.freeStrongRootTuple S levels hs hlevels hS).1 a) := by
  rw [O.freeConeCompletedRoot_tuple B F M S levels hs hlevels hS]
  exact M.completedStrongRootTuple_selected S levels hs hlevels hS a

/-- Ambient roots strictly before the selected free roots use defaults. -/
theorem freeConeCompletedRoot_left
    (t : Fin (((O.toLevelEvolution B).tail 0).width 0))
    (ht : ∀ a, t < (F.index 0).index a) :
    (O.boringProductTailEquiv B (levels 0) (O.freeConeCompletedRoot B F M S levels hs hlevels hS)).1 t =
      ((O.toLevelEvolution B).tail 0).defaultPath t (levels 0) := by
  rw [O.freeConeCompletedRoot_tuple B F M S levels hs hlevels hS]
  exact M.completedStrongRootTuple_left S levels hs hlevels hS t ht

/-- The actual ambient strong product obtained from the selected free roots
and all of the chosen free-product boundary maps. -/
noncomputable def freeConeCompletedProduct : ∀ i, StrongSubtree (T i) :=
  O.freeCompletedStrongProduct B levels hlevels (O.freeConeCompletedRoot B F M S levels hs hlevels hS) F
    (M.freeBoundaryPaths S levels hs hlevels) (M.freeBoundaryActive S levels hs hlevels)

theorem freeConeCompletedProduct_levels :
    ∀ i, (O.freeConeCompletedProduct B F M S levels hs hlevels hS i).levels = levels :=
  O.freeCompletedStrongProduct_levels B levels hlevels (O.freeConeCompletedRoot B F M S levels hs hlevels hS) F
    (M.freeBoundaryPaths S levels hs hlevels) (M.freeBoundaryActive S levels hs hlevels)

/-- The completed ambient product is jointly boring. -/
theorem freeConeCompletedProduct_boring :
    O.BoringStrongProduct B (O.freeConeCompletedProduct B F M S levels hs hlevels hS) levels
      (O.freeConeCompletedProduct_levels B F M S levels hs hlevels hS) hlevels := by
  apply O.freeCompletedStrongProduct_boring B levels hlevels
    (O.freeConeCompletedRoot B F M S levels hs hlevels hS) F
    (M.freeBoundaryPaths S levels hs hlevels) (M.freeBoundaryActive S levels hs hlevels)
  exact M.freeBoundaryPaths_boring S levels hs hlevels hS

/-- Keeping the first `N` levels fixes every coordinate's full finite
approximation of the ambient forest. -/
theorem freeConeCompletedProduct_protects_initial (N : Nat)
    (hprotect : ∀ k < N, levels k = k) :
    ∀ i, r N (O.freeConeCompletedProduct B F M S levels hs hlevels hS i) =
      r N (identityStrongSubtree (T i)) :=
  O.freeCompletedStrongProduct_protects_initial B levels hlevels
    (O.freeConeCompletedRoot B F M S levels hs hlevels hS) F
    (M.freeBoundaryPaths S levels hs hlevels) (M.freeBoundaryActive S levels hs hlevels) N hprotect

/-- Every chosen free boundary endpoint is present in the ambient product
whenever its source lies on the ambient product's corresponding boundary. -/
theorem freeConeCompletedProduct_boundary_contains (n : Nat)
    (a : Fin ((F.unconditionedEvolution.tail (levels n + 1)).width 0))
    (z : Fin ((F.unconditionedEvolution.tail (levels n + 1)).width (strongGap levels n)))
    (hz : (M.ordered.strongBoundaryMap M.boringSystem S levels hs n (strongGap levels n)
      (strongGap_eq levels hlevels n)).endpoint a = some z)
    (hboundary : O.strongBoundary B (O.freeConeCompletedProduct B F M S levels hs hlevels hS)
      levels n ((F.index (levels n + 1)).index a)) :
    let node := (F.index ((levels n + 1) + strongGap levels n)).index z
    let R := O.freeConeCompletedProduct B F M S levels hs hlevels hS
    (O.enum ((levels n + 1) + strongGap levels n) node).2.1 ∈
      (R (O.enum ((levels n + 1) + strongGap levels n) node).1).carrier := by
  have ha : M.freeBoundaryActive S levels hs hlevels n a := by
    intro hn
    rw [hz] at hn
    cases hn
  have hmem := O.freeCompletedStrongProduct_selected_mem B levels hlevels
    (O.freeConeCompletedRoot B F M S levels hs hlevels hS) F
    (M.freeBoundaryPaths S levels hs hlevels) (M.freeBoundaryActive S levels hs hlevels)
    n a ha hboundary
  dsimp only at hmem
  have he := M.freeBoundaryPaths_endpoint S levels hs hlevels n a z hz
  rw [he] at hmem
  exact hmem

/-- A boundary source to the left of the selected free boundary follows its
original default path in the completed ambient product. -/
theorem freeConeCompletedProduct_boundary_default (n : Nat)
    (t : Fin (((O.toLevelEvolution B).tail (levels n + 1)).width 0))
    (ht : ∀ a, M.freeBoundaryActive S levels hs hlevels n a →
      t < (F.index (levels n + 1)).index a)
    (z : Fin (O.width ((levels n + 1) + strongGap levels n)))
    (hz : (O.strongBoundaryMap B (O.freeConeCompletedProduct B F M S levels hs hlevels hS)
      levels (O.freeConeCompletedProduct_levels B F M S levels hs hlevels hS) n
      (strongGap levels n) (strongGap_eq levels hlevels n)).endpoint t = some z) :
    ((O.toLevelEvolution B).tail (levels n + 1)).defaultPath t (strongGap levels n) = z :=
  O.freeCompletedStrongProduct_boundary_default B levels hlevels
    (O.freeConeCompletedRoot B F M S levels hs hlevels hS) F
    (M.freeBoundaryPaths S levels hs hlevels) (M.freeBoundaryActive S levels hs hlevels) n t ht z hz

end OrderedForest
end BoringMilliken
