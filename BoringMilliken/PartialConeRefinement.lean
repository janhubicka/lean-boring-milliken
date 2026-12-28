import BoringMilliken.BoringConeRefinementDefault
import BoringMilliken.PartialConePrefix

/-! # The protected refinement for non-omitted product cones

When the distinguished component is lexicographically first, its root
extension follows the original default path. Earlier ambient stability of
the corresponding tuple therefore persists at the root-extension image.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree
set_option maxHeartbeats 800000

variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (c : Fin (d + 1)) (n : Nat) (base : (T.without c).ProductLevel n)
  (S : ∀ i, StrongSubtree ((T.without c).coneForest n base i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
  (hS : (O.partialConeModel B c n base).ordered.BoringStrongProduct
    (O.partialConeModel B c n base).boringSystem S levels hs hl)

/-- A node from the first product component lies before the roots of the
other component cones. -/
theorem partialConeRefinement_left (orig : O.BoringProductTuple B n)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    ∀ i : Fin (F.width 0), (O.boringProductRootEquiv B n orig).1 (O.rootIndexEquiv.symm c) <
      (F.index 0).index i := by
  let D := O.shiftedEdges B n
  let roots := O.partialConeRootIndices c n base
  let F := D.rootSetFreeCones roots
  dsimp only
  intro i
  apply O.partialCone_lex_first_left B c n base orig hfirst
  have hr := D.rootSetIndex_root roots 0 i
  exact hr

/-- The first coordinate of every original boring product tuple follows
its original default path under the actual protected root map. -/
theorem partialConeRefinement_root_default (orig : O.BoringProductTuple B n)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let a := (O.boringProductRootEquiv B n orig).1 (O.rootIndexEquiv.symm c)
    (O.boringConeRefinementRootMap B n F M S levels hs hl hS).endpoint a =
      some (((O.toLevelEvolution B).tail n).defaultPath a (levels 0)) := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let a := (O.boringProductRootEquiv B n orig).1 (O.rootIndexEquiv.symm c)
  have hleft : ∀ i : Fin (F.width 0), a < (F.index 0).index i :=
    O.partialConeRefinement_left B c n base orig hfirst
  exact O.boringConeRefinementRootMap_left_default B n F M S levels hs hl hS a hleft

/-- An earlier stable tuple remains stable in the original forest after its
image under the protected refinement's root extension. -/
theorem partialConeRefinement_preserves_stableAt {κ : Type u}
    (colour : (k : Nat) → (O.toLevelEvolution B).BoringRootTuple k → κ)
    (orig : O.BoringProductTuple B n)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (hx : (O.toLevelEvolution B).DefaultStableAt (O.parentEdges B) (O.rootIndexEquiv.symm c) colour n
      (O.boringProductRootEquiv B n orig)) :
    let E := O.toLevelEvolution B
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let P := O.boringConeRefinementRootPaths B n F M S levels hs hl hS
    let hp := O.boringConeRefinementRootPaths_boring B n F M S levels hs hl hS
    E.DefaultStableAt (O.parentEdges B) (O.rootIndexEquiv.symm c) colour (n + levels 0)
      (RootTuple.image E (O.boringProductRootEquiv B n orig) P hp) := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  exact O.boringConeRefinementRootMap_preserves_stableAt B n F M S levels hs hl hS
    colour (O.rootIndexEquiv.symm c) (O.boringProductRootEquiv B n orig) hx
    (O.partialConeRefinement_left B c n base orig hfirst)

end OrderedForest
end BoringMilliken
