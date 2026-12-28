import BoringMilliken.BoringConeRefinementDefault

/-! # Default boundaries of the protected refinement

The correspondence of all grafted levels lets us transport the default
boundary behaviour of the completed cone product to the original forest.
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

/-- At every selected tail boundary, a source to the left of the active
free paths follows the original default path in the graft. -/
theorem boringConeRefinement_tail_boundary_default (m : Nat) (hm : n ≤ m)
    (a : Fin (O.width (ProtectedInitialLevels.levels n levels m + 1)))
    (b : Fin ((O.allLevelConeModel B n).ordered.width (levels (m - n) + 1))) (hab : HEq a b)
    (ha : O.strongBoundary B (O.boringConeRefinement B n F M S levels hs hl hS)
      (ProtectedInitialLevels.levels n levels) m a)
    (ht : ∀ z, (O.allLevelFreeModel B n F M).freeBoundaryActive
      (O.allLevelFreeStrong B n F M S) levels (O.allLevelFreeStrong_levels B n F M S levels hs) hl (m - n) z →
      b < ((O.allLevelFreeSelection B n F).index (levels (m - n) + 1)).index z) :
    ∃ w, (O.strongBoundaryMap B (O.boringConeRefinement B n F M S levels hs hl hS)
      (ProtectedInitialLevels.levels n levels) (O.boringConeRefinement_levels B n F M S levels hs hl hS) m
      (strongGap (ProtectedInitialLevels.levels n levels) m)
      (strongGap_eq (ProtectedInitialLevels.levels n levels) (ProtectedInitialLevels.levels_strictMono n levels hl) m)).endpoint a = some w ∧
      HEq w ((((O.toLevelEvolution B).tail n).tail (levels (m - n) + 1)).defaultPath b (strongGap levels (m - n))) := by
  let R := O.allLevelCompletedProduct B n F M S levels hs hl hS
  let hr := O.allLevelCompletedProduct_levels B n F M S levels hs hl hS
  let hR := O.allLevelCompletedProduct_boring B n F M S levels hs hl hS
  let A := O.allLevelConeModel B n
  have hc : O.allConeGraftSelectedCorrespondence B n R levels hr hl hR m := by
    have h := O.allConePathGraft_selectedLevels B n R levels hr hl hR (m - n)
    simpa [Nat.add_sub_of_le hm] using h
  have hb : A.ordered.strongBoundary A.boringSystem R levels (m - n) b :=
    (O.allConePathGraft_boundary_iff B n R levels hr hl hR m hm hc a b hab).1 ha
  let gap := strongGap levels (m - n)
  let hh := strongGap_eq levels hl (m - n)
  let E := A.ordered.strongBoundaryMap A.boringSystem R levels hr (m - n) gap hh
  have hactive : E.active b := (A.ordered.strongBoundaryMap_active A.boringSystem R levels hr
    (m - n) gap hh b).2 hb
  cases hz : E.endpoint b with
  | none => exact False.elim (hactive hz)
  | some z =>
      have hd := O.allLevelCompletedProduct_boundary_default B n F M S levels hs hl hS (m - n) b ht z hz
      obtain ⟨w, hw, he⟩ := O.allConePathGraft_tail_endpoint B n R levels hr hl hR m hm a b hab z hz ha
      exact ⟨w, hw, he.trans (heq_of_eq hd.symm)⟩

end OrderedForest
end BoringMilliken
