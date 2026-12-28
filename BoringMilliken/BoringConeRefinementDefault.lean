import BoringMilliken.BoringConeRefinementTuples
import BoringMilliken.StableTupleExtension

/-! # Default roots of the protected refinement -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

variable {d q : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (n : Nat) (F : ((O.toLevelEvolution B).tail n).FreeConeSelection)
  (M : F.ForestModel q) (S : ∀ i, StrongSubtree (M.forest i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
  (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hl)

private theorem cast_boring_apply_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (k : Nat) (x : E₁.BoringRootTuple k)
    (a : Fin (E₁.width 0)) (b : Fin (E₂.width 0)) (hab : HEq a b) :
    HEq ((Equiv.cast (congrArg (fun E : LevelEvolution => E.BoringRootTuple k) he) x).1 b) (x.1 a) := by
  cases he
  cases hab
  rfl

private theorem defaultPath_evolution_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (a : Fin (E₁.width 0)) (b : Fin (E₂.width 0)) (hab : HEq a b) (k : Nat) :
    HEq (E₁.defaultPath a k) (E₂.defaultPath b k) := by
  cases he
  cases hab
  rfl

private theorem cast_fin_inverse {a b : Nat} (h : a = b) (x : Fin a) :
    Fin.cast h.symm (Fin.cast h x) = x := by
  cases h
  rfl

/-- Every protected-level node to the left of the chosen free cones follows
its original default path to the root of its cone in the graft. -/
theorem boringConeRefinementRootPaths_left_default (t : Fin (O.width n))
    (ht : ∀ a, t < ((O.allLevelFreeSelection B n F).index 0).index a) :
    (O.boringConeRefinementRootPaths B n F M S levels hs hl hS).node t (levels 0) =
      ((O.toLevelEvolution B).tail n).defaultPath t (levels 0) := by
  let A := O.allLevelConeModel B n
  let G := O.allLevelFreeSelection B n F
  let N := O.allLevelFreeModel B n F M
  let V := O.allLevelFreeStrong B n F M S
  let hv := O.allLevelFreeStrong_levels B n F M S levels hs
  let hV := O.allLevelFreeStrong_boring B n F M S levels hs hl hS
  let R := O.allLevelCompletedProduct B n F M S levels hs hl hS
  let hr := O.allLevelCompletedProduct_levels B n F M S levels hs hl hS
  let hR := O.allLevelCompletedProduct_boring B n F M S levels hs hl hS
  let root := A.ordered.freeConeCompletedRoot A.boringSystem G N V levels hv hl hV
  let paths := A.ordered.freeCompletedStrongPaths A.boringSystem levels G
    (N.freeBoundaryPaths V levels hv hl) (N.freeBoundaryActive V levels hv hl)
  have hrp : strongRootProduct R levels hr = root.1 :=
    A.ordered.selectedForestPaths_rootProduct A.boringSystem levels hl root paths
  let x := O.allConeStrongRootTuple B n R levels hr hl hR
  have hroot : x = A.ordered.boringProductRootEquiv A.boringSystem (levels 0) root := by
    change A.ordered.boringProductRootEquiv A.boringSystem (levels 0)
      ⟨strongRootProduct R levels hr, _⟩ = _
    apply congrArg (A.ordered.boringProductRootEquiv A.boringSystem (levels 0))
    exact Subtype.ext hrp
  have horig := O.allLevelUnlabelRootTuple_node B n (levels 0) x t
  have hcast := cast_boring_apply_heq
    ((A.ordered.toLevelEvolution A.boringSystem).tail_zero) (levels 0)
    (A.ordered.boringProductTailEquiv A.boringSystem (levels 0) root) t t HEq.rfl
  have hx : HEq (x.1 t) ((A.ordered.boringProductTailEquiv A.boringSystem (levels 0) root).1 t) := by
    rw [hroot]
    exact hcast
  have hd := O.allLevelCompletedProduct_root_default B n F M S levels hs hl hS t ht
  have htail := defaultPath_evolution_heq (((O.toLevelEvolution B).tail n).tail_zero) t t HEq.rfl (levels 0)
  apply eq_of_heq
  have hp := O.protectedRootPaths_endpoint B n levels (O.allConeOriginalRootTuple B n R levels hr hl hR) t
  exact (heq_of_eq hp).trans (horig.trans (hx.trans ((heq_of_eq hd).trans htail)))

/-- The left-of-cones condition can be read using the original free
selection, without mentioning the transported all-cone forest. -/
theorem boringConeRefinementRootPaths_left_default_original (t : Fin (O.width n))
    (ht : ∀ a : Fin (F.width 0), t < (F.index 0).index a) :
    (O.boringConeRefinementRootPaths B n F M S levels hs hl hS).node t (levels 0) =
      ((O.toLevelEvolution B).tail n).defaultPath t (levels 0) := by
  apply O.boringConeRefinementRootPaths_left_default B n F M S levels hs hl hS t
  intro a
  let hw := O.allLevelFreeSelection_width B n F 0
  let b := Fin.cast hw a
  have he := O.allLevelFreeSelection_index B n F 0 b
  change ((O.allLevelFreeSelection B n F).index 0).index (Fin.cast hw.symm (Fin.cast hw a)) = _ at he
  rw [cast_fin_inverse hw a] at he
  rw [he]
  exact ht b

/-- The actual root endpoint map follows the original default path before
all selected free cones. -/
theorem boringConeRefinementRootMap_left_default (t : Fin (O.width n))
    (ht : ∀ a : Fin (F.width 0), t < (F.index 0).index a) :
    (O.boringConeRefinementRootMap B n F M S levels hs hl hS).endpoint t =
      some (((O.toLevelEvolution B).tail n).defaultPath t (levels 0)) := by
  change some ((O.boringConeRefinementRootPaths B n F M S levels hs hl hS).node t (levels 0)) = _
  rw [O.boringConeRefinementRootPaths_left_default_original B n F M S levels hs hl hS t ht]

/-- A previously stable ambient tuple stays stable at its image under the
protected root extension when its distinguished coordinate is left of the
chosen free cones. -/
theorem boringConeRefinementRootMap_preserves_stableAt {κ : Type u}
    (colour : (k : Nat) → (O.toLevelEvolution B).BoringRootTuple k → κ)
    (a : Fin ((O.toLevelEvolution B).width 0)) (x : (O.toLevelEvolution B).BoringRootTuple n)
    (hx : (O.toLevelEvolution B).DefaultStableAt (O.parentEdges B) a colour n x)
    (hleft : ∀ i : Fin (F.width 0), x.1 a < (F.index 0).index i) :
    let E := O.toLevelEvolution B
    let P := O.boringConeRefinementRootPaths B n F M S levels hs hl hS
    let hp := O.boringConeRefinementRootPaths_boring B n F M S levels hs hl hS
    E.DefaultStableAt (O.parentEdges B) a colour (n + levels 0) (RootTuple.image E x P hp) := by
  let E := O.toLevelEvolution B
  let P := O.boringConeRefinementRootPaths B n F M S levels hs hl hS
  let hp := O.boringConeRefinementRootPaths_boring B n F M S levels hs hl hS
  let y := RootTuple.image E x P hp
  apply DefaultStableAt.extend_default E (O.parentEdges B) a colour n (levels 0) x y hx
  · exact RootTuple.image_extends E (O.parentEdges B) x P hp
  · exact O.boringConeRefinementRootPaths_left_default_original B n F M S levels hs hl hS (x.1 a) hleft

end OrderedForest
end BoringMilliken
