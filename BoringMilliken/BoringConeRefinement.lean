import BoringMilliken.AllLevelGraftExact
import BoringMilliken.ForestHomogeneousRestriction

/-! # Protected refinement of a selected cone product

Complete a boring strong product on selected cones to all cones, then graft it
back into the original forest. The graft keeps the original finite prefix and
has exactly the prescribed carrier inside each originally selected cone.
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

/-- Complete the selected cones and graft the product above the original
prefix of length `n`. -/
noncomputable def boringConeRefinement : ∀ i, StrongSubtree (T i) :=
  O.allConePathGraft B n (O.allLevelCompletedProduct B n F M S levels hs hl hS) levels
    (O.allLevelCompletedProduct_levels B n F M S levels hs hl hS) hl
    (O.allLevelCompletedProduct_boring B n F M S levels hs hl hS)

theorem boringConeRefinement_levels :
    ∀ i, (O.boringConeRefinement B n F M S levels hs hl hS i).levels =
      ProtectedInitialLevels.levels n levels :=
  O.allConePathGraft_levels B n (O.allLevelCompletedProduct B n F M S levels hs hl hS) levels
    (O.allLevelCompletedProduct_levels B n F M S levels hs hl hS) hl
    (O.allLevelCompletedProduct_boring B n F M S levels hs hl hS)

/-- The graft is a boring synchronized strong product in the original forest. -/
theorem boringConeRefinement_boring :
    O.BoringStrongProduct B (O.boringConeRefinement B n F M S levels hs hl hS)
      (ProtectedInitialLevels.levels n levels) (O.boringConeRefinement_levels B n F M S levels hs hl hS)
      (ProtectedInitialLevels.levels_strictMono n levels hl) :=
  O.allConePathGraft_boring B n (O.allLevelCompletedProduct B n F M S levels hs hl hS) levels
    (O.allLevelCompletedProduct_levels B n F M S levels hs hl hS) hl
    (O.allLevelCompletedProduct_boring B n F M S levels hs hl hS)

/-- All original nodes strictly below level `n` are retained. -/
theorem boringConeRefinement_prefix :
    ∀ i, r n (O.boringConeRefinement B n F M S levels hs hl hS i) =
      r n (identityStrongSubtree (T i)) :=
  O.allConePathGraft_prefix B n (O.allLevelCompletedProduct B n F M S levels hs hl hS) levels
    (O.allLevelCompletedProduct_levels B n F M S levels hs hl hS) hl
    (O.allLevelCompletedProduct_boring B n F M S levels hs hl hS)

/-- On every selected cone, at every height, the graft retains exactly the
chosen strong product. -/
theorem boringConeRefinement_selected_carrier_iff (k : Nat) (z : Fin (F.width k)) :
    (O.enum (n + k) ((F.index k).index z)).2.1 ∈
        (O.boringConeRefinement B n F M S levels hs hl hS
          (O.enum (n + k) ((F.index k).index z)).1).carrier ↔
      (M.enum k z).2.1 ∈ (S (M.enum k z).1).carrier := by
  let R := O.allLevelCompletedProduct B n F M S levels hs hl hS
  let hr := O.allLevelCompletedProduct_levels B n F M S levels hs hl hS
  let hR := O.allLevelCompletedProduct_boring B n F M S levels hs hl hS
  let a := (F.index k).index z
  have hg := O.allConePathGraft_tail_carrier_iff B n R levels hr hl hR k a
  have hs' := O.allLevelCompletedProduct_original_carrier_iff B n F M S levels hs hl hS k z
  let z' := Fin.cast (O.allLevelFreeSelection_width B n F k).symm z
  let u := ((O.allLevelFreeSelection B n F).index k).index z'
  have hu : u = a := O.allLevelFreeSelection_index B n F k z
  have hp : (((O.allLevelConeModel B n).enum k u).2.1 ∈
      (R (((O.allLevelConeModel B n).enum k u).1)).carrier) =
      (((O.allLevelConeModel B n).enum k a).2.1 ∈
        (R (((O.allLevelConeModel B n).enum k a).1)).carrier) :=
    congrArg (fun v => (((O.allLevelConeModel B n).enum k v).2.1 ∈
      (R (((O.allLevelConeModel B n).enum k v).1)).carrier)) hu
  exact hg.trans ((Iff.of_eq hp).symm.trans hs'.symm)

/-- The extension from the original protected level to the graft's first
tail level, represented by the actual forest paths. -/
noncomputable def boringConeRefinementRootMap : O.EndpointMap n (levels 0) :=
  O.fullEndpointOfPaths B n (levels 0)
    (O.protectedRootPaths B n levels
      (O.allConeOriginalRootTuple B n (O.allLevelCompletedProduct B n F M S levels hs hl hS) levels
        (O.allLevelCompletedProduct_levels B n F M S levels hs hl hS) hl
        (O.allLevelCompletedProduct_boring B n F M S levels hs hl hS)))

/-- The root extension is jointly boring. -/
theorem boringConeRefinementRootMap_boring :
    (O.boringConeRefinementRootMap B n F M S levels hs hl hS).Boring B := by
  apply (O.fullEndpointOfPaths_boring_iff B n (levels 0) _).2
  exact O.protectedRootPaths_boring B n levels _

theorem boringConeRefinementRootMap_total (a : Fin (O.width n)) :
    (O.boringConeRefinementRootMap B n F M S levels hs hl hS).active a :=
  O.fullEndpointOfPaths_active B n (levels 0) _ a

/-- Different protected-level nodes have different extension endpoints. -/
theorem boringConeRefinementRootMap_injective :
    Function.Injective (fun a => (O.boringConeRefinementRootMap B n F M S levels hs hl hS).endpoint a) := by
  intro a b h
  apply (O.protectedRootPaths B n levels
    (O.allConeOriginalRootTuple B n (O.allLevelCompletedProduct B n F M S levels hs hl hS) levels
      (O.allLevelCompletedProduct_levels B n F M S levels hs hl hS) hl
      (O.allLevelCompletedProduct_boring B n F M S levels hs hl hS))).node_injective (levels 0)
  exact Option.some.inj h

/-- The root extension's image is exactly the first selected tail level
of the graft. -/
theorem boringConeRefinementRootMap_image_iff (z : Fin (O.width (n + levels 0))) :
    (∃ a, (O.boringConeRefinementRootMap B n F M S levels hs hl hS).endpoint a = some z) ↔
      (O.enum (n + levels 0) z).2.1 ∈
        (O.boringConeRefinement B n F M S levels hs hl hS (O.enum (n + levels 0) z).1).carrier := by
  let R := O.allLevelCompletedProduct B n F M S levels hs hl hS
  let hr := O.allLevelCompletedProduct_levels B n F M S levels hs hl hS
  let hR := O.allLevelCompletedProduct_boring B n F M S levels hs hl hS
  let A := O.allLevelConeModel B n
  let root := O.allConeOriginalRootTuple B n R levels hr hl hR
  let P := O.protectedRootPaths B n levels root
  let zA : Fin (A.ordered.width (levels 0)) := z
  have hroot (a : Fin (O.width n)) : HEq (P.node a (levels 0))
      (A.ordered.strongRootIndex R levels hr a) :=
    (heq_of_eq (O.protectedRootPaths_endpoint B n levels root a)).trans
      (O.allConeOriginalRootTuple_index B n R levels hr hl hR a)
  have hc := O.allConePathGraft_tail_carrier_iff B n R levels hr hl hR (levels 0) z
  change ((O.enum (n + levels 0) z).2.1 ∈
    (O.allConePathGraft B n R levels hr hl hR (O.enum (n + levels 0) z).1).carrier ↔
    (A.ordered.enum (levels 0) zA).2.1 ∈ (R (A.ordered.enum (levels 0) zA).1).carrier) at hc
  have hc' := hc.trans (A.ordered.selectedNodes_mem R levels 0 zA).symm
  rw [A.ordered.selectedNodes_zero_eq_roots R levels hr] at hc'
  constructor
  · rintro ⟨a, ha⟩
    apply hc'.2
    apply Finset.mem_image.mpr
    refine ⟨a, Finset.mem_univ _, ?_⟩
    have he : P.node a (levels 0) = z := Option.some.inj ha
    exact eq_of_heq ((hroot a).symm.trans (heq_of_eq he))
  · intro hz
    have hz' := hc'.1 hz
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz'
    refine ⟨a, ?_⟩
    change some (P.node a (levels 0)) = some z
    congr 1
    exact eq_of_heq ((hroot a).trans (heq_of_eq ha))

/-- Extending a tuple by the root map preserves and reflects its ambient
boringness. -/
theorem boringConeRefinementRootMap_tuple_ambient_iff
    (x : (O.toLevelEvolution B).RootTuple n) :
    let root := O.allConeOriginalRootTuple B n (O.allLevelCompletedProduct B n F M S levels hs hl hS) levels
      (O.allLevelCompletedProduct_levels B n F M S levels hs hl hS) hl
      (O.allLevelCompletedProduct_boring B n F M S levels hs hl hS)
    let P := O.protectedRootPaths B n levels root
    RootTuple.Boring (O.toLevelEvolution B) (fun a => P.node (x a) (levels 0)) ↔ x.Boring := by
  apply RootTuple.boring_image_iff (O.toLevelEvolution B) (O.parentEdges B) x _ (fun _ => True)
  · exact O.protectedRootPaths_boring B n levels _
  · intro a
    trivial

end OrderedForest
end BoringMilliken
