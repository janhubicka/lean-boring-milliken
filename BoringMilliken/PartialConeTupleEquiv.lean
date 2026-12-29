import BoringMilliken.PartialConeNewStability
import BoringMilliken.SelectedPathEquiv

/-! # Exact finite requirement lists after a cone refinement

The boring tuples at the protected frontier are transported bijectively
by the actual root extension; below it, they are transported identically
on ambient nodes. Both maps preserve every previously stable tuple.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree
set_option maxHeartbeats 1500000

variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (c : Fin (d + 1)) (n : Nat) (base : (T.without c).ProductLevel n)
  (S : ∀ i, StrongSubtree ((T.without c).coneForest n base i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
  (hS : (O.partialConeModel B c n base).ordered.BoringStrongProduct
    (O.partialConeModel B c n base).boringSystem S levels hs hl)

/-- Exact transport at the frontier. -/
noncomputable def partialConeRefinementFrontierEquiv :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let levs := ProtectedInitialLevels.levels n levels
    let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
    let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
    (O.toLevelEvolution B).BoringRootTuple n ≃ (O.strongEvolution B G levs hG hlevs).BoringRootTuple n := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
  let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
  let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
  let P := O.boringConeRefinementRootPaths B n F M S levels hs hl hS
  have hc : ∀ z : Fin (O.width (n + levels 0)), (O.enum (n + levels 0) z).2.1 ∈
    (G (O.enum (n + levels 0) z).1).carrier → ∃ a, P.node a (levels 0) = z := by
    intro z hz
    obtain ⟨a, ha⟩ := (O.boringConeRefinementRootMap_image_iff B n F M S levels hs hl hS z).2 hz
    exact ⟨a, Option.some.inj ha⟩
  exact O.selectedPathBoringTupleEquiv B G levs hG hlevs n n (levels 0)
    (by simpa using ProtectedInitialLevels.levels_tail n levels 0) P
    (O.boringConeRefinementRootPaths_boring B n F M S levels hs hl hS)
    (O.boringConeRefinementRootPaths_selected B n F M S levels hs hl hS) hc hbor

@[simp] theorem partialConeRefinementFrontierEquiv_apply
    (x : (O.toLevelEvolution B).BoringRootTuple n) :
    O.partialConeRefinementFrontierEquiv B c n base S levels hs hl hS x =
      O.partialConeRefinementBoringTuple B c n base S levels hs hl hS x := by
  apply Subtype.ext
  rfl

/-- Exact transport on every unchanged earlier level. -/
noncomputable def partialConeRefinementEarlierEquiv (m : Nat) (hm : m < n) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let levs := ProtectedInitialLevels.levels n levels
    let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
    let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
    (O.toLevelEvolution B).BoringRootTuple m ≃ (O.strongEvolution B G levs hG hlevs).BoringRootTuple m := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
  let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
  let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
  let P := ((O.toLevelEvolution B).tail m).defaultPathFamily
  exact O.selectedPathBoringTupleEquiv B G levs hG hlevs m m 0
    (by simpa using ProtectedInitialLevels.levels_before n levels hm) P
    (((O.toLevelEvolution B).tail m).defaultPathFamily_boring (fun _ => True) 0)
    (O.partialConeRefinement_prefix_path_selected B c n base S levels hs hl hS m hm)
    (fun z _ => ⟨z, P.start z⟩) hbor

@[simp] theorem partialConeRefinementEarlierEquiv_apply (m : Nat) (hm : m < n)
    (x : (O.toLevelEvolution B).BoringRootTuple m) :
    O.partialConeRefinementEarlierEquiv B c n base S levels hs hl hS m hm x =
      O.partialConeRefinementPrefixTuple B c n base S levels hs hl hS m hm x := by
  apply Subtype.ext
  rfl

/-- The exact frontier bijection is induced by the actual ambient root
extension, hence is coordinatewise an ancestor map. -/
theorem partialConeRefinementFrontierEquiv_ancestor
    (x : (O.toLevelEvolution B).BoringRootTuple n) (a : Fin (O.width 0)) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let levs := ProtectedInitialLevels.levels n levels
    let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
    let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
    let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
    T.Ancestor (O.enum n (x.1 a)) (O.enum (levs n)
      ((O.strongBoringRootTupleToAmbient B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring n
        (O.partialConeRefinementFrontierEquiv B c n base S levels hs hl hS x)).1 a)) := by
  unfold partialConeRefinementFrontierEquiv
  apply O.selectedPathBoringTupleEquiv_ancestor

/-- Below the frontier the bijection also preserves ambient ancestry. -/
theorem partialConeRefinementEarlierEquiv_ancestor (m : Nat) (hm : m < n)
    (x : (O.toLevelEvolution B).BoringRootTuple m) (a : Fin (O.width 0)) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let levs := ProtectedInitialLevels.levels n levels
    let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
    let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
    let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
    T.Ancestor (O.enum m (x.1 a)) (O.enum (levs m)
      ((O.strongBoringRootTupleToAmbient B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring m
        (O.partialConeRefinementEarlierEquiv B c n base S levels hs hl hS m hm x)).1 a)) := by
  unfold partialConeRefinementEarlierEquiv
  apply O.selectedPathBoringTupleEquiv_ancestor

end OrderedForest
end BoringMilliken
