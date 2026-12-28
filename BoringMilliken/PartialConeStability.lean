import BoringMilliken.PartialConeFullDefaults
import BoringMilliken.StrongStabilityTransfer

/-! # Preserving a stable tuple in the protected refinement

At the protected level, the root image of an earlier stable tuple is stable
in the actual refined strong product. The proof uses the default path
comparison at every later selected level, not just at the new root.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree
set_option maxHeartbeats 1000000

variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (c : Fin (d + 1)) (n : Nat) (base : (T.without c).ProductLevel n)
  (S : ∀ i, StrongSubtree ((T.without c).coneForest n base i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
  (hS : (O.partialConeModel B c n base).ordered.BoringStrongProduct
    (O.partialConeModel B c n base).boringSystem S levels hs hl)

private theorem apply_heq {α β β' : Type} (hb : β = β') {f : α → β} {g : α → β'}
    (h : HEq f g) (x : α) : HEq (f x) (g x) := by
  cases hb
  cases h
  rfl

private theorem enum_component_heq {s t : Nat} (h : s = t)
    (a : Fin (O.width s)) (b : Fin (O.width t)) (hab : HEq a b) :
    (O.enum s a).1 = (O.enum t b).1 := by
  cases h
  cases hab
  rfl

private theorem stableAt_cast {E : LevelEvolution} {κ : Type u} (D : E.ParentEdges)
    (a : Fin (E.width 0)) (colour : (n : Nat) → E.BoringRootTuple n → κ)
    {s t : Nat} (he : s = t) (x : E.BoringRootTuple s)
    (hx : E.DefaultStableAt D a colour s x) :
    E.DefaultStableAt D a colour t (RootTuple.castBoringLevel he x) := by
  cases he
  exact hx

private theorem castBoring_roundtrip {E : LevelEvolution} {s t : Nat} (he : s = t)
    (x : E.BoringRootTuple s) :
    RootTuple.castBoringLevel he.symm (RootTuple.castBoringLevel he x) = x := by
  cases he
  rfl

/-- Regard an original boring tuple's root image as a boring tuple of the
protected refinement. -/
noncomputable def partialConeRefinementBoringTuple (x : (O.toLevelEvolution B).BoringRootTuple n) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let levs := ProtectedInitialLevels.levels n levels
    let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
    (O.strongEvolution B G levs hG (ProtectedInitialLevels.levels_strictMono n levels hl)).BoringRootTuple n := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  exact ⟨O.boringConeRefinementTuple B n F M S levels hs hl hS x.1,
    (O.boringConeRefinementTuple_boring_iff B n F M S levels hs hl hS x.1).2 x.2⟩

/-- A stable boring product tuple at the protected level remains stable
after its root image is interpreted inside the refined strong product. -/
theorem partialConeRefinement_stable_in_refinement {κ : Type u}
    (colour : (k : Nat) → (O.toLevelEvolution B).BoringRootTuple k → κ)
    (orig : O.BoringProductTuple B n)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (hx : (O.toLevelEvolution B).DefaultStableAt (O.parentEdges B) (O.rootIndexEquiv.symm c) colour n
      (O.boringProductRootEquiv B n orig)) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let levs := ProtectedInitialLevels.levels n levels
    let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
    let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
    let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
    let E := O.strongEvolution B G levs hG hlevs
    let roots := O.strongRootToAmbient G levs hG B hlevs
    let x := O.boringProductRootEquiv B n orig
    let xS := O.partialConeRefinementBoringTuple B c n base S levels hs hl hS x
    E.DefaultStableAt (O.strongEvolutionParentEdges B G levs hG hlevs)
      (roots.symm (O.rootIndexEquiv.symm c))
      (O.strongSelectedRootColour B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring colour) n xS := by
  let H := O.toLevelEvolution B
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
  let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
  let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
  let E := O.strongEvolution B G levs hG hlevs
  let roots := O.strongRootToAmbient G levs hG B hlevs
  let a := O.rootIndexEquiv.symm c
  let aS := roots.symm a
  let x := O.boringProductRootEquiv B n orig
  let xS := O.partialConeRefinementBoringTuple B c n base S levels hs hl hS x
  let xA := O.strongBoringRootTupleToAmbient B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring n xS
  let P := O.boringConeRefinementRootPaths B n F M S levels hs hl hS
  let hp := O.boringConeRefinementRootPaths_boring B n F M S levels hs hl hS
  let y := RootTuple.image H x P hp
  have hlev : levs n = n + levels 0 := by simpa using ProtectedInitialLevels.levels_tail n levels 0
  have htup := O.boringConeRefinementTuple_ambient B n F M S levels hs hl hS x.1
  have hpoint (b : Fin (H.width 0)) : HEq (xA.1 b) (y.1 b) :=
    apply_heq (congrArg (fun k => Fin (O.width k)) hlev) htup b
  have hcast : RootTuple.castBoringLevel hlev xA = y := by
    apply Subtype.ext
    funext b
    apply eq_of_heq
    exact (RootTuple.castLevel_apply_heq hlev xA.1 b).trans (hpoint b)
  have hy : H.DefaultStableAt (O.parentEdges B) a colour (n + levels 0) y :=
    O.partialConeRefinement_preserves_stableAt B c n base S levels hs hl hS colour orig hfirst hx
  have hxA : H.DefaultStableAt (O.parentEdges B) a colour (levs n) xA := by
    have ht := stableAt_cast (O.parentEdges B) a colour hlev.symm y hy
    rw [← hcast, castBoring_roundtrip] at ht
    exact ht
  have hroot : roots aS = a := roots.apply_symm_apply a
  let p := (O.selectedSublevel G levs n).index (xS.1 aS)
  let w := P.node (x.1 a) (levels 0)
  have hidx : xA.1 a = p := by
    have he := O.strongRootTupleToAmbient_apply B G levs hG hlevs n xS.1 aS
    change xA.1 (roots aS) = p at he
    rw [hroot] at he
    exact he
  have hpw : HEq p w := (heq_of_eq hidx.symm).trans (hpoint a)
  have hcomp : (O.enum (levs n) p).1 = c := by
    have he := O.enum_component_heq hlev p w hpw
    have ha := O.shifted_root_ancestor B n (levels 0) w
    have hrt := (O.shiftedEdges B n).root_node P (x.1 a) (levels 0)
    change (O.shiftedEdges B n).root (levels 0) w = x.1 a at hrt
    rw [hrt] at ha
    have hc := O.boringProductRootEquiv_component_label B n orig c
    exact he.trans (ha.1.symm.trans hc)
  have hpaths := O.partialConeRefinement_all_default_paths B c n base S levels hs hl hS hfirst n
    (xS.1 aS) hcomp
  apply O.strongSelected_defaultStableAt_of_ambient B G levs hG hlevs hbor colour n aS xS hpaths
  rw [hroot]
  exact hxA

/-- At any selected level, ambient stability of a boring tuple transfers
to stability of that tuple in the protected refinement. -/
theorem partialConeRefinement_selected_stable_of_ambient {κ : Type u}
    (colour : (k : Nat) → (O.toLevelEvolution B).BoringRootTuple k → κ)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (m : Nat) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let levs := ProtectedInitialLevels.levels n levels
    let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
    let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
    let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
    let E := O.strongEvolution B G levs hG hlevs
    let roots := O.strongRootToAmbient G levs hG B hlevs
    ∀ x : E.BoringRootTuple m,
      (O.toLevelEvolution B).DefaultStableAt (O.parentEdges B) (O.rootIndexEquiv.symm c) colour (levs m)
        (O.strongBoringRootTupleToAmbient B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring m x) →
      E.DefaultStableAt (O.strongEvolutionParentEdges B G levs hG hlevs)
        (roots.symm (O.rootIndexEquiv.symm c))
        (O.strongSelectedRootColour B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring colour) m x := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
  let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
  let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
  let E := O.strongEvolution B G levs hG hlevs
  let roots := O.strongRootToAmbient G levs hG B hlevs
  let a := O.rootIndexEquiv.symm c
  let aS := roots.symm a
  dsimp only
  intro x hx
  let xA := O.strongBoringRootTupleToAmbient B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring m x
  let v := (O.boringProductRootEquiv B (levs m)).symm xA
  have hv : O.boringProductRootEquiv B (levs m) v = xA :=
    (O.boringProductRootEquiv B (levs m)).apply_symm_apply xA
  have hc := O.boringProductRootEquiv_component_label B (levs m) v c
  rw [hv] at hc
  have hroot : roots aS = a := roots.apply_symm_apply a
  have hidx : xA.1 a = (O.selectedSublevel G levs m).index (x.1 aS) := by
    have he := O.strongRootTupleToAmbient_apply B G levs hG hlevs m x.1 aS
    change xA.1 (roots aS) = _ at he
    rw [hroot] at he
    exact he
  rw [hidx] at hc
  have hpaths := O.partialConeRefinement_all_default_paths B c n base S levels hs hl hS hfirst m
    (x.1 aS) hc
  apply O.strongSelected_defaultStableAt_of_ambient B G levs hG hlevs hbor colour m aS x hpaths
  rw [hroot]
  exact hx

end OrderedForest
end BoringMilliken
