import BoringMilliken.PartialConeStability

/-! # Preserving earlier stable levels

Every level strictly below the protected frontier is unchanged. Read an
earlier boring tuple as the same tuple in the selected strong product, and
transfer its ambient stability along the first-component default paths.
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

private theorem castLevel_mem (G : ∀ i, StrongSubtree (T i)) {s t : Nat} (he : s = t)
    (a : Fin (O.width t))
    (ha : (O.enum s (O.castLevel he.symm a)).2.1 ∈ (G (O.enum s (O.castLevel he.symm a)).1).carrier) :
    (O.enum t a).2.1 ∈ (G (O.enum t a).1).carrier := by
  cases he
  exact ha

private theorem apply_heq {α β β' : Type} (hb : β = β') {f : α → β} {g : α → β'}
    (h : HEq f g) (x : α) : HEq (f x) (g x) := by
  cases hb
  cases h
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

/-- Every ambient node on a level below the frontier remains selected. -/
theorem partialConeRefinement_prefix_selected (m : Nat) (hm : m < n) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    ∀ a : Fin (O.width (ProtectedInitialLevels.levels n levels m)),
      a ∈ O.selectedNodes G (ProtectedInitialLevels.levels n levels) m := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let R := O.allLevelCompletedProduct B n F M S levels hs hl hS
  let hr := O.allLevelCompletedProduct_levels B n F M S levels hs hl hS
  let hR := O.allLevelCompletedProduct_boring B n F M S levels hs hl hS
  let root := O.allConeOriginalRootTuple B n R levels hr hl hR
  let paths := O.allConeOriginalBoundaryPaths B n R levels hr hl
  exact O.protectedPathGraft_selected_full B n levels hl root paths m hm

/-- The zero-length path on an earlier level lands in the protected graft. -/
theorem partialConeRefinement_prefix_path_selected (m : Nat) (hm : m < n)
    (a : Fin (O.width m)) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let P := ((O.toLevelEvolution B).tail m).defaultPathFamily
    (O.enum (m + 0) (P.node a 0)).2.1 ∈ (G (O.enum (m + 0) (P.node a 0)).1).carrier := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let he : levs m = m := ProtectedInitialLevels.levels_before n levels hm
  let z := O.castLevel he.symm a
  have hz := O.partialConeRefinement_prefix_selected B c n base S levels hs hl hS m hm z
  have hmem := (O.selectedNodes_mem G levs m z).1 hz
  exact O.castLevel_mem G he a hmem

/-- The same earlier boring tuple, represented in the protected refinement. -/
noncomputable def partialConeRefinementPrefixTuple (m : Nat) (hm : m < n)
    (x : (O.toLevelEvolution B).BoringRootTuple m) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let levs := ProtectedInitialLevels.levels n levels
    let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
    (O.strongEvolution B G levs hG (ProtectedInitialLevels.levels_strictMono n levels hl)).BoringRootTuple m := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
  let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
  let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
  let he : levs m = m + 0 := by simpa using ProtectedInitialLevels.levels_before n levels hm
  let P := ((O.toLevelEvolution B).tail m).defaultPathFamily
  let hselected := O.partialConeRefinement_prefix_path_selected B c n base S levels hs hl hS m hm
  let z := O.selectedPathTuple B G levs hG hlevs m m 0 he P hselected x.1
  have hz : z.Boring := (O.selectedPathTuple_boring_iff B G levs hG hlevs m m 0 he P
    (((O.toLevelEvolution B).tail m).defaultPathFamily_boring (fun _ => True) 0) hselected hbor x.1).2 x.2
  exact ⟨z, hz⟩

/-- Reading a protected-prefix tuple in the ambient forest recovers exactly
the original boring tuple. -/
theorem partialConeRefinementPrefixTuple_ambient (m : Nat) (hm : m < n)
    (x : (O.toLevelEvolution B).BoringRootTuple m) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let levs := ProtectedInitialLevels.levels n levels
    let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
    let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
    let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
    let xS := O.partialConeRefinementPrefixTuple B c n base S levels hs hl hS m hm x
    let xA := O.strongBoringRootTupleToAmbient B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring m xS
    RootTuple.castBoringLevel (show levs m = m by exact ProtectedInitialLevels.levels_before n levels hm) xA = x := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
  let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
  let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
  let he : levs m = m + 0 := by simpa using ProtectedInitialLevels.levels_before n levels hm
  let P := ((O.toLevelEvolution B).tail m).defaultPathFamily
  let hselected := O.partialConeRefinement_prefix_path_selected B c n base S levels hs hl hS m hm
  let xS := O.partialConeRefinementPrefixTuple B c n base S levels hs hl hS m hm x
  let xA := O.strongBoringRootTupleToAmbient B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring m xS
  have htuple := O.selectedPathTuple_ambient B G levs hG hlevs m m 0 he P hselected x.1
  have hpoint (a : Fin ((O.toLevelEvolution B).width 0)) : HEq (xA.1 a) (x.1 a) :=
    apply_heq (congrArg (fun k => Fin (O.width k)) he) htuple a
  apply Subtype.ext
  funext a
  apply eq_of_heq
  exact (RootTuple.castLevel_apply_heq (ProtectedInitialLevels.levels_before n levels hm) xA.1 a).trans (hpoint a)

/-- Every previously stable tuple below the frontier remains stable in the
refined product, at the same protected level. -/
theorem partialConeRefinement_protects_earlier_stability {κ : Type u}
    (colour : (k : Nat) → (O.toLevelEvolution B).BoringRootTuple k → κ)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (m : Nat) (hm : m < n) (x : (O.toLevelEvolution B).BoringRootTuple m)
    (hx : (O.toLevelEvolution B).DefaultStableAt (O.parentEdges B) (O.rootIndexEquiv.symm c) colour m x) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let levs := ProtectedInitialLevels.levels n levels
    let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
    let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
    let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
    let E := O.strongEvolution B G levs hG hlevs
    let roots := O.strongRootToAmbient G levs hG B hlevs
    let xS := O.partialConeRefinementPrefixTuple B c n base S levels hs hl hS m hm x
    E.DefaultStableAt (O.strongEvolutionParentEdges B G levs hG hlevs)
      (roots.symm (O.rootIndexEquiv.symm c))
      (O.strongSelectedRootColour B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring colour) m xS := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
  let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
  let hbor := O.boringConeRefinement_boring B n F M S levels hs hl hS
  let xS := O.partialConeRefinementPrefixTuple B c n base S levels hs hl hS m hm x
  let xA := O.strongBoringRootTupleToAmbient B G levs hG hlevs hbor.ambient_root_boring hbor.boundary_boring m xS
  let he : levs m = m := ProtectedInitialLevels.levels_before n levels hm
  have hcast : RootTuple.castBoringLevel he xA = x :=
    O.partialConeRefinementPrefixTuple_ambient B c n base S levels hs hl hS m hm x
  have hxA : (O.toLevelEvolution B).DefaultStableAt (O.parentEdges B) (O.rootIndexEquiv.symm c) colour (levs m) xA := by
    have ht := stableAt_cast (O.parentEdges B) (O.rootIndexEquiv.symm c) colour he.symm x hx
    rw [← hcast, castBoring_roundtrip] at ht
    exact ht
  exact O.partialConeRefinement_selected_stable_of_ambient B c n base S levels hs hl hS colour hfirst m xS hxA

end OrderedForest
end BoringMilliken
