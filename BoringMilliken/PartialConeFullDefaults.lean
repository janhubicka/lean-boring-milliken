import BoringMilliken.PartialConeBoundary
import BoringMilliken.StrongDefaultPaths

/-! # Default paths across the protected prefix

The first-component boundary follows defaults before, across, and after the
protected frontier. Thus its selected default paths agree with ambient
defaults even when their starting level is below the frontier.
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

private theorem castLevel_heq {s t : Nat} (he : s = t) (z : Fin (O.width s)) :
    HEq (O.castLevel he z) z := by cases he; rfl

private theorem castLevel_component {s t : Nat} (he : s = t) (z : Fin (O.width s)) :
    (O.enum t (O.castLevel he z)).1 = (O.enum s z).1 := by cases he; rfl

private theorem pathNode_heq {E : LevelEvolution} (P : E.PathFamily)
    (a : Fin (E.width 0)) {k l : Nat} (he : k = l) : HEq (P.node a k) (P.node a l) := by
  cases he
  rfl

private theorem defaultPath_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (a : Fin (E₁.width 0)) (b : Fin (E₂.width 0)) (hab : HEq a b)
    {k l : Nat} (hk : k = l) : HEq (E₁.defaultPath a k) (E₂.defaultPath b l) := by
  cases he
  cases hab
  cases hk
  rfl

/-- Every selected boundary in the first component follows the original
default path, including those below and across the protected frontier. -/
theorem partialConeRefinement_boundary_default
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (m : Nat) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let levs := ProtectedInitialLevels.levels n levels
    let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
    let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
    let gap := strongGap levs m
    let hh := strongGap_eq levs hlevs m
    ∀ a : Fin (O.width (levs m + 1)), (O.enum (levs m + 1) a).1 = c →
      O.strongBoundary B G levs m a →
      ∃ w, (O.strongBoundaryMap B G levs hG m gap hh).endpoint a = some w ∧
        HEq w (((O.toLevelEvolution B).tail (levs m + 1)).defaultPath a gap) := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
  let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
  let H := O.toLevelEvolution B
  let gap := strongGap levs m
  let hh := strongGap_eq levs hlevs m
  let Q := O.strongBoundaryMap B G levs hG m gap hh
  dsimp only
  intro a hc ha
  by_cases hbefore : m + 1 < n
  · have hgap : gap = 0 := ProtectedInitialLevels.gap_before n levels m hbefore
    have hactive : Q.active a := (O.strongBoundaryMap_active B G levs hG m gap hh a).2 ha
    cases hw : Q.endpoint a with
    | none => exact False.elim (hactive hw)
    | some w =>
        refine ⟨w, rfl, ?_⟩
        have hp := Q.paths_agree B a w hw
        have hzero : HEq ((Q.paths B).node a gap) a :=
          (pathNode_heq (Q.paths B) a hgap).trans (heq_of_eq ((Q.paths B).start a))
        have hd : HEq ((H.tail (levs m + 1)).defaultPath a gap) a := by
          have he := defaultPath_heq (show H.tail (levs m + 1) = H.tail (levs m + 1) from rfl)
            a a HEq.rfl hgap
          exact he.trans HEq.rfl
        exact (heq_of_eq hp.symm).trans (hzero.trans hd.symm)
  · by_cases hcross : m + 1 = n
    · let R := O.allLevelCompletedProduct B n F M S levels hs hl hS
      let hr := O.allLevelCompletedProduct_levels B n F M S levels hs hl hS
      let hR := O.allLevelCompletedProduct_boring B n F M S levels hs hl hS
      let root := O.allConeOriginalRootTuple B n R levels hr hl hR
      let paths := O.allConeOriginalBoundaryPaths B n R levels hr hl
      let hsource := ProtectedInitialLevels.cross_source n levels m hcross
      let b := O.castLevel hsource a
      have hab : HEq a b := (O.castLevel_heq hsource a).symm
      have hb : (O.enum n b).1 = c := (O.castLevel_component hsource a).trans hc
      have hleft : ∀ i : Fin (F.width 0), b < (F.index 0).index i := by
        intro i
        have hi := O.partialCone_freeIndex_other_component B c n base 0 i
        have hi' : (O.enum n ((F.index 0).index i)).1 ≠ c := by simpa using hi
        exact O.firstComponent_before_other B c hfirst n b ((F.index 0).index i) hb hi'
      have hdefault := O.boringConeRefinementRootPaths_left_default_original B n F M S levels hs hl hS b hleft
      obtain ⟨w, hw, hwroot⟩ := O.protectedPathGraft_cross_endpoint B n levels hl root paths m hcross a b hab
      have hp := O.protectedRootPaths_endpoint B n levels root b
      have hgap : gap = levels 0 := ProtectedInitialLevels.gap_cross n levels m hcross
      have he : H.tail (levs m + 1) = H.tail n := congrArg H.tail hsource
      have hd := defaultPath_heq he a b hab hgap
      exact ⟨w, hw, hwroot.trans ((heq_of_eq hp.symm).trans ((heq_of_eq hdefault).trans hd.symm))⟩
    · have htail : n ≤ m := by omega
      let hsource := ProtectedInitialLevels.tail_source n levels m htail
      let b := O.castLevel hsource a
      have hab : HEq a b := (O.castLevel_heq hsource a).symm
      have hb : (O.enum (n + (levels (m - n) + 1)) b).1 = c :=
        (O.castLevel_component hsource a).trans hc
      obtain ⟨w, hw, hwd⟩ := O.partialConeRefinement_tail_boundary_default B c n base S levels hs hl hS
        hfirst m htail a b hab hb ha
      have hgap : gap = strongGap levels (m - n) := ProtectedInitialLevels.gap_tail n levels m htail
      have he : (H.tail n).tail (levels (m - n) + 1) = H.tail (levs m + 1) :=
        (H.tail_tail n (levels (m - n) + 1)).trans (congrArg H.tail hsource.symm)
      have hd := defaultPath_heq he b a hab.symm hgap.symm
      exact ⟨w, hw, hwd.trans hd⟩

/-- The first component of the entire protected graft satisfies the reusable
default-boundary interface. -/
theorem partialConeRefinement_boundaryDefaultsAt
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let levs := ProtectedInitialLevels.levels n levels
    let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
    O.StrongBoundaryDefaultAt B G levs hG (ProtectedInitialLevels.levels_strictMono n levels hl) c := by
  dsimp only [StrongBoundaryDefaultAt]
  intro m a hc ha
  exact O.partialConeRefinement_boundary_default B c n base S levels hs hl hS hfirst m a hc ha

/-- Starting at any selected level, not just at the protected frontier,
the first component's selected default paths agree with ambient defaults. -/
theorem partialConeRefinement_all_default_paths
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (m : Nat) :
    let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
    let M := O.partialConeModel B c n base
    let G := O.boringConeRefinement B n F M S levels hs hl hS
    let levs := ProtectedInitialLevels.levels n levels
    let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
    let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
    let E := O.strongEvolution B G levs hG hlevs
    ∀ (i : Fin (E.width m)), (O.enum (levs m) ((O.selectedSublevel G levs m).index i)).1 = c →
      ∀ t, HEq ((O.selectedSublevel G levs (m + t)).index ((E.tail m).defaultPath i t))
        (((O.toLevelEvolution B).tail (levs m)).defaultPath
          ((O.selectedSublevel G levs m).index i) (strongOffset levs m t)) := by
  let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
  let M := O.partialConeModel B c n base
  let G := O.boringConeRefinement B n F M S levels hs hl hS
  let levs := ProtectedInitialLevels.levels n levels
  let hG := O.boringConeRefinement_levels B n F M S levels hs hl hS
  let hlevs := ProtectedInitialLevels.levels_strictMono n levels hl
  exact O.strongEvolution_default_path_of_boundary B G levs hG hlevs c
    (O.partialConeRefinement_boundaryDefaultsAt B c n base S levels hs hl hS hfirst) m

end OrderedForest
end BoringMilliken
