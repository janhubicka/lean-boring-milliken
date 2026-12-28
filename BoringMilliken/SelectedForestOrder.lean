import BoringMilliken.SelectedForestLevels
import BoringMilliken.StrongPathGeometry

/-! # The inherited order on the selected strong forest

At each selected level the nodes are enumerated in the original forest
order. Parent decoding identifies actual children in the selected forest
with exactly the edges of the selected level evolution.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken.GeneralTree
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat)
  (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)

/-- The selected enumerations preserve the actual ambient ancestor order. -/
theorem selectedStrongEnum_ancestor_iff {n m : Nat}
    (i : Fin (O.selectedNodes S levels n).card)
    (j : Fin (O.selectedNodes S levels m).card) :
    (T.selectedStrongForest S).Ancestor (O.selectedStrongEnum S levels hs n i)
      (O.selectedStrongEnum S levels hs m j) ↔
    T.Ancestor (O.enum (levels n) ((O.selectedSublevel S levels n).index i))
      (O.enum (levels m) ((O.selectedSublevel S levels m).index j)) := by
  rw [T.selectedStrongLevelEquiv_ancestor_iff S levels hs]
  rw [O.selectedStrongEnum_ambient S levels hs n i, O.selectedStrongEnum_ambient S levels hs m j]

/-- Across consecutive selected levels, actual ancestry is equivalent to
the parent relation of the selected evolution. -/
theorem selectedStrongEnum_parent_iff (n : Nat)
    (i : Fin (O.selectedNodes S levels n).card)
    (j : Fin (O.selectedNodes S levels (n + 1)).card) :
    (T.selectedStrongForest S).Ancestor (O.selectedStrongEnum S levels hs n i)
      (O.selectedStrongEnum S levels hs (n + 1) j) ↔
      (O.strongEvolutionParentEdges B S levels hs hlevels).parent n j = i := by
  let E := O.strongEvolution B S levels hs hlevels
  let D := O.strongEvolutionParentEdges B S levels hs hlevels
  let C := T.selectedStrongForest S
  let en := O.selectedStrongEnum S levels hs
  have hanc : C.Ancestor (en n (D.parent n j)) (en (n + 1) j) := by
    apply (O.selectedStrongEnum_ancestor_iff S levels hs _ _).2
    have h := O.strongEvolution_target_ancestor B S levels hs hlevels n (D.parent n j) (D.child n j)
    change T.Ancestor _ (O.enum (levels (n + 1))
      ((O.selectedSublevel S levels (n + 1)).index (E.target n (D.parent n j) (D.child n j)))) at h
    have he : E.target n (D.parent n j) (D.child n j) = j := D.target_eq n j
    have hc := congrArg (fun z => O.enum (levels (n + 1))
      ((O.selectedSublevel S levels (n + 1)).index z)) he
    exact hc ▸ h
  constructor
  · intro hi
    have he := C.ancestor_unique (en n i) (en n (D.parent n j)) (en (n + 1) j) hi hanc
    exact ((en n).injective he).symm
  · intro he
    rw [← he]
    exact hanc

/-- The actual selected strong forest with its inherited level order. -/
noncomputable def selectedStrongOrdered : OrderedForest (T.selectedStrongForest S) where
  width n := (O.selectedNodes S levels n).card
  enum := O.selectedStrongEnum S levels hs
  coherent := by
    intro n x y hxy a b
    let C := T.selectedStrongForest S
    let en := O.selectedStrongEnum S levels hs
    let E := O.strongEvolution B S levels hs hlevels
    let D := O.strongEvolutionParentEdges B S levels hs hlevels
    let ja := (en (n + 1)).symm (C.nextNode (en n x) a)
    let jb := (en (n + 1)).symm (C.nextNode (en n y) b)
    have ha : D.parent n ja = x := by
      apply (O.selectedStrongEnum_parent_iff B S levels hs hlevels n x ja).1
      change C.Ancestor (en n x) (en (n + 1) ja)
      rw [(en (n + 1)).apply_symm_apply]
      exact C.ancestor_next _ a
    have hb : D.parent n jb = y := by
      apply (O.selectedStrongEnum_parent_iff B S levels hs hlevels n y jb).1
      change C.Ancestor (en n y) (en (n + 1) jb)
      rw [(en (n + 1)).apply_symm_apply]
      exact C.ancestor_next _ b
    have hp : D.parent n ja < D.parent n jb := by rw [ha, hb]; exact hxy
    have h := E.target_order n (D.parent n ja) (D.parent n jb) hp (D.child n ja) (D.child n jb)
    change ja < jb
    have hea : E.target n (D.parent n ja) (D.child n ja) = ja := D.target_eq n ja
    have heb : E.target n (D.parent n jb) (D.child n jb) = jb := D.target_eq n jb
    exact lt_of_le_of_lt (le_of_eq hea.symm) (lt_of_lt_of_le h (le_of_eq heb))

end OrderedForest
end BoringMilliken
