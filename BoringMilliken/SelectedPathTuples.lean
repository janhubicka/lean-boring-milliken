import BoringMilliken.StrongHomogeneousTransfer

/-! # Tuple images on a selected strong product

A full boring path map into a selected level transports arbitrary source
tuples to actual tuples of the selected evolution. The comparison is joint:
no independence of coordinates is assumed.
-/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat)
  (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
  (m s h : Nat) (he : levels m = s + h)
  (P : ((O.toLevelEvolution B).tail s).PathFamily)
  (hP : P.Boring (fun _ => True) h)
  (hselected : ∀ a, (O.enum (s + h) (P.node a h)).2.1 ∈
    (S (O.enum (s + h) (P.node a h)).1).carrier)

private theorem castLevel_selected (S : ∀ i, StrongSubtree (T i)) {u v : Nat}
    (he : u = v) (z : Fin (O.width v))
    (hz : (O.enum v z).2.1 ∈ (S (O.enum v z).1).carrier) :
    (O.enum u (O.castLevel he.symm z)).2.1 ∈ (S (O.enum u (O.castLevel he.symm z)).1).carrier := by
  cases he
  exact hz

private theorem castLevel_heq {u v : Nat} (he : u = v) (z : Fin (O.width v)) :
    HEq (O.castLevel he.symm z) z := by
  cases he
  rfl

include hselected in
private theorem selectedPathIndex_mem (a : Fin (O.width s)) :
    O.castLevel he.symm (P.node a h) ∈ O.selectedNodes S levels m := by
  apply (O.selectedNodes_mem S levels m _).2
  exact O.castLevel_selected S he (P.node a h) (hselected a)

/-- Index a path endpoint in the actual selected level. -/
noncomputable def selectedPathIndex (a : Fin (O.width s)) :
    Fin (O.selectedNodes S levels m).card :=
  Classical.choose ((OrderedSublevel.mem_range_ofFinset (O.selectedNodes S levels m)
    (O.castLevel he.symm (P.node a h))).2 (O.selectedPathIndex_mem B S levels m s h he P hselected a))

theorem selectedPathIndex_ambient (a : Fin (O.width s)) :
    HEq ((O.selectedSublevel S levels m).index (O.selectedPathIndex B S levels m s h he P hselected a))
      (P.node a h) := by
  have hc : HEq (O.castLevel he.symm (P.node a h)) (P.node a h) := O.castLevel_heq he (P.node a h)
  exact (heq_of_eq (Classical.choose_spec ((OrderedSublevel.mem_range_ofFinset (O.selectedNodes S levels m)
    (O.castLevel he.symm (P.node a h))).2 (O.selectedPathIndex_mem B S levels m s h he P hselected a)))).trans hc

/-- Apply the path map to each entry of an original root tuple and read its
image as a tuple on the selected strong product. -/
noncomputable def selectedPathTuple (x : (O.toLevelEvolution B).RootTuple s) :
    (O.strongEvolution B S levels hs hl).RootTuple m :=
  fun a => O.selectedPathIndex B S levels m s h he P hselected
    (x (O.strongRootToAmbient S levels hs B hl a))

/-- The selected tuple has precisely the actual ambient path endpoints. -/
theorem selectedPathTuple_ambient (x : (O.toLevelEvolution B).RootTuple s) :
    HEq (O.strongRootTupleToAmbient B S levels hs hl m
      (O.selectedPathTuple B S levels hs hl m s h he P hselected x))
      (fun a => P.node (x a) h : (O.toLevelEvolution B).RootTuple (s + h)) := by
  apply Function.hfunext rfl
  intro a b hab
  cases hab
  change HEq ((O.selectedSublevel S levels m).index
    (O.selectedPathIndex B S levels m s h he P hselected
      (x ((O.strongRootToAmbient S levels hs B hl) ((O.strongRootToAmbient S levels hs B hl).symm a)))))
    (P.node (x a) h)
  rw [(O.strongRootToAmbient S levels hs B hl).apply_symm_apply]
  exact O.selectedPathIndex_ambient B S levels m s h he P hselected (x a)

include hP in
/-- The path image is boring in the selected strong product exactly when
the original tuple is boring. -/
theorem selectedPathTuple_boring_iff (hS : O.BoringStrongProduct B S levels hs hl)
    (x : (O.toLevelEvolution B).RootTuple s) :
    (O.selectedPathTuple B S levels hs hl m s h he P hselected x).Boring ↔ x.Boring := by
  have hcmp := O.strongRootTuple_boring_iff_ambient B S levels hs hl
    hS.ambient_root_boring hS.boundary_boring m
    (O.selectedPathTuple B S levels hs hl m s h he P hselected x)
  have ha := RootTuple.boring_heq rfl he
    (O.selectedPathTuple_ambient B S levels hs hl m s h he P hselected x)
  have hb := RootTuple.boring_image_iff (O.toLevelEvolution B) (O.parentEdges B)
    x P (fun _ => True) hP (fun _ => trivial)
  exact hcmp.trans (ha.trans hb)

end OrderedForest
end BoringMilliken
