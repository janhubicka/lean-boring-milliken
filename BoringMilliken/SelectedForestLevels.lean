import BoringMilliken.CompressedForest
import BoringMilliken.StrongEvolutionParents

/-! # The selected strong product as an actual forest

A strong subtree, with its selected nodes and inherited ancestry, is an
ambient tree in its own right. Reuse Milliken's compressed source tree with
the identity selection; no branches are deleted at a selected source level.
-/
namespace BoringMilliken
open Milliken
open Milliken.GeneralTree
open Milliken.GeneralTree.CompressedSourceSelection

/-- Keep each selected source level of the strong tree. -/
def sourceIdentity : CompressedSourceSelection where
  indices := id
  zero := rfl
  strictMono := fun _ _ h => h

namespace Forest
variable {d : Nat} (T : Forest d)

/-- The selected strong trees, equipped with their own rooted-tree geometry. -/
noncomputable def selectedStrongForest (S : ∀ i, StrongSubtree (T i)) : Forest d :=
  fun i => compressedAmbientTree (S i) sourceIdentity

/-- Nodes on the common selected level, with their actual ambient coordinates. -/
abbrev SelectedLevel (S : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat) (n : Nat) :=
  {x : T.Level (levels n) // x.2.1 ∈ (S x.1).carrier}

/-- A compressed selected node is exactly the same ambient node with the
source-level membership and common-level equality made explicit. -/
def selectedNodeEquiv (S : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (i : Fin d) (n : Nat) :
    NodeAt (S i) sourceIdentity n ≃
      {x : T i // x ∈ (S i).carrier ∧ (T i).level x = levels n} where
  toFun x := ⟨x.1, x.2.1, x.2.2.trans (congrFun (hs i) n)⟩
  invFun x := ⟨x.1, x.2.1, x.2.2.trans (congrFun (hs i) n).symm⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

/-- Equivalence of the selected forest level and the actual ambient level
restricted to selected nodes. Tree coordinates are preserved. -/
noncomputable def selectedStrongLevelEquiv (S : ∀ i, StrongSubtree (T i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (n : Nat) :
    (T.selectedStrongForest S).Level n ≃ T.SelectedLevel S levels n where
  toFun x := by
    let z := CompressedSourceBridge.levelEquiv (S x.1) sourceIdentity n x.2
    exact ⟨⟨x.1, z.1, z.2.2.trans (congrFun (hs x.1) n)⟩, z.2.1⟩
  invFun x := by
    let i := x.1.1
    let z : NodeAt (S i) sourceIdentity n :=
      ⟨x.1.2.1, x.2, x.1.2.2.trans (congrFun (hs i) n).symm⟩
    exact ⟨i, (CompressedSourceBridge.levelEquiv (S i) sourceIdentity n).symm z⟩
  left_inv x := by
    rcases x with ⟨i, x⟩
    change (⟨i, (CompressedSourceBridge.levelEquiv (S i) sourceIdentity n).symm
      ((CompressedSourceBridge.levelEquiv (S i) sourceIdentity n) x)⟩ :
      (T.selectedStrongForest S).Level n) = ⟨i, x⟩
    exact congrArg (fun z => (⟨i, z⟩ : (T.selectedStrongForest S).Level n))
      ((CompressedSourceBridge.levelEquiv (S i) sourceIdentity n).symm_apply_apply x)
  right_inv x := by
    apply Subtype.ext
    rcases x with ⟨⟨i, x⟩, hx⟩
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Subtype.ext
    rfl

@[simp] theorem selectedStrongLevelEquiv_component (S : ∀ i, StrongSubtree (T i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (n : Nat)
    (x : (T.selectedStrongForest S).Level n) :
    ((T.selectedStrongLevelEquiv S levels hs n) x).1.1 = x.1 := rfl

/-- The inherited ancestry of selected nodes is their original ancestry. -/
theorem selectedStrongLevelEquiv_ancestor_iff (S : ∀ i, StrongSubtree (T i))
    (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) {n m : Nat}
    (x : (T.selectedStrongForest S).Level n) (y : (T.selectedStrongForest S).Level m) :
    (T.selectedStrongForest S).Ancestor x y ↔
      T.Ancestor ((T.selectedStrongLevelEquiv S levels hs n x).1)
        ((T.selectedStrongLevelEquiv S levels hs m y).1) := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  constructor
  · rintro ⟨hij, hxy⟩
    cases hij
    refine ⟨rfl, ?_⟩
    exact (node_le_iff (S i) sourceIdentity x.1 y.1).1 hxy
  · rintro ⟨hij, hxy⟩
    cases hij
    refine ⟨rfl, ?_⟩
    exact (node_le_iff (S i) sourceIdentity x.1 y.1).2 hxy


end Forest

namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T)
  (S : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat)
  (hs : ∀ i, (S i).levels = levels)

/-- The order-preserving enumeration of selected ambient nodes is a
bijection onto the entire corresponding selected level. -/
noncomputable def selectedIndexEquiv (n : Nat) :
    Fin (O.selectedNodes S levels n).card ≃ T.SelectedLevel S levels n := by
  let e := O.selectedSublevel S levels n
  let f : Fin (O.selectedNodes S levels n).card → T.SelectedLevel S levels n :=
    fun i => ⟨O.enum (levels n) (e.index i), O.selectedSublevel_mem S levels n i⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    apply e.injective
    apply (O.enum (levels n)).injective
    exact congrArg Subtype.val h
  · rintro ⟨x, hx⟩
    let z := (O.enum (levels n)).symm x
    have hz : z ∈ O.selectedNodes S levels n := by
      apply (O.selectedNodes_mem S levels n z).2
      change (O.enum (levels n) ((O.enum (levels n)).symm x)).2.1 ∈
        (S (O.enum (levels n) ((O.enum (levels n)).symm x)).1).carrier
      rw [(O.enum (levels n)).apply_symm_apply]
      exact hx
    obtain ⟨i, hi⟩ := (OrderedSublevel.mem_range_ofFinset (O.selectedNodes S levels n) z).2 hz
    refine ⟨i, ?_⟩
    apply Subtype.ext
    change O.enum (levels n) (e.index i) = x
    have hi' : e.index i = z := hi
    rw [hi']
    exact (O.enum (levels n)).apply_symm_apply x

@[simp] theorem selectedIndexEquiv_ambient (n : Nat)
    (i : Fin (O.selectedNodes S levels n).card) :
    ((O.selectedIndexEquiv S levels n) i).1 =
      O.enum (levels n) ((O.selectedSublevel S levels n).index i) := rfl

/-- The actual compressed-strong level in the inherited left-to-right order. -/
noncomputable def selectedStrongEnum (n : Nat) :
    Fin (O.selectedNodes S levels n).card ≃ (T.selectedStrongForest S).Level n :=
  (O.selectedIndexEquiv S levels n).trans (T.selectedStrongLevelEquiv S levels hs n).symm

@[simp] theorem selectedStrongEnum_ambient (n : Nat)
    (i : Fin (O.selectedNodes S levels n).card) :
    ((T.selectedStrongLevelEquiv S levels hs n) (O.selectedStrongEnum S levels hs n i)).1 =
      O.enum (levels n) ((O.selectedSublevel S levels n).index i) := by
  change ((T.selectedStrongLevelEquiv S levels hs n)
    ((T.selectedStrongLevelEquiv S levels hs n).symm ((O.selectedIndexEquiv S levels n) i))).1 = _
  rw [Equiv.apply_symm_apply]
  rfl

end OrderedForest
end BoringMilliken
