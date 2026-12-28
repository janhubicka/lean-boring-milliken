import BoringMilliken.SublevelConditioning
import BoringMilliken.EndpointPaths

/-! # A level evolution conditioned on a fixed boring branch

The free nodes form ordered sublevels closed under children, with a
predecessor for each later node. The fixed branch lies to their left and
each of its edges is boring. No independence of the free nodes is assumed.
-/
namespace BoringMilliken
namespace LevelEvolution

/-- Geometry and boringness needed to condition all free levels on a
single distinguished branch. -/
structure BranchConditioning (E : LevelEvolution) where
  freeWidth : Nat → Nat
  freeIndex : ∀ k, OrderedSublevel (freeWidth k) (E.width k)
  node : ∀ k, Fin (E.width k)
  child : ∀ k, E.child k (node k)
  child_target : ∀ k, E.target k (node k) (child k) = node (k + 1)
  edge_boring : ∀ k, (E.safety k).boring (Prescription.empty.insert (node k) (child k))
  free_right : ∀ k i, node k < (freeIndex k).index i
  child_closed : ∀ k i (v : E.child k ((freeIndex k).index i)),
    ∃ j, (freeIndex (k + 1)).index j = E.target k ((freeIndex k).index i) v
  predecessor : ∀ k j, ∃ (i : Fin (freeWidth k)) (v : E.child k ((freeIndex k).index i)),
    E.target k ((freeIndex k).index i) v = (freeIndex (k + 1)).index j

namespace BranchConditioning
variable {E : LevelEvolution} (C : BranchConditioning E)

/-- The singleton partial prescription of the branch edge at this level. -/
def branchMap (k : Nat) : Prescription (E.child k) :=
  Prescription.empty.insert (C.node k) (C.child k)

theorem branchMap_boring (k : Nat) : (E.safety k).boring (C.branchMap k) := C.edge_boring k

@[simp] theorem branchMap_node (k : Nat) :
    C.branchMap k (C.node k) = some (C.child k) := Prescription.insert_self _ _ _

theorem branchMap_free (k : Nat) (i : Fin (C.freeWidth k)) :
    C.branchMap k ((C.freeIndex k).index i) = none := by
  have h : C.node k ≠ (C.freeIndex k).index i := by
    have hr := C.free_right k i
    omega
  rw [branchMap, Prescription.insert_ne _ _ _ _ h]
  rfl

theorem branchMap_before (k : Nat) (x : Fin (E.width k)) (hx : x < C.node k) :
    C.branchMap k x = none := by
  have h : C.node k ≠ x := by omega
  rw [branchMap, Prescription.insert_ne _ _ _ _ h]
  rfl

/-- The free child target is the selected index of its original child. -/
noncomputable def freeTarget (k : Nat) (i : Fin (C.freeWidth k))
    (v : E.child k ((C.freeIndex k).index i)) : Fin (C.freeWidth (k + 1)) :=
  Classical.choose (C.child_closed k i v)

theorem freeTarget_index (k : Nat) (i : Fin (C.freeWidth k))
    (v : E.child k ((C.freeIndex k).index i)) :
    (C.freeIndex (k + 1)).index (C.freeTarget k i v) =
      E.target k ((C.freeIndex k).index i) v :=
  Classical.choose_spec (C.child_closed k i v)

/-- The remaining trees with the branch-conditioned ordered-safety system. -/
noncomputable def freeEvolution : LevelEvolution where
  width := C.freeWidth
  child k i := E.child k ((C.freeIndex k).index i)
  target := C.freeTarget
  target_order := by
    intro k i j hij a b
    apply ((C.freeIndex (k + 1)).lt_iff _ _).1
    rw [C.freeTarget_index, C.freeTarget_index]
    exact E.target_order k _ _ (((C.freeIndex k).lt_iff i j).2 hij) a b
  safety k := (E.safety k).conditionedSublevel (C.freeIndex k) (C.branchMap k)
    (C.branchMap_boring k) (C.branchMap_free k)

theorem freeEvolution_boring_iff (k : Nat)
    (f : Prescription (C.freeEvolution.child k)) :
    (C.freeEvolution.safety k).boring f ↔
      (E.safety k).boring ((C.branchMap k).overlay (f.liftSublevel (C.freeIndex k))) := Iff.rfl

/-- Every later free node has a free parent. -/
theorem freeTarget_surjective (k : Nat) (j : Fin (C.freeWidth (k + 1))) :
    ∃ (i : Fin (C.freeWidth k)) (v : C.freeEvolution.child k i),
      C.freeEvolution.target k i v = j := by
  obtain ⟨i, v, hv⟩ := C.predecessor k j
  refine ⟨i, v, ?_⟩
  apply (C.freeIndex (k + 1)).injective
  exact (C.freeTarget_index k i v).trans hv

/-- The conditioned evolution retains an actual parent-and-child decoder. -/
noncomputable def freeParentEdges : C.freeEvolution.ParentEdges where
  parent k j := Classical.choose (C.freeTarget_surjective k j)
  child k j := Classical.choose (Classical.choose_spec (C.freeTarget_surjective k j))
  target_eq k j := Classical.choose_spec (Classical.choose_spec (C.freeTarget_surjective k j))

end BranchConditioning
end LevelEvolution
end BoringMilliken
