import BoringMilliken.BranchConditionedPaths
import BoringMilliken.RootTuples

/-! # Adjoining the fixed branch to a conditioned root tuple -/
namespace BoringMilliken
namespace LevelEvolution
namespace BranchConditioning
variable {E : LevelEvolution} (C : E.BranchConditioning)

/-- The branch edge together with all selected free paths, from level zero. -/
noncomputable def rootJointMaps (P : C.freeEvolution.PathFamily) : E.Maps :=
  fun k => (C.branchMap k).overlay ((P.induced (fun _ => True) k).liftSublevel (C.freeIndex k))

@[simp] theorem rootJointMaps_branch (P : C.freeEvolution.PathFamily) (k : Nat) :
    C.rootJointMaps P k (C.node k) = some (C.child k) :=
  Prescription.overlay_some (C.branchMap_node k)

@[simp] theorem rootJointMaps_free (P : C.freeEvolution.PathFamily) (k : Nat)
    (i : Fin (C.freeWidth k)) :
    C.rootJointMaps P k ((C.freeIndex k).index i) = P.induced (fun _ => True) k i := by
  change (C.branchMap k).overlay ((P.induced (fun _ => True) k).liftSublevel (C.freeIndex k))
    ((C.freeIndex k).index i) = _
  rw [Prescription.overlay_none (C.branchMap_free k i)]
  let f : Prescription (fun i : Fin (C.freeWidth k) => E.child k ((C.freeIndex k).index i)) :=
    P.induced (fun _ => True) k
  exact Prescription.liftSublevel_selected (C.freeIndex k) f i

/-- The safely completed ambient family follows the branch and free paths. -/
noncomputable def rootJointPaths (P : C.freeEvolution.PathFamily) : E.PathFamily :=
  E.completedPaths (C.rootJointMaps P)

theorem rootJointPaths_boring (P : C.freeEvolution.PathFamily) (h : Nat)
    (hP : P.Boring (fun _ => True) h) :
    (C.rootJointPaths P).Boring (fun _ => True) h := by
  intro k hk
  change (E.safety k).boring ((E.completedPaths (C.rootJointMaps P)).induced (fun _ => True) k)
  rw [PathFamily.induced_completed]
  exact (E.safety k).hereditary _ ((E.safety k).complete_boring _ (hP k hk)) _

theorem rootJointPaths_branch (P : C.freeEvolution.PathFamily) (h k : Nat) (hk : k ≤ h) :
    (C.rootJointPaths P).node (C.node 0) k = C.node k := by
  have hp : E.PrescribedPath (C.rootJointMaps P) h C.node := by
    intro j hj
    exact ⟨C.child j, C.rootJointMaps_branch P j, C.child_target j⟩
  exact E.walk_agrees (C.rootJointMaps P) h C.node hp k hk

theorem rootJointPaths_free (P : C.freeEvolution.PathFamily)
    (a : Fin (C.freeWidth 0)) (h k : Nat) (hk : k ≤ h) :
    (C.rootJointPaths P).node ((C.freeIndex 0).index a) k =
      (C.freeIndex k).index (P.node a k) := by
  change Fin (C.freeEvolution.width 0) at a
  let p : ∀ k, Fin (E.width k) := fun k => (C.freeIndex k).index (P.node a k)
  have hp : E.PrescribedPath (C.rootJointMaps P) h p := by
    intro j hj
    refine ⟨P.child a j, ?_, ?_⟩
    · change C.rootJointMaps P j ((C.freeIndex j).index (P.node a j)) = _
      exact (C.rootJointMaps_free P j (P.node a j)).trans
        (P.induced_selected (fun _ => True) a trivial j)
    · have hstep := P.step a j
      change P.node a (j + 1) = C.freeTarget j (P.node a j) (P.child a j) at hstep
      exact (C.freeTarget_index j (P.node a j) (P.child a j)).symm.trans
        (congrArg (C.freeIndex (j + 1)).index hstep.symm)
  have hstart : p 0 = (C.freeIndex 0).index a := by
    exact congrArg (C.freeIndex 0).index (P.start a)
  have h := E.walk_agrees (C.rootJointMaps P) h p hp k hk
  rw [hstart] at h
  exact h

/-- Add the prescribed branch to a boring free root tuple. Any other ambient
root is completed by ordered safety. -/
noncomputable def adjoinBranch (n : Nat) (x : C.freeEvolution.BoringRootTuple n) :
    E.BoringRootTuple n := by
  let P := Classical.choose x.2
  have hp := Classical.choose_spec x.2
  let Q := C.rootJointPaths P
  refine ⟨fun a => Q.node a n, Q, (fun _ => rfl), ?_⟩
  exact C.rootJointPaths_boring P n hp.2

theorem adjoinBranch_branch (n : Nat) (x : C.freeEvolution.BoringRootTuple n) :
    (C.adjoinBranch n x).1 (C.node 0) = C.node n := by
  exact C.rootJointPaths_branch (Classical.choose x.2) n n (le_refl n)

theorem adjoinBranch_free (n : Nat) (x : C.freeEvolution.BoringRootTuple n)
    (a : Fin (C.freeWidth 0)) :
    (C.adjoinBranch n x).1 ((C.freeIndex 0).index a) = (C.freeIndex n).index (x.1 a) := by
  have h := C.rootJointPaths_free (Classical.choose x.2) a n n (le_refl n)
  exact h.trans (congrArg (C.freeIndex n).index ((Classical.choose_spec x.2).1 a))

/-- No information about the free tuple is lost by adjoining the branch. -/
theorem adjoinBranch_injective (n : Nat) : Function.Injective (C.adjoinBranch n) := by
  intro x y he
  apply Subtype.ext
  funext a
  apply (C.freeIndex n).injective
  calc
    _ = (C.adjoinBranch n x).1 ((C.freeIndex 0).index a) := (C.adjoinBranch_free n x a).symm
    _ = (C.adjoinBranch n y).1 ((C.freeIndex 0).index a) := congrArg (fun z => z.1 ((C.freeIndex 0).index a)) he
    _ = _ := C.adjoinBranch_free n y a

/-- If the branch and free nodes cover all roots, the resulting tuple is
uniquely determined by the prescribed branch and free endpoints. -/
theorem adjoinBranch_unique (n : Nat) (x : C.freeEvolution.BoringRootTuple n)
    (y : E.BoringRootTuple n)
    (hcover : ∀ r : Fin (E.width 0), r = C.node 0 ∨ ∃ a, (C.freeIndex 0).index a = r)
    (hbranch : y.1 (C.node 0) = C.node n)
    (hfree : ∀ a, y.1 ((C.freeIndex 0).index a) = (C.freeIndex n).index (x.1 a)) :
    y = C.adjoinBranch n x := by
  apply Subtype.ext
  funext r
  rcases hcover r with h | ⟨a, h⟩
  · subst r
    exact hbranch.trans (C.adjoinBranch_branch n x).symm
  · subst r
    exact (hfree a).trans (C.adjoinBranch_free n x a).symm

/-- Pull a coloring of ambient boring root tuples back along the branch. -/
noncomputable def branchColour {κ : Type u}
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (n : Nat) (x : C.freeEvolution.BoringRootTuple n) : κ :=
  colour n (C.adjoinBranch n x)

end BranchConditioning
end LevelEvolution
end BoringMilliken
