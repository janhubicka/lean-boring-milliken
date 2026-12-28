import BoringMilliken.BranchConditionedEvolution
import BoringMilliken.DefaultSuccessors

/-! # Long maps conditioned on a fixed branch -/
namespace BoringMilliken
namespace LevelEvolution
namespace BranchConditioning

variable {E : LevelEvolution} (C : BranchConditioning E)

private theorem dependent_heq {α : Sort u} {β : α → Sort v} (f : ∀ a, β a)
    {a b : α} (h : a = b) : HEq (f a) (f b) := by
  cases h
  rfl

private theorem sublevel_index_heq {k l : Nat} (he : k = l)
    (i : Fin (C.freeWidth k)) (j : Fin (C.freeWidth l)) (hij : HEq i j) :
    HEq ((C.freeIndex k).index i) ((C.freeIndex l).index j) := by
  cases he
  cases hij
  rfl

/-- At each level, combine the fixed branch edge with the partial map
traced by the selected free paths. -/
noncomputable def jointMaps (s : Nat) (P : (C.freeEvolution.tail s).PathFamily)
    (A : Fin ((C.freeEvolution.tail s).width 0) → Prop) : (E.tail s).Maps :=
  fun k => (C.branchMap (s + k)).overlay ((P.induced A k).liftSublevel (C.freeIndex (s + k)))

@[simp] theorem jointMaps_branch (s : Nat) (P : (C.freeEvolution.tail s).PathFamily)
    (A : Fin ((C.freeEvolution.tail s).width 0) → Prop) (k : Nat) :
    C.jointMaps s P A k (C.node (s + k)) = some (C.child (s + k)) := by
  exact Prescription.overlay_some (C.branchMap_node (s + k))

@[simp] theorem jointMaps_free (s : Nat) (P : (C.freeEvolution.tail s).PathFamily)
    (A : Fin ((C.freeEvolution.tail s).width 0) → Prop) (k : Nat)
    (i : Fin ((C.freeEvolution.tail s).width k)) :
    C.jointMaps s P A k ((C.freeIndex (s + k)).index i) = P.induced A k i := by
  change (C.branchMap (s + k)).overlay ((P.induced A k).liftSublevel (C.freeIndex (s + k)))
    ((C.freeIndex (s + k)).index i) = _
  rw [Prescription.overlay_none (C.branchMap_free (s + k) i)]
  let f : Prescription (fun i : Fin (C.freeWidth (s + k)) =>
    E.child (s + k) ((C.freeIndex (s + k)).index i)) := P.induced A k
  exact Prescription.liftSublevel_selected (C.freeIndex (s + k)) f i

/-- A conditioned long map is boring exactly when its joint partial maps
with the fixed branch are boring at every traversed level. -/
theorem pathBoring_iff_joint (s : Nat) (P : (C.freeEvolution.tail s).PathFamily)
    (A : Fin ((C.freeEvolution.tail s).width 0) → Prop) (h : Nat) :
    P.Boring A h ↔ ∀ k < h, (E.safety (s + k)).boring (C.jointMaps s P A k) := Iff.rfl

/-- Safe completion gives a full ambient boring path family. -/
theorem jointMaps_completion_boring (s : Nat) (P : (C.freeEvolution.tail s).PathFamily)
    (A : Fin ((C.freeEvolution.tail s).width 0) → Prop) (h : Nat) (hP : P.Boring A h) :
    ((E.tail s).completedPaths (C.jointMaps s P A)).Boring (fun _ => True) h := by
  have hjoint := (C.pathBoring_iff_joint s P A h).1 hP
  intro k hk
  rw [PathFamily.induced_completed]
  exact ((E.tail s).safety k).hereditary _
    (((E.tail s).safety k).complete_boring _ (hjoint k hk)) _

/-- Safe completion keeps the entire prescribed branch segment. -/
theorem jointMaps_completion_branch (s : Nat) (P : (C.freeEvolution.tail s).PathFamily)
    (A : Fin ((C.freeEvolution.tail s).width 0) → Prop) (h k : Nat) (hk : k ≤ h) :
    ((E.tail s).completedPaths (C.jointMaps s P A)).node (C.node s) k = C.node (s + k) := by
  let F := E.tail s
  let maps := C.jointMaps s P A
  let p : ∀ k, Fin (F.width k) := fun k => C.node (s + k)
  have hp : F.PrescribedPath maps h p := by
    intro j hj
    refine ⟨C.child (s + j), C.jointMaps_branch s P A j, ?_⟩
    change E.target (s + j) (C.node (s + j)) (C.child (s + j)) = C.node (s + (j + 1))
    apply eq_of_heq
    exact (heq_of_eq (C.child_target (s + j))).trans
      (dependent_heq C.node (Nat.add_assoc s j 1))
  have ha := F.walk_agrees maps h p hp k hk
  change F.walk maps (C.node s) k = C.node (s + k)
  simpa only [p, Nat.add_zero] using ha

/-- Safe completion keeps every prescribed free path. -/
theorem jointMaps_completion_free (s : Nat) (P : (C.freeEvolution.tail s).PathFamily)
    (A : Fin ((C.freeEvolution.tail s).width 0) → Prop) (a : Fin ((C.freeEvolution.tail s).width 0))
    (ha : A a) (h k : Nat) (hk : k ≤ h) :
    ((E.tail s).completedPaths (C.jointMaps s P A)).node ((C.freeIndex s).index a) k =
      (C.freeIndex (s + k)).index (P.node a k) := by
  let F := E.tail s
  let maps := C.jointMaps s P A
  let p : ∀ k, Fin (F.width k) := fun k => (C.freeIndex (s + k)).index (P.node a k)
  have hp : F.PrescribedPath maps h p := by
    intro j hj
    refine ⟨P.child a j, ?_, ?_⟩
    · change C.jointMaps s P A j ((C.freeIndex (s + j)).index (P.node a j)) = _
      rw [C.jointMaps_free]
      exact P.induced_selected A a ha j
    · have hstep := P.step a j
      change P.node a (j + 1) = C.freeTarget (s + j) (P.node a j) (P.child a j) at hstep
      have htarget := (C.freeTarget_index (s + j) (P.node a j) (P.child a j)).symm
      rw [← hstep] at htarget
      apply eq_of_heq
      exact (heq_of_eq htarget).trans
        (C.sublevel_index_heq (Nat.add_assoc s j 1) (P.node a (j + 1)) (P.node a (j + 1)) HEq.rfl)
  have hstart : p 0 = (C.freeIndex s).index a := by
    have h := C.sublevel_index_heq (Nat.add_zero s) (P.node a 0) a (heq_of_eq (P.start a))
    exact eq_of_heq h
  have hagree := F.walk_agrees maps h p hp k hk
  rw [hstart] at hagree
  exact hagree

/-- Nodes to the left of the fixed branch follow their default paths under
the joint completion. No independent-choice assumption is used. -/
theorem jointMaps_completion_left (s : Nat) (P : (C.freeEvolution.tail s).PathFamily)
    (A : Fin ((C.freeEvolution.tail s).width 0) → Prop)
    (a : Fin ((E.tail s).width 0)) (ha : a < C.node s)
    (h k : Nat) (hk : k ≤ h) :
    ((E.tail s).completedPaths (C.jointMaps s P A)).node a k =
      (E.tail s).defaultPath a k := by
  let F := E.tail s
  let maps := C.jointMaps s P A
  let Q := F.completedPaths maps
  induction k with
  | zero => rfl
  | succ k ih =>
      have hbranch : Q.node (C.node s) k = C.node (s + k) :=
        C.jointMaps_completion_branch s P A h k (by omega)
      have hleft : Q.node a k < C.node (s + k) := by
        rw [← hbranch]
        exact Q.node_order ha k
      have hnone : ∀ z, z ≤ Q.node a k → maps k z = none := by
        intro z hz
        change Fin (E.width (s + k)) at z
        have hzb : z < C.node (s + k) := lt_of_le_of_lt hz hleft
        have hf : ∀ i, (C.freeIndex (s + k)).index i ≠ z := by
          intro i he
          have hr := C.free_right (s + k) i
          rw [he] at hr
          exact (not_lt_of_ge (le_of_lt hzb)) hr
        let f : Prescription (fun i : Fin (C.freeWidth (s + k)) =>
          E.child (s + k) ((C.freeIndex (s + k)).index i)) := P.induced A k
        change (C.branchMap (s + k)).overlay (f.liftSublevel (C.freeIndex (s + k))) z = none
        rw [Prescription.overlay_none (C.branchMap_before (s + k) z hzb)]
        exact Prescription.liftSublevel_unselected (C.freeIndex (s + k)) f z hf
      change ∀ z, z ≤ F.walk maps a k → maps k z = none at hnone
      have hprev : F.walk maps a k = F.defaultPath a k := ih (by omega)
      change F.walk maps a (k + 1) = F.defaultPath a (k + 1)
      rw [F.walk_succ, F.defaultPath_step, LevelEvolution.transition,
        (F.safety k).completedChild_left _ _ hnone, hprev]
      rfl

/-- A boring free long map can be completed in the ambient system while
preserving the fixed branch, all selected free paths, and defaults to the
left of the branch. -/
theorem exists_full_ambient_with_branch_and_defaults
    (s : Nat) (P : (C.freeEvolution.tail s).PathFamily)
    (A : Fin ((C.freeEvolution.tail s).width 0) → Prop) (h : Nat)
    (hP : P.Boring A h) :
    ∃ Q : (E.tail s).PathFamily,
      Q.Boring (fun _ => True) h ∧
      (∀ k ≤ h, Q.node (C.node s) k = C.node (s + k)) ∧
      (∀ a, A a → ∀ k ≤ h, Q.node ((C.freeIndex s).index a) k =
        (C.freeIndex (s + k)).index (P.node a k)) ∧
      (∀ a, a < C.node s → ∀ k ≤ h, Q.node a k = (E.tail s).defaultPath a k) := by
  refine ⟨(E.tail s).completedPaths (C.jointMaps s P A),
    C.jointMaps_completion_boring s P A h hP, ?_, ?_, ?_⟩
  · intro k hk; exact C.jointMaps_completion_branch s P A h k hk
  · intro a ha k hk; exact C.jointMaps_completion_free s P A a ha h k hk
  · intro a ha k hk; exact C.jointMaps_completion_left s P A a ha h k hk

end BranchConditioning
end LevelEvolution
end BoringMilliken
