import BoringMilliken.BranchConditionedEvolution
import BoringMilliken.DefaultInduced
import BoringMilliken.RootTuples
import BoringMilliken.BranchRootTuple
import BoringMilliken.RootBranchConditioning

/-! # Conditioning on a default path

For the stabilization vector, the distinguished coordinate follows its
default successor while the other coordinates lie to its right. Ordered
safety then makes adjoining that edge automatic. This does not assume that
choices at different free nodes are independent.
-/
namespace BoringMilliken
namespace OrderedSafety

variable {n : Nat} {Child : Fin n → Type u} (B : OrderedSafety Child)

/-- A boring prescription remains boring after inserting the default at a
previously unassigned node with no prescribed nodes to its left. -/
theorem boring_insert_default_before (f : Prescription Child) (hf : B.boring f)
    (x : Fin n) (hx : f x = none) (hleft : ∀ y, y < x → f y = none) :
    B.boring (f.insert x (B.defaultChild x)) := by
  have he : f.before x = Prescription.empty := by
    funext y
    by_cases hy : y < x
    · simp [Prescription.before, Prescription.restrict, hy, hleft y hy, Prescription.empty]
    · simp [Prescription.before, Prescription.restrict, hy, Prescription.empty]
  have h := B.safety f hf x hx
  rw [he] at h
  exact h

/-- Removing a prescribed point preserves boringness, including for dependent
child types and genuinely coupled safety predicates. -/
theorem boring_of_insert (f : Prescription Child) (x : Fin n) (v : Child x)
    (hx : f x = none) (hf : B.boring (f.insert x v)) : B.boring f := by
  let keep : Fin n → Bool := fun y => decide (y ≠ x)
  have h := B.hereditary (f.insert x v) hf keep
  have he : (f.insert x v).restrict keep = f := by
    funext y
    by_cases hy : x = y
    · subst y
      simp [Prescription.restrict, keep, hx]
    · have hy' : y ≠ x := Ne.symm hy
      simp [Prescription.restrict, keep, hy', Prescription.insert_ne f x y v hy]
  rwa [he] at h

/-- Adding a default before a boring map is reversible at the level of
boringness. -/
theorem boring_insert_default_before_iff (f : Prescription Child) (x : Fin n)
    (hx : f x = none) (hleft : ∀ y, y < x → f y = none) :
    B.boring (f.insert x (B.defaultChild x)) ↔ B.boring f := by
  constructor
  · exact B.boring_of_insert f x (B.defaultChild x) hx
  · exact fun hf => B.boring_insert_default_before f hf x hx hleft

end OrderedSafety
namespace LevelEvolution
namespace BranchConditioning
variable {E : LevelEvolution} (C : E.BranchConditioning)

/-- The branch-free ordered safety on the same selected nodes. -/
noncomputable def unconditionedFreeEvolution : LevelEvolution :=
  { C.freeEvolution with
    safety := fun k => (E.safety k).conditionedSublevel (C.freeIndex k)
      Prescription.empty (E.safety k).boring_empty (by intro i; rfl) }

/-- When the branch edge is default, conditioning by it has exactly the
same boring prescriptions as simply restricting to the free nodes. -/
theorem default_free_boring_iff (hdefault : ∀ k, C.child k = (E.safety k).defaultChild (C.node k))
    (k : Nat) (f : Prescription (C.freeEvolution.child k)) :
    (C.freeEvolution.safety k).boring f ↔ (C.unconditionedFreeEvolution.safety k).boring f := by
  let B := E.safety k
  let x := C.node k
  let L := f.liftSublevel (C.freeIndex k)
  have hnone : ∀ y, y ≤ x → L y = none := by
    intro y hy
    apply Prescription.liftSublevel_unselected
    intro i hi
    have hr := C.free_right k i
    change x < (C.freeIndex k).index i at hr
    omega
  have hx : L x = none := hnone x (le_refl x)
  have hleft : ∀ y, y < x → L y = none := fun y hy => hnone y (le_of_lt hy)
  have hmerge : (C.branchMap k).overlay L = L.insert x (B.defaultChild x) := by
    funext y
    by_cases hy : x = y
    · subst y
      have hd : C.child k = B.defaultChild x := hdefault k
      change ((Prescription.empty.insert x (C.child k)).overlay L) x =
        (L.insert x (B.defaultChild x)) x
      rw [Prescription.insert_self, Prescription.overlay_some (Prescription.insert_self _ _ _), hd]
    · have hq : C.branchMap k y = none := by
        change (Prescription.empty.insert x (C.child k)) y = none
        rw [Prescription.insert_ne _ _ _ _ hy]
        rfl
      rw [Prescription.overlay_none hq, Prescription.insert_ne L x y (B.defaultChild x) hy]
  have hfree : (C.freeEvolution.safety k).boring f ↔ B.boring (L.insert x (B.defaultChild x)) := by
    change B.boring ((C.branchMap k).overlay L) ↔ _
    rw [hmerge]
  have hun : (C.unconditionedFreeEvolution.safety k).boring f ↔ B.boring L := by
    change B.boring (Prescription.empty.overlay L) ↔ B.boring L
    rfl
  exact hfree.trans ((B.boring_insert_default_before_iff L x hx hleft).trans hun.symm)



/-- Regard paths in the conditioned free evolution as paths in the
unconditioned evolution. Only the safety predicate changes. -/
def unconditionPaths (P : C.freeEvolution.PathFamily) : C.unconditionedFreeEvolution.PathFamily where
  node := P.node
  child := P.child
  start := P.start
  step := P.step

/-- The converse uses exactly the same nodes and child labels. -/
def conditionPaths (P : C.unconditionedFreeEvolution.PathFamily) : C.freeEvolution.PathFamily where
  node := P.node
  child := P.child
  start := P.start
  step := P.step

/-- The induced prescriptions of the same paths agree at every level. -/
theorem unconditionPaths_induced (P : C.freeEvolution.PathFamily)
    (A : Fin (C.freeWidth 0) → Prop) (k : Nat) :
    (C.unconditionPaths P).induced A k = P.induced A k := by
  classical
  funext y
  by_cases hy : ∃ a, A a ∧ P.node a k = y
  · obtain ⟨a, ha, rfl⟩ := hy
    exact ((C.unconditionPaths P).induced_selected A a ha k).trans (P.induced_selected A a ha k).symm
  · have hP : P.induced A k y = none := by
      by_contra hn
      exact hy ((P.induced_domain A k y).1 hn)
    have hQ : (C.unconditionPaths P).induced A k y = none := by
      by_contra hn
      exact hy (((C.unconditionPaths P).induced_domain A k y).1 hn)
    rw [hP, hQ]
    rfl

/-- The reverse path conversion has the same induced prescriptions. -/
theorem conditionPaths_induced (P : C.unconditionedFreeEvolution.PathFamily)
    (A : Fin (C.freeWidth 0) → Prop) (k : Nat) :
    (C.conditionPaths P).induced A k = P.induced A k := by
  classical
  funext y
  by_cases hy : ∃ a, A a ∧ P.node a k = y
  · obtain ⟨a, ha, rfl⟩ := hy
    exact ((C.conditionPaths P).induced_selected A a ha k).trans (P.induced_selected A a ha k).symm
  · have hP : P.induced A k y = none := by
      by_contra hn
      exact hy ((P.induced_domain A k y).1 hn)
    have hQ : (C.conditionPaths P).induced A k y = none := by
      by_contra hn
      exact hy (((C.conditionPaths P).induced_domain A k y).1 hn)
    rw [hP, hQ]
    rfl

/-- The default-branch equivalence holds for arbitrary finite families of
paths, not just for single basic extensions. -/
theorem unconditionPaths_boring_iff
    (hdefault : ∀ k, C.child k = (E.safety k).defaultChild (C.node k))
    (P : C.freeEvolution.PathFamily) (A : Fin (C.freeWidth 0) → Prop) (h : Nat) :
    (C.unconditionPaths P).Boring A h ↔ P.Boring A h := by
  constructor
  · intro hb k hk
    have h := hb k hk
    rw [C.unconditionPaths_induced P A k] at h
    exact (C.default_free_boring_iff hdefault k (P.induced A k)).2 h
  · intro hb k hk
    have h := hb k hk
    rw [C.unconditionPaths_induced P A k]
    exact (C.default_free_boring_iff hdefault k (P.induced A k)).1 h

/-- The reverse conversion also preserves all jointly boring path families. -/
theorem conditionPaths_boring_iff
    (hdefault : ∀ k, C.child k = (E.safety k).defaultChild (C.node k))
    (P : C.unconditionedFreeEvolution.PathFamily) (A : Fin (C.freeWidth 0) → Prop) (h : Nat) :
    (C.conditionPaths P).Boring A h ↔ P.Boring A h := by
  constructor
  · intro hb k hk
    have h := hb k hk
    rw [C.conditionPaths_induced P A k] at h
    exact (C.default_free_boring_iff hdefault k (P.induced A k)).1 h
  · intro hb k hk
    have h := hb k hk
    rw [C.conditionPaths_induced P A k]
    exact (C.default_free_boring_iff hdefault k (P.induced A k)).2 h

/-- A tuple in the free cones is boring precisely when it remains boring
after adjoining the default branch. -/
theorem default_free_rootTuple_boring_iff
    (hdefault : ∀ k, C.child k = (E.safety k).defaultChild (C.node k))
    {h : Nat} (x : C.freeEvolution.RootTuple h) :
    RootTuple.Boring C.freeEvolution x ↔ RootTuple.Boring C.unconditionedFreeEvolution x := by
  constructor
  · rintro ⟨P, hp, hb⟩
    exact ⟨C.unconditionPaths P, hp, (C.unconditionPaths_boring_iff hdefault P _ h).2 hb⟩
  · rintro ⟨P, hp, hb⟩
    exact ⟨C.conditionPaths P, hp, (C.conditionPaths_boring_iff hdefault P _ h).2 hb⟩



/-- Adjoin a default branch to any boring tuple in the unconditioned free
system. Any ambient roots outside the branch and free nodes are completed
safely. -/
noncomputable def defaultAdjoinBranch
    (hdefault : ∀ k, C.child k = (E.safety k).defaultChild (C.node k))
    (n : Nat) (x : C.unconditionedFreeEvolution.BoringRootTuple n) : E.BoringRootTuple n :=
  C.adjoinBranch n ⟨x.1, (C.default_free_rootTuple_boring_iff hdefault x.1).2 x.2⟩

/-- The adjoined coordinate is the prescribed default branch. -/
theorem defaultAdjoinBranch_branch
    (hdefault : ∀ k, C.child k = (E.safety k).defaultChild (C.node k))
    (n : Nat) (x : C.unconditionedFreeEvolution.BoringRootTuple n) :
    (C.defaultAdjoinBranch hdefault n x).1 (C.node 0) = C.node n :=
  C.adjoinBranch_branch n _

/-- Each free coordinate keeps exactly its original endpoint. -/
theorem defaultAdjoinBranch_free
    (hdefault : ∀ k, C.child k = (E.safety k).defaultChild (C.node k))
    (n : Nat) (x : C.unconditionedFreeEvolution.BoringRootTuple n)
    (a : Fin (C.freeWidth 0)) :
    (C.defaultAdjoinBranch hdefault n x).1 ((C.freeIndex 0).index a) =
      (C.freeIndex n).index (x.1 a) :=
  C.adjoinBranch_free n _ a

/-- A colouring of ambient boring tuples restricts to the free boring tuples
with a default branch adjoined. This is the well-defined component of the
finite colour vector used in the stabilization proof. -/
noncomputable def defaultBranchColour {κ : Type u}
    (hdefault : ∀ k, C.child k = (E.safety k).defaultChild (C.node k))
    (colour : (n : Nat) → E.BoringRootTuple n → κ)
    (n : Nat) (x : C.unconditionedFreeEvolution.BoringRootTuple n) : κ :=
  colour n (C.defaultAdjoinBranch hdefault n x)

end BranchConditioning

/-- The canonical conditioning supplied by a parent decoder genuinely uses
default edges at every stage. -/
theorem ParentEdges.defaultBranchConditioning_child {E : LevelEvolution} (D : E.ParentEdges)
    (a : Fin (E.width 0)) (k : Nat) :
    (D.defaultBranchConditioning a).child k =
      (E.safety k).defaultChild ((D.defaultBranchConditioning a).node k) := by
  change (E.safety k).completedChild (E.emptyMaps k) (E.defaultPathFamily.node a k) =
    (E.safety k).safe (E.defaultPathFamily.node a k) Prescription.empty
  exact (E.safety k).completedChild_left (E.emptyMaps k) (E.defaultPathFamily.node a k) (by intro y hy; rfl)

end LevelEvolution
end BoringMilliken
