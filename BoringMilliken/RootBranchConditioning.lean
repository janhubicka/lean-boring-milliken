import BoringMilliken.BranchConditionedPaths
import BoringMilliken.BoundaryGap
import BoringMilliken.ForestEndpoints
import BoringMilliken.NodeBoringReflect
import BoringMilliken.RootPrefix

/-! # Conditioning on a branch and the forests to its right

A parent decoder selects all descendants of roots strictly to the right of
a distinguished root.  These form exactly the ordered free sublevels needed
for branch conditioning, without assuming independent choices.
-/

namespace BoringMilliken
namespace LevelEvolution
namespace ParentEdges

variable {E : LevelEvolution} (D : E.ParentEdges)

theorem parent_mono (k : Nat) {x y : Fin (E.width (k + 1))} (h : x ≤ y) :
    D.parent k x ≤ D.parent k y := by
  by_contra hn
  have hp : D.parent k y < D.parent k x := by omega
  have ht := E.target_order k _ _ hp (D.child k y) (D.child k x)
  rw [D.target_eq, D.target_eq] at ht
  omega

theorem root_mono (k : Nat) {x y : Fin (E.width k)} (h : x ≤ y) :
    D.root k x ≤ D.root k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (D.parent_mono k h)

/-- Nodes whose root is strictly to the right of a fixed root. -/
noncomputable def rightRootNodes (a : Fin (E.width 0)) (k : Nat) : Finset (Fin (E.width k)) := by
  classical
  exact Finset.univ.filter (fun x => a < D.root k x)

@[simp] theorem mem_rightRootNodes (a : Fin (E.width 0)) (k : Nat) (x : Fin (E.width k)) :
    x ∈ D.rightRootNodes a k ↔ a < D.root k x := by
  classical
  simp [rightRootNodes]

noncomputable def rightRootSublevel (a : Fin (E.width 0)) (k : Nat) :
    OrderedSublevel (D.rightRootNodes a k).card (E.width k) :=
  OrderedSublevel.ofFinset (D.rightRootNodes a k)

theorem rightRootSublevel_root (a : Fin (E.width 0)) (k : Nat)
    (i : Fin (D.rightRootNodes a k).card) : a < D.root k ((D.rightRootSublevel a k).index i) := by
  apply (D.mem_rightRootNodes a k _).1
  apply (OrderedSublevel.mem_range_ofFinset (D.rightRootNodes a k) _).1
  exact ⟨i, rfl⟩

/-- Successor edges preserve decoded roots. -/
theorem root_target (k : Nat) (x : Fin (E.width k)) (v : E.child k x) :
    D.root (k + 1) (E.target k x v) = D.root k x := by
  change D.root k (D.parent k (E.target k x v)) = D.root k x
  rw [D.parent_target]

/-- All roots to the right of a boring branch, with their induced safety. -/
noncomputable def branchConditioning (P : E.PathFamily) (a : Fin (E.width 0))
    (hbor : ∀ k, (E.safety k).boring
      (Prescription.empty.insert (P.node a k) (P.child a k))) : E.BranchConditioning where
  freeWidth k := (D.rightRootNodes a k).card
  freeIndex := D.rightRootSublevel a
  node := P.node a
  child := P.child a
  child_target k := (P.step a k).symm
  edge_boring := hbor
  free_right := by
    intro k i
    have hr := D.rightRootSublevel_root a k i
    have hp := D.root_node P a k
    by_contra hn
    have hle : (D.rightRootSublevel a k).index i ≤ P.node a k := by omega
    have hc := D.root_mono k hle
    rw [hp] at hc
    omega
  child_closed := by
    intro k i v
    have hr := D.rightRootSublevel_root a k i
    apply (OrderedSublevel.mem_range_ofFinset (D.rightRootNodes a (k + 1)) _).2
    apply (D.mem_rightRootNodes a (k + 1) _).2
    rw [D.root_target]
    exact hr
  predecessor := by
    intro k j
    let z := (D.rightRootSublevel a (k + 1)).index j
    let p := D.parent k z
    let v := D.child k z
    have hr : a < D.root k p := D.rightRootSublevel_root a (k + 1) j
    have hp : p ∈ D.rightRootNodes a k := (D.mem_rightRootNodes a k p).2 hr
    obtain ⟨i, hi⟩ := (OrderedSublevel.mem_range_ofFinset (D.rightRootNodes a k) p).2 hp
    have hc : ∀ (x : Fin (E.width k)) (he : x = p),
        E.target k x (he.symm ▸ v) = z := by
      intro x he
      cases he
      exact D.target_eq k z
    exact ⟨i, hi.symm ▸ v, hc _ hi⟩

/-- A globally boring family supplies a boring edge on any one of its paths. -/
theorem path_edge_boring (P : E.PathFamily) (a : Fin (E.width 0))
    (hP : ∀ h, P.Boring (fun _ => True) h) (k : Nat) :
    (E.safety k).boring (Prescription.empty.insert (P.node a k) (P.child a k)) := by
  apply OrderedSafety.boring_singleton_of_some (E.safety k) (P.induced (fun _ => True) k)
    (hP (k + 1) k (by omega)) (P.node a k) (P.child a k)
  exact P.induced_selected (fun _ => True) a trivial k

/-- In particular, the default path provides a fixed boring branch. -/
noncomputable def defaultBranchConditioning (a : Fin (E.width 0)) : E.BranchConditioning :=
  D.branchConditioning E.defaultPathFamily a
    (path_edge_boring E.defaultPathFamily a (E.defaultPathFamily_boring (fun _ => True)))

end ParentEdges
end LevelEvolution

namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- If the distinguished root is first, the selected free nodes are exactly
the nodes in the other trees, even when coordinate and root orders differ. -/
theorem rightRootNodes_iff_other_component (a : Fin (O.width 0))
    (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b)
    (k : Nat) (x : Fin (O.width k)) :
    x ∈ (O.parentEdges B).rightRootNodes a k ↔
      (O.enum k x).1 ≠ (O.enum 0 a).1 := by
  constructor
  · intro hx he
    have hr := ((O.parentEdges B).mem_rightRootNodes a k x).1 hx
    have hroot := O.root_eq_of_component B k a x he.symm
    rw [hroot] at hr
    omega
  · intro hx
    apply ((O.parentEdges B).mem_rightRootNodes a k x).2
    apply hfirst
    intro he
    apply hx
    exact (O.root_component B k x).symm.trans (congrArg (fun y => (O.enum 0 y).1) he)

end OrderedForest
end BoringMilliken
