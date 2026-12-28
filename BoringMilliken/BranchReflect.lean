import BoringMilliken.BranchRootTuple
import BoringMilliken.StrongReflectPaths

/-! # Restricting ambient paths to a branch-conditioned subforest -/
namespace BoringMilliken
namespace LevelEvolution
namespace BranchConditioning
variable {E : LevelEvolution} (C : E.BranchConditioning)

private theorem target_cast {k : Nat} {i j : Fin (E.width k)} (he : i = j)
    (v : E.child k j) : E.target k i (he.symm ▸ v) = E.target k j v := by
  cases he
  rfl

/-- Every path starting in a child-closed free sublevel stays there. -/
theorem ambient_path_in_free (Q : E.PathFamily) (a : Fin (C.freeWidth 0)) :
    ∀ k, ∃ i : Fin (C.freeWidth k),
      (C.freeIndex k).index i = Q.node ((C.freeIndex 0).index a) k := by
  intro k
  induction k with
  | zero =>
      exact ⟨a, (Q.start ((C.freeIndex 0).index a)).symm⟩
  | succ k ih =>
      obtain ⟨i, hi⟩ := ih
      let v : E.child k ((C.freeIndex k).index i) := hi.symm ▸ Q.child ((C.freeIndex 0).index a) k
      obtain ⟨j, hj⟩ := C.child_closed k i v
      refine ⟨j, hj.trans ?_⟩
      exact (target_cast hi (Q.child ((C.freeIndex 0).index a) k)).trans
        (Q.step ((C.freeIndex 0).index a) k).symm

/-- The selected index of an ambient path node. -/
noncomputable def reflectedNode (Q : E.PathFamily) (a : Fin (C.freeWidth 0)) (k : Nat) :
    Fin (C.freeWidth k) := Classical.choose (C.ambient_path_in_free Q a k)

theorem reflectedNode_index (Q : E.PathFamily) (a : Fin (C.freeWidth 0)) (k : Nat) :
    (C.freeIndex k).index (C.reflectedNode Q a k) =
      Q.node ((C.freeIndex 0).index a) k :=
  Classical.choose_spec (C.ambient_path_in_free Q a k)

noncomputable def reflectedChild (Q : E.PathFamily) (a : Fin (C.freeWidth 0)) (k : Nat) :
    E.child k ((C.freeIndex k).index (C.reflectedNode Q a k)) :=
  (C.reflectedNode_index Q a k).symm ▸ Q.child ((C.freeIndex 0).index a) k

/-- Restrict every ambient path starting in the free subforest. -/
noncomputable def reflectedPaths (Q : E.PathFamily) : C.freeEvolution.PathFamily where
  node := C.reflectedNode Q
  child := C.reflectedChild Q
  start := by
    intro a
    apply (C.freeIndex 0).injective
    exact (C.reflectedNode_index Q a 0).trans (Q.start ((C.freeIndex 0).index a))
  step := by
    intro a k
    apply (C.freeIndex (k + 1)).injective
    calc
      _ = Q.node ((C.freeIndex 0).index a) (k + 1) := C.reflectedNode_index Q a (k + 1)
      _ = E.target k (Q.node ((C.freeIndex 0).index a) k)
        (Q.child ((C.freeIndex 0).index a) k) := Q.step _ k
      _ = E.target k ((C.freeIndex k).index (C.reflectedNode Q a k))
        ((C.reflectedNode_index Q a k).symm ▸ Q.child ((C.freeIndex 0).index a) k) :=
          (target_cast (C.reflectedNode_index Q a k) _).symm
      _ = _ := (C.freeTarget_index k _ _).symm

/-- Ambient selected paths and reflected paths agree at every selected node. -/
theorem reflectedPaths_node (Q : E.PathFamily) (a : Fin (C.freeWidth 0)) (k : Nat) :
    (C.freeIndex k).index ((C.reflectedPaths Q).node a k) =
      Q.node ((C.freeIndex 0).index a) k := C.reflectedNode_index Q a k

end BranchConditioning
end LevelEvolution
end BoringMilliken

namespace BoringMilliken
namespace LevelEvolution
namespace BranchConditioning
variable {E : LevelEvolution} (C : E.BranchConditioning)

private theorem cast_child_heq {k : Nat} {i j : Fin (E.width k)} (he : i = j)
    (v : E.child k j) : HEq (he.symm ▸ v) v := by
  cases he
  rfl

private theorem prescription_eq_of_heq {n : Nat} {D : Fin n → Type u}
    (f : Prescription D) {i j : Fin n} (hij : i = j) (v : D i) (w : D j)
    (hvw : HEq v w) (hf : f j = some w) : f i = some v := by
  cases hij
  cases hvw
  exact hf

/-- The ambient induced map agrees with the induced map of reflected paths
at every selected node. -/
theorem reflectedPaths_induced_agrees (Q : E.PathFamily) (k : Nat)
    (i : Fin (C.freeWidth k)) (v : E.child k ((C.freeIndex k).index i))
    (hv : (C.reflectedPaths Q).induced (fun _ => True) k i = some v) :
    Q.induced (fun _ => True) k ((C.freeIndex k).index i) = some v := by
  change Fin (C.freeEvolution.width k) at i
  change C.freeEvolution.child k i at v
  let P := C.reflectedPaths Q
  have hn : P.induced (fun _ => True) k i ≠ none := by
    rw [hv]
    exact Option.some_ne_none v
  obtain ⟨a, _, ha⟩ := (P.induced_domain (fun _ => True) k i).1 hn
  subst i
  have hv' := P.induced_selected (fun _ => True) a trivial k
  have he : P.child a k = v := Option.some.inj (hv'.symm.trans hv)
  subst v
  have hnode := C.reflectedPaths_node Q a k
  have hchild : HEq (P.child a k) (Q.child ((C.freeIndex 0).index a) k) := by
    exact cast_child_heq (C.reflectedNode_index Q a k) _
  exact prescription_eq_of_heq (Q.induced (fun _ => True) k) hnode _ _ hchild
    (Q.induced_selected (fun _ => True) ((C.freeIndex 0).index a) trivial k)

/-- If the ambient map contains the fixed edge, it extends the joint map of
the fixed branch and all reflected free paths. -/
theorem rootJointMaps_reflected_extends (Q : E.PathFamily) (k : Nat)
    (hbranch : Q.induced (fun _ => True) k (C.node k) = some (C.child k)) :
    (Q.induced (fun _ => True) k).Extends (C.rootJointMaps (C.reflectedPaths Q) k) := by
  intro z v hv
  by_cases hz : z = C.node k
  · subst z
    have hb := C.rootJointMaps_branch (C.reflectedPaths Q) k
    have he : C.child k = v := Option.some.inj (hb.symm.trans hv)
    subst v
    exact hbranch
  · by_cases hf : ∃ i, (C.freeIndex k).index i = z
    · obtain ⟨i, rfl⟩ := hf
      have he := C.rootJointMaps_free (C.reflectedPaths Q) k i
      have hv' : (C.reflectedPaths Q).induced (fun _ => True) k i = some v := he.symm.trans hv
      exact C.reflectedPaths_induced_agrees Q k i v hv'
    · have hnot : ∀ i, (C.freeIndex k).index i ≠ z := not_exists.mp hf
      have hb : C.branchMap k z = none := by
        change (Prescription.empty.insert (C.node k) (C.child k)) z = none
        rw [Prescription.insert_ne _ _ _ _ (Ne.symm hz)]
        rfl
      let f : Prescription (fun i : Fin (C.freeWidth k) => E.child k ((C.freeIndex k).index i)) :=
        (C.reflectedPaths Q).induced (fun _ => True) k
      have hnone : C.rootJointMaps (C.reflectedPaths Q) k z = none := by
        change (C.branchMap k).overlay (f.liftSublevel (C.freeIndex k)) z = none
        exact (Prescription.overlay_none hb).trans
          (Prescription.liftSublevel_unselected (C.freeIndex k) f z hnot)
      rw [hnone] at hv
      cases hv

/-- A boring ambient long map containing the fixed branch induces a boring
long map on the free subforest. -/
theorem reflectedPaths_boring (Q : E.PathFamily) (h : Nat)
    (hQ : Q.Boring (fun _ => True) h)
    (hbranch : ∀ k < h, Q.induced (fun _ => True) k (C.node k) = some (C.child k)) :
    (C.reflectedPaths Q).Boring (fun _ => True) h := by
  intro k hk
  change (E.safety k).boring (C.rootJointMaps (C.reflectedPaths Q) k)
  exact (E.safety k).boring_of_extends _ _ (hQ k hk)
    (C.rootJointMaps_reflected_extends Q k (hbranch k hk))

end BranchConditioning
end LevelEvolution
end BoringMilliken

namespace BoringMilliken
namespace LevelEvolution
namespace BranchConditioning
variable {E : LevelEvolution} (C : E.BranchConditioning)

/-- The completed singleton maps trace the whole fixed branch. -/
theorem completedBranch_node (k : Nat) :
    (E.completedPaths C.branchMap).node (C.node 0) k = C.node k := by
  have hp : E.PrescribedPath C.branchMap k C.node := by
    intro j hj
    exact ⟨C.child j, C.branchMap_node j, C.child_target j⟩
  exact E.walk_agrees C.branchMap k C.node hp k (le_refl k)

/-- When child targets are injective, an ambient path with the same branch
endpoint uses the same fixed branch edge at every earlier level. -/
theorem branch_edges_of_endpoint (D : E.ParentEdges)
    (hinj : ∀ k (i : Fin (E.width k)), Function.Injective (E.target k i))
    (Q : E.PathFamily) (h : Nat) (hend : Q.node (C.node 0) h = C.node h) :
    ∀ k < h, Q.induced (fun _ => True) k (C.node k) = some (C.child k) := by
  let R := E.completedPaths C.branchMap
  have he : Q.node (C.node 0) h = R.node (C.node 0) h :=
    hend.trans (C.completedBranch_node h).symm
  have hnodes : ∀ k ≤ h, Q.node (C.node 0) k = C.node k := by
    intro k hk
    exact (D.node_eq_of_end Q R (C.node 0) h he k hk).trans (C.completedBranch_node k)
  intro k hk
  have heq : Q.node (C.node 0) k = C.node k := hnodes k (by omega)
  let q : E.child k (C.node k) := heq ▸ Q.child (C.node 0) k
  have ht : E.target k (C.node k) q = E.target k (C.node k) (C.child k) := by
    calc
      _ = E.target k (Q.node (C.node 0) k) (Q.child (C.node 0) k) :=
        target_cast heq.symm _
      _ = Q.node (C.node 0) (k + 1) := (Q.step (C.node 0) k).symm
      _ = C.node (k + 1) := hnodes (k + 1) (by omega)
      _ = _ := (C.child_target k).symm
  have hq : q = C.child k := hinj k (C.node k) ht
  have hchild : HEq (C.child k) (Q.child (C.node 0) k) :=
    (heq_of_eq hq.symm).trans (cast_child_heq heq.symm _)
  exact prescription_eq_of_heq (Q.induced (fun _ => True) k) heq.symm _ _ hchild
    (Q.induced_selected (fun _ => True) (C.node 0) trivial k)

/-- If an ambient boring tuple has the branch endpoint and prescribed free
endpoints, its free tuple is boring in the conditioned system. -/
theorem free_boring_of_ambient (D : E.ParentEdges)
    (hinj : ∀ k (i : Fin (E.width k)), Function.Injective (E.target k i))
    (n : Nat) (x : C.freeEvolution.RootTuple n) (y : E.BoringRootTuple n)
    (hbranch : y.1 (C.node 0) = C.node n)
    (hfree : ∀ a, y.1 ((C.freeIndex 0).index a) = (C.freeIndex n).index (x a)) :
    x.Boring := by
  obtain ⟨Q, hQ, hbor⟩ := y.2
  have hends : Q.node (C.node 0) n = C.node n := (hQ (C.node 0)).trans hbranch
  have hfixed := C.branch_edges_of_endpoint D hinj Q n hends
  refine ⟨C.reflectedPaths Q, ?_, C.reflectedPaths_boring Q n hbor hfixed⟩
  intro a
  apply (C.freeIndex n).injective
  calc
    _ = Q.node ((C.freeIndex 0).index a) n := C.reflectedPaths_node Q a n
    _ = y.1 ((C.freeIndex 0).index a) := hQ _
    _ = _ := hfree a

/-- The conditioned tuple is boring exactly when the ambient tuple formed
by adjoining the branch is boring, provided the branch and free subforest
cover the roots and ambient children are distinguished by their targets. -/
theorem free_boring_iff_ambient (D : E.ParentEdges)
    (hinj : ∀ k (i : Fin (E.width k)), Function.Injective (E.target k i))
    (n : Nat) (x : C.freeEvolution.RootTuple n) (y : E.RootTuple n)
    (hcover : ∀ r : Fin (E.width 0), r = C.node 0 ∨ ∃ a, (C.freeIndex 0).index a = r)
    (hbranch : y (C.node 0) = C.node n)
    (hfree : ∀ a, y ((C.freeIndex 0).index a) = (C.freeIndex n).index (x a)) :
    x.Boring ↔ y.Boring := by
  constructor
  · intro hx
    let z := C.adjoinBranch n ⟨x, hx⟩
    have he : y = z.1 := by
      funext r
      rcases hcover r with h | ⟨a, h⟩
      · subst r
        exact hbranch.trans (C.adjoinBranch_branch n ⟨x, hx⟩).symm
      · subst r
        exact (hfree a).trans (C.adjoinBranch_free n ⟨x, hx⟩ a).symm
    rw [he]
    exact z.2
  · intro hy
    exact C.free_boring_of_ambient D hinj n x ⟨y, hy⟩ hbranch hfree

end BranchConditioning
end LevelEvolution
end BoringMilliken
