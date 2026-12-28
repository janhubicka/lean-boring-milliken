import BoringMilliken.DefaultBranchConditioning

/-! # A shared free forest for several default branches

Select descendants of an arbitrary finite set of roots, retaining their
original order. Every default branch starting to the left of those roots
induces a branch conditioning with the same unconditioned free evolution.
This isolates the common cone geometry needed by the stabilization vector.
-/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- Ordered levels of a free subforest, closed under successors and with
actual predecessors. The selected roots and edges need not be independent. -/
structure FreeConeSelection where
  width : Nat → Nat
  index : ∀ k, OrderedSublevel (width k) (E.width k)
  child_closed : ∀ k i (v : E.child k ((index k).index i)),
    ∃ j, (index (k + 1)).index j = E.target k ((index k).index i) v
  predecessor : ∀ k j, ∃ (i : Fin (width k)) (v : E.child k ((index k).index i)),
    E.target k ((index k).index i) v = (index (k + 1)).index j

namespace FreeConeSelection
variable {E} (F : E.FreeConeSelection)

/-- The selected next node, in the free level's inherited order. -/
noncomputable def target (k : Nat) (i : Fin (F.width k))
    (v : E.child k ((F.index k).index i)) : Fin (F.width (k + 1)) :=
  Classical.choose (F.child_closed k i v)

theorem target_index (k : Nat) (i : Fin (F.width k))
    (v : E.child k ((F.index k).index i)) :
    (F.index (k + 1)).index (F.target k i v) = E.target k ((F.index k).index i) v :=
  Classical.choose_spec (F.child_closed k i v)

/-- The free nodes with ordered safety inherited without a fixed branch. -/
noncomputable def unconditionedEvolution : LevelEvolution where
  width := F.width
  child k i := E.child k ((F.index k).index i)
  target := F.target
  target_order := by
    intro k i j hij a b
    apply ((F.index (k + 1)).lt_iff _ _).1
    rw [F.target_index, F.target_index]
    exact E.target_order k _ _ (((F.index k).lt_iff i j).2 hij) a b
  safety k := (E.safety k).conditionedSublevel (F.index k) Prescription.empty
    (E.safety k).boring_empty (by intro i; rfl)

/-- A default branch lying to the left of every selected node conditions the
same free forest at all levels. -/
noncomputable def withDefaultBranch (a : Fin (E.width 0))
    (hleft : ∀ k i, E.defaultPath a k < (F.index k).index i) : E.BranchConditioning where
  freeWidth := F.width
  freeIndex := F.index
  node := E.defaultPathFamily.node a
  child := E.defaultPathFamily.child a
  child_target k := (E.defaultPathFamily.step a k).symm
  edge_boring := ParentEdges.path_edge_boring E.defaultPathFamily a
    (E.defaultPathFamily_boring (fun _ => True))
  free_right := hleft
  child_closed := F.child_closed
  predecessor := F.predecessor

/-- Every such conditioning uses actual default edges. -/
theorem withDefaultBranch_child (a : Fin (E.width 0))
    (hleft : ∀ k i, E.defaultPath a k < (F.index k).index i) (k : Nat) :
    (F.withDefaultBranch a hleft).child k =
      (E.safety k).defaultChild ((F.withDefaultBranch a hleft).node k) := by
  change (E.safety k).completedChild (E.emptyMaps k) (E.defaultPathFamily.node a k) =
    (E.safety k).safe (E.defaultPathFamily.node a k) Prescription.empty
  exact (E.safety k).completedChild_left (E.emptyMaps k) (E.defaultPathFamily.node a k)
    (by intro y hy; rfl)

/-- Forgetting the conditioned branch recovers the *same* free evolution,
independently of which default branch to the left was chosen. -/
theorem withDefaultBranch_unconditioned (a : Fin (E.width 0))
    (hleft : ∀ k i, E.defaultPath a k < (F.index k).index i) :
    (F.withDefaultBranch a hleft).unconditionedFreeEvolution = F.unconditionedEvolution := by
  rfl

end FreeConeSelection

namespace ParentEdges
variable {E : LevelEvolution} (D : E.ParentEdges)

/-- All descendants of a prescribed finite set of initial roots. -/
noncomputable def rootSetNodes (roots : Finset (Fin (E.width 0))) (k : Nat) :
    Finset (Fin (E.width k)) := by
  classical
  exact Finset.univ.filter (fun z => D.root k z ∈ roots)

@[simp] theorem mem_rootSetNodes (roots : Finset (Fin (E.width 0))) (k : Nat)
    (z : Fin (E.width k)) : z ∈ D.rootSetNodes roots k ↔ D.root k z ∈ roots := by
  classical
  simp [rootSetNodes]

noncomputable def rootSetIndex (roots : Finset (Fin (E.width 0))) (k : Nat) :
    OrderedSublevel (D.rootSetNodes roots k).card (E.width k) :=
  OrderedSublevel.ofFinset (D.rootSetNodes roots k)

theorem rootSetIndex_root (roots : Finset (Fin (E.width 0))) (k : Nat)
    (i : Fin (D.rootSetNodes roots k).card) : D.root k ((D.rootSetIndex roots k).index i) ∈ roots := by
  apply (D.mem_rootSetNodes roots k _).1
  apply (OrderedSublevel.mem_range_ofFinset (D.rootSetNodes roots k) _).1
  exact ⟨i, rfl⟩

/-- The descendants of the selected roots form one common free cone system. -/
noncomputable def rootSetFreeCones (roots : Finset (Fin (E.width 0))) : E.FreeConeSelection where
  width k := (D.rootSetNodes roots k).card
  index := D.rootSetIndex roots
  child_closed := by
    intro k i v
    apply (OrderedSublevel.mem_range_ofFinset (D.rootSetNodes roots (k + 1)) _).2
    apply (D.mem_rootSetNodes roots (k + 1) _).2
    rw [D.root_target]
    exact D.rootSetIndex_root roots k i
  predecessor := by
    intro k j
    let z := (D.rootSetIndex roots (k + 1)).index j
    let p := D.parent k z
    let v := D.child k z
    have hr : D.root k p ∈ roots := D.rootSetIndex_root roots (k + 1) j
    have hp : p ∈ D.rootSetNodes roots k := (D.mem_rootSetNodes roots k p).2 hr
    obtain ⟨i, hi⟩ := (OrderedSublevel.mem_range_ofFinset (D.rootSetNodes roots k) p).2 hp
    have hc : ∀ (x : Fin (E.width k)) (he : x = p), E.target k x (he.symm ▸ v) = z := by
      intro x he
      cases he
      exact D.target_eq k z
    exact ⟨i, hi.symm ▸ v, hc _ hi⟩

/-- A default branch starting to the left of all selected roots remains
strictly left of every node in their cones. -/
theorem defaultPath_before_rootSet (roots : Finset (Fin (E.width 0)))
    (a : Fin (E.width 0)) (ha : ∀ r ∈ roots, a < r)
    (k : Nat) (i : Fin ((D.rootSetFreeCones roots).width k)) :
    E.defaultPath a k < ((D.rootSetFreeCones roots).index k).index i := by
  have hr := D.rootSetIndex_root roots k i
  have hroot := D.root_node E.defaultPathFamily a k
  change D.root k (E.defaultPath a k) = a at hroot
  by_contra hn
  have hle : ((D.rootSetFreeCones roots).index k).index i ≤ E.defaultPath a k := by omega
  have hm := D.root_mono k hle
  change D.root k ((D.rootSetIndex roots k).index i) ≤ D.root k (E.defaultPath a k) at hm
  rw [hroot] at hm
  have h := ha _ hr
  omega



/-- The selected root cones conditioned on one default branch to their left. -/
noncomputable def rootSetDefaultBranch (roots : Finset (Fin (E.width 0)))
    (a : Fin (E.width 0)) (ha : ∀ r ∈ roots, a < r) : E.BranchConditioning :=
  (D.rootSetFreeCones roots).withDefaultBranch a (D.defaultPath_before_rootSet roots a ha)

/-- The branch used by this construction is default at every level. -/
theorem rootSetDefaultBranch_child (roots : Finset (Fin (E.width 0)))
    (a : Fin (E.width 0)) (ha : ∀ r ∈ roots, a < r) (k : Nat) :
    (D.rootSetDefaultBranch roots a ha).child k =
      (E.safety k).defaultChild ((D.rootSetDefaultBranch roots a ha).node k) :=
  (D.rootSetFreeCones roots).withDefaultBranch_child a (D.defaultPath_before_rootSet roots a ha) k

/-- After forgetting the branch, all choices to the left give precisely the
same free cone evolution. -/
theorem rootSetDefaultBranch_unconditioned (roots : Finset (Fin (E.width 0)))
    (a : Fin (E.width 0)) (ha : ∀ r ∈ roots, a < r) :
    (D.rootSetDefaultBranch roots a ha).unconditionedFreeEvolution =
      (D.rootSetFreeCones roots).unconditionedEvolution :=
  (D.rootSetFreeCones roots).withDefaultBranch_unconditioned a (D.defaultPath_before_rootSet roots a ha)

end ParentEdges
end LevelEvolution
end BoringMilliken
