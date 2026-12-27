import BoringMilliken.ForestBoundaryGap
import Milliken.GeneralTree

/-! # Boundary gaps of synchronized strong subtrees

Use the existing Milliken strong-subtree structure in every coordinate.
Synchronizing their level maps is precisely the data provided by
`Milliken.GeneralTree.StrongVectorSubtree`; an independent copy of the
strong-subtree type is not introduced here. The selected source nodes are
listed in ambient order and each of their immediate children is mapped to a
selected descendant on the next common level. When this boundary map is
boring, gap completion preserves all its paths and induces ordered safety.

The correspondence with the manuscript's full definition of a boring
strong subtree, inherited orders on its actual children, and the refinement
and projection constructions remain separate obligations.
-/

namespace BoringMilliken
namespace OrderedForest

variable {d : Nat} {T : Forest d} (O : OrderedForest T)

/-- The selected nodes at one common level, expressed in the ambient
level enumeration. -/
noncomputable def selectedNodes (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
    (levels : Nat → Nat) (n : Nat) : Finset (Fin (O.width (levels n))) := by
  classical
  exact Finset.univ.filter (fun x => (O.enum (levels n) x).2.1 ∈
    (S (O.enum (levels n) x).1).carrier)

@[simp] theorem selectedNodes_mem (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
    (levels : Nat → Nat) (n : Nat) (x : Fin (O.width (levels n))) :
    x ∈ O.selectedNodes S levels n ↔ (O.enum (levels n) x).2.1 ∈
      (S (O.enum (levels n) x).1).carrier := by
  classical
  simp [selectedNodes]

/-- The actual selected nodes inherit the order of the ambient forest. -/
noncomputable def selectedSublevel (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
    (levels : Nat → Nat) (n : Nat) :
    OrderedSublevel (O.selectedNodes S levels n).card (O.width (levels n)) :=
  OrderedSublevel.ofFinset (O.selectedNodes S levels n)

theorem selectedSublevel_mem (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
    (levels : Nat → Nat) (n : Nat) (i : Fin (O.selectedNodes S levels n).card) :
    (O.enum (levels n) ((O.selectedSublevel S levels n).index i)).2.1 ∈
      (S (O.enum (levels n) ((O.selectedSublevel S levels n).index i)).1).carrier := by
  apply (O.selectedNodes_mem S levels n _).1
  apply (OrderedSublevel.mem_range_ofFinset (O.selectedNodes S levels n) _).1
  exact ⟨i, rfl⟩

/-- Strongness supplies a selected descendant above each immediate child,
on the next synchronized level. -/
theorem strongSuccessor_exists
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card)
    (v : O.Child (levels n) ((O.selectedSublevel S levels n).index i)) :
    ∃ z : Fin (O.width ((levels n + 1) + h)),
      T.Ancestor
        (T.nextNode (O.enum (levels n) ((O.selectedSublevel S levels n).index i)) v)
        (O.enum ((levels n + 1) + h) z) ∧
      (O.enum ((levels n + 1) + h) z).2.1 ∈
        (S (O.enum ((levels n + 1) + h) z).1).carrier := by
  let x := (O.selectedSublevel S levels n).index i
  let p := O.enum (levels n) x
  have hp : p.2.1 ∈ (S p.1).carrier := O.selectedSublevel_mem S levels n i
  have hplev : (T p.1).level p.2.1 = (S p.1).levels n := by
    rw [hs p.1]
    exact p.2.2
  obtain ⟨z, hz, _⟩ := (S p.1).successor_unique n p.2.1 hp hplev v.1 v.2
  let q : T.Level ((levels n + 1) + h) := ⟨p.1, z, by
    exact hz.2.1.trans ((congrFun (hs p.1) (n + 1)).trans hh.symm)⟩
  refine ⟨(O.enum _).symm q, ?_, ?_⟩
  · rw [(O.enum _).apply_symm_apply]
    exact ⟨rfl, hz.2.2⟩
  · rw [(O.enum _).apply_symm_apply]
    exact hz.1

/-- The immediate-child boundary of all selected source nodes. -/
def strongBoundary (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat) (n : Nat) :
    Fin (O.width (levels n + 1)) → Prop :=
  ((O.toLevelEvolution B).tail (levels n)).firstBoundary (O.selectedSublevel S levels n)

theorem strongBoundary_exists (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (y : Fin (O.width (levels n + 1))) (hy : O.strongBoundary B S levels n y) :
    ∃ z : Fin (O.width ((levels n + 1) + h)),
      T.Ancestor (O.enum (levels n + 1) y) (O.enum ((levels n + 1) + h) z) ∧
      (O.enum ((levels n + 1) + h) z).2.1 ∈
        (S (O.enum ((levels n + 1) + h) z).1).carrier := by
  obtain ⟨i, v, rfl⟩ := hy
  have htarget := O.target_node B (levels n) ((O.selectedSublevel S levels n).index i) v
  change O.enum (levels n + 1)
    (((O.toLevelEvolution B).tail (levels n)).target 0
      ((O.selectedSublevel S levels n).index i) v) =
        T.nextNode (O.enum (levels n) ((O.selectedSublevel S levels n).index i)) v at htarget
  rw [htarget]
  exact O.strongSuccessor_exists S levels hs n h hh i v

/-- The partial map sending each boundary node to its chosen descendant
in the next level of the synchronized strong subtrees. -/
noncomputable def strongBoundaryMap (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1)) : O.EndpointMap (levels n + 1) h := by
  classical
  exact {
    endpoint := fun y => if hy : O.strongBoundary B S levels n y then
      some (Classical.choose (O.strongBoundary_exists B S levels hs n h hh y hy)) else none
    descends := by
      intro y z hz
      split at hz
      next hy =>
        have he : Classical.choose (O.strongBoundary_exists B S levels hs n h hh y hy) = z :=
          Option.some.inj hz
        rw [← he]
        exact (Classical.choose_spec (O.strongBoundary_exists B S levels hs n h hh y hy)).1
      next hy => simp at hz
  }

/-- The domain is exactly the entire immediate-child boundary. -/
theorem strongBoundaryMap_active (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (y : Fin (O.width (levels n + 1))) :
    (O.strongBoundaryMap B S levels hs n h hh).active y ↔ O.strongBoundary B S levels n y := by
  classical
  simp [EndpointMap.active, strongBoundaryMap]

/-- Every chosen endpoint is on the corresponding strong subtree. -/
theorem strongBoundaryMap_selected (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (y : Fin (O.width (levels n + 1))) (z : Fin (O.width ((levels n + 1) + h)))
    (hz : (O.strongBoundaryMap B S levels hs n h hh).endpoint y = some z) :
    (O.enum ((levels n + 1) + h) z).2.1 ∈
      (S (O.enum ((levels n + 1) + h) z).1).carrier := by
  classical
  unfold strongBoundaryMap at hz
  dsimp only at hz
  split at hz
  next hy =>
    have he : Classical.choose (O.strongBoundary_exists B S levels hs n h hh y hy) = z :=
      Option.some.inj hz
    rw [← he]
    exact (Classical.choose_spec (O.strongBoundary_exists B S levels hs n h hh y hy)).2
  next hy => simp at hz

/-- A boring boundary gap from synchronized strong subtrees yields the
induced ordered safety system, without moving any of the boundary paths. -/
theorem strongSubtree_gap_exists (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (hf : (O.strongBoundaryMap B S levels hs n h hh).Boring B) :
    let e := O.selectedSublevel S levels n
    let E := (O.toLevelEvolution B).tail (levels n)
    let F := O.strongBoundaryMap B S levels hs n h hh
    ∃ R : E.afterFirst.PathFamily,
      R.Boring (fun _ => True) h ∧
      (∀ (i : Fin (O.selectedNodes S levels n).card) (v : E.child 0 (e.index i)) k, k ≤ h →
        HEq (R.node (E.target 0 (e.index i) v) k)
          ((F.paths B).node (E.target 0 (e.index i) v) k)) ∧
      (∀ f : Prescription (fun i => E.child 0 (e.index i)),
        let ambient := f.liftSublevel e
        let c := fun a => (E.safety 0).completedChild ambient a
        (E.graft c R).Boring (fun a => ambient a ≠ none) (h + 1) ↔
          (E.gapSafety e).boring f) := by
  apply O.endpoint_gap_exists B (O.selectedSublevel S levels n)
    (O.strongBoundaryMap B S levels hs n h hh) hf
  intro i v
  apply (O.strongBoundaryMap_active B S levels hs n h hh _).2
  exact ⟨i, v, rfl⟩

end OrderedForest
end BoringMilliken
