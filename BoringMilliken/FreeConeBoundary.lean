import BoringMilliken.FreeConeStrongCompletion
import BoringMilliken.FreeConeForest

/-! # Boundary paths of an actual free-cone strong product

Convert the boundary maps of a boring strong product on a realized free-cone
forest back to the common free evolution. Their paths and boringness are
preserved, so the ambient free-gap completion can be applied to them.
Reassembling these data over an arbitrary protected ambient prefix remains
separate.
-/
namespace BoringMilliken
namespace LevelEvolution.FreeConeSelection.ForestModel
open OrderedForest

variable {E : LevelEvolution} {F : E.FreeConeSelection} {d : Nat} (M : F.ForestModel d)

/-- Read paths in the actual forest using the common free-cone edge labels. -/
noncomputable def unlabelActualPaths (s : Nat)
    (Q : ((M.ordered.toLevelEvolution M.boringSystem).tail s).PathFamily) :
    (F.unconditionedEvolution.tail s).PathFamily where
  node := Q.node
  child := fun a k => (M.childEquiv (s + k) (Q.node a k)).symm (Q.child a k)
  start := Q.start
  step := by
    intro a k
    exact (Q.step a k).trans (M.ordered_target (s + k) (Q.node a k) (Q.child a k))

/-- The node indices are literally unchanged by unlabelling. -/
@[simp] theorem unlabelActualPaths_node (s : Nat)
    (Q : ((M.ordered.toLevelEvolution M.boringSystem).tail s).PathFamily)
    (a : Fin ((F.unconditionedEvolution.tail s).width 0)) (k : Nat) :
    (M.unlabelActualPaths s Q).node a k = Q.node a k := rfl

/-- The partial map induced by unlabelled paths is obtained by unlabelling
the actual forest's induced partial map. -/
theorem unlabelActualPaths_induced (s : Nat)
    (Q : ((M.ordered.toLevelEvolution M.boringSystem).tail s).PathFamily)
    (A : Fin ((F.unconditionedEvolution.tail s).width 0) → Prop) (k : Nat) :
    (M.unlabelActualPaths s Q).induced A k =
      Prescription.mapChildren (fun i => (M.childEquiv (s + k) i).symm) (Q.induced A k) := by
  classical
  funext x
  by_cases hx : ∃ a, A a ∧ Q.node a k = x
  · obtain ⟨a, ha, rfl⟩ := hx
    simp only [Prescription.mapChildren, Q.induced_selected A a ha k]
    exact (M.unlabelActualPaths s Q).induced_selected A a ha k
  · have hQ : Q.induced A k x = none := by
      by_contra hn
      exact hx ((Q.induced_domain A k x).1 hn)
    have hP : (M.unlabelActualPaths s Q).induced A k x = none := by
      by_contra hn
      exact hx (((M.unlabelActualPaths s Q).induced_domain A k x).1 hn)
    change (M.unlabelActualPaths s Q).induced A k x =
      (Q.induced A k x).map (M.childEquiv (s + k) x).symm
    rw [hP, hQ]
    rfl

/-- Unlabelling preserves and reflects joint boringness of any selected
finite family of paths. -/
theorem unlabelActualPaths_boring_iff (s : Nat)
    (Q : ((M.ordered.toLevelEvolution M.boringSystem).tail s).PathFamily)
    (A : Fin ((F.unconditionedEvolution.tail s).width 0) → Prop) (h : Nat) :
    (M.unlabelActualPaths s Q).Boring A h ↔ Q.Boring A h := by
  constructor
  · intro hb k hk
    have hh := hb k hk
    rw [M.unlabelActualPaths_induced s Q A k] at hh
    exact hh
  · intro hb k hk
    have hh := hb k hk
    change (F.unconditionedEvolution.safety (s + k)).boring
      (Prescription.mapChildren (fun i => (M.childEquiv (s + k) i).symm) (Q.induced A k)) at hh
    rw [M.unlabelActualPaths_induced s Q A k]
    exact hh

variable (S : ∀ i, Milliken.GeneralTree.StrongSubtree (M.forest i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)

/-- The actual selected strong-product boundary, expressed on the common
free evolution's source level. -/
def freeBoundaryActive (n : Nat) :
    Fin ((F.unconditionedEvolution.tail (levels n + 1)).width 0) → Prop :=
  (M.ordered.strongBoundaryMap M.boringSystem S levels hs n (strongGap levels n)
    (strongGap_eq levels hlevels n)).active

/-- Paths realizing the actual cone product's boundary, with free labels. -/
noncomputable def freeBoundaryPaths (n : Nat) :
    (F.unconditionedEvolution.tail (levels n + 1)).PathFamily :=
  M.unlabelActualPaths (levels n + 1)
    ((M.ordered.strongBoundaryMap M.boringSystem S levels hs n (strongGap levels n)
      (strongGap_eq levels hlevels n)).paths M.boringSystem)

/-- Every boundary of a boring strong cone product gives a boring free gap. -/
theorem freeBoundaryPaths_boring
    (hS : M.ordered.BoringStrongProduct M.boringSystem S levels hs hlevels) (n : Nat) :
    (M.freeBoundaryPaths S levels hs hlevels n).Boring
      (M.freeBoundaryActive S levels hs hlevels n) (strongGap levels n) := by
  apply (M.unlabelActualPaths_boring_iff (levels n + 1) _ _ _).2
  exact hS.boundary_boring n

/-- The free path reaches precisely the selected boundary endpoint. -/
theorem freeBoundaryPaths_endpoint (n : Nat)
    (a : Fin ((F.unconditionedEvolution.tail (levels n + 1)).width 0))
    (z : Fin ((F.unconditionedEvolution.tail (levels n + 1)).width (strongGap levels n)))
    (hz : (M.ordered.strongBoundaryMap M.boringSystem S levels hs n (strongGap levels n)
      (strongGap_eq levels hlevels n)).endpoint a = some z) :
    (M.freeBoundaryPaths S levels hs hlevels n).node a (strongGap levels n) = z := by
  exact (M.ordered.strongBoundaryMap M.boringSystem S levels hs n (strongGap levels n)
    (strongGap_eq levels hlevels n)).paths_agree M.boringSystem a z hz

end LevelEvolution.FreeConeSelection.ForestModel
end BoringMilliken
