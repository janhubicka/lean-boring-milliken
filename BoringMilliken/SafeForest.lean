import BoringMilliken.StrongSuccessors
import BoringMilliken.SafeInduced

/-! # Safe successors in an actual strong subtree

For each selected successor the induced safe choice is the boundary-map
image of the ambient safe successor for the pulled-back prescription. This
is a one-gap statement; the infinite induced-system theorem remains separate.
-/

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T)

/-- The selected safe successor is the strong-subtree image of the ambient
safe immediate successor for the pulled-back prescription. -/
theorem strongChildSafety_safe (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card)
    (a : Prescription (fun i => O.StrongChildren S levels n h i)) :
    (O.strongChildSafety B S levels hs n h hh).safe i a =
      (O.strongChildEquiv B S levels hs n h hh i)
        ((B (levels n)).safe ((O.selectedSublevel S levels n).index i)
          ((O.strongChildPullback B S levels hs n h hh a).liftSublevel
            (O.selectedSublevel S levels n))) := by
  let E := (O.toLevelEvolution B).tail (levels n)
  let e : OrderedSublevel (O.selectedNodes S levels n).card (E.width 0) :=
    O.selectedSublevel S levels n
  let φ : ∀ i, E.child 0 (e.index i) ≃ O.StrongChildren S levels n h i :=
    fun i => O.strongChildEquiv B S levels hs n h hh i
  let b := Prescription.mapChildren (fun j => (φ j).symm) a
  calc
    (O.strongChildSafety B S levels hs n h hh).safe i a =
        ((E.gapSafety e).transport φ).safe i a := rfl
    _ = φ i ((E.gapSafety e).safe i b) :=
        OrderedSafety.transport_safe (E.gapSafety e) φ i a
    _ = φ i ((E.safety 0).safe (e.index i) (b.liftSublevel e)) :=
        congrArg (φ i) (E.gapSafety_safe e i b)
    _ = (O.strongChildEquiv B S levels hs n h hh i)
        ((B (levels n)).safe ((O.selectedSublevel S levels n).index i)
          ((O.strongChildPullback B S levels hs n h hh a).liftSublevel
            (O.selectedSublevel S levels n))) := rfl

/-- The safe selected successor is the actual boundary-map image of that
ambient safe successor. -/
theorem strongBoundary_safe_endpoint (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card)
    (a : Prescription (fun i => O.StrongChildren S levels n h i)) :
    (O.strongBoundaryMap B S levels hs n h hh).endpoint
      (((O.toLevelEvolution B).tail (levels n)).target 0
        ((O.selectedSublevel S levels n).index i)
        ((B (levels n)).safe ((O.selectedSublevel S levels n).index i)
          ((O.strongChildPullback B S levels hs n h hh a).liftSublevel
            (O.selectedSublevel S levels n)))) =
      some ((O.strongChildSafety B S levels hs n h hh).safe i a).1 := by
  have he : O.strongChildIndex B S levels hs n h hh i
      ((B (levels n)).safe ((O.selectedSublevel S levels n).index i)
        ((O.strongChildPullback B S levels hs n h hh a).liftSublevel
          (O.selectedSublevel S levels n))) =
      ((O.strongChildSafety B S levels hs n h hh).safe i a).1 := by
    rw [O.strongChildSafety_safe B S levels hs n h hh i a]
    rfl
  rw [← he]
  exact O.strongChildIndex_spec B S levels hs n h hh i _

end OrderedForest
end BoringMilliken
