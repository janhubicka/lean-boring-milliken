import BoringMilliken.StrongSuccessors
import BoringMilliken.ForestThinning
import BoringMilliken.DefaultInduced
import BoringMilliken.DefaultGaps

/-! # Defaults in actual thinned forests

The default successor in a selected strong subtree is the boundary-map
image of the original default successor. In a full retained-level system,
the default follows the original default path through the skipped levels.
These are one-gap facts, not the full infinite induced-system theorem.
-/

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T)

/-- The default successor in the induced strong-subtree system is the
selected descendant of the original default immediate successor. -/
theorem strongChildSafety_defaultChild (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card) :
    (O.strongChildSafety B S levels hs n h hh).defaultChild i =
      (O.strongChildEquiv B S levels hs n h hh i)
        ((B (levels n)).defaultChild ((O.selectedSublevel S levels n).index i)) := by
  let E := (O.toLevelEvolution B).tail (levels n)
  let e : OrderedSublevel (O.selectedNodes S levels n).card (E.width 0) :=
    O.selectedSublevel S levels n
  let φ : ∀ i, E.child 0 (e.index i) ≃ O.StrongChildren S levels n h i :=
    fun i => O.strongChildEquiv B S levels hs n h hh i
  calc
    (O.strongChildSafety B S levels hs n h hh).defaultChild i =
        ((E.gapSafety e).transport φ).defaultChild i := rfl
    _ = φ i ((E.gapSafety e).defaultChild i) :=
        OrderedSafety.transport_defaultChild (E.gapSafety e) φ i
    _ = φ i ((E.safety 0).defaultChild (e.index i)) :=
        congrArg (φ i) (E.gapSafety_defaultChild e i)
    _ = (O.strongChildEquiv B S levels hs n h hh i)
        ((B (levels n)).defaultChild ((O.selectedSublevel S levels n).index i)) := rfl

/-- The selected default is exactly the image of the ambient default
immediate successor under the actual strong-subtree boundary map. -/
theorem strongBoundary_default_endpoint (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i)) (levels : Nat → Nat)
    (hs : ∀ i, (S i).levels = levels) (n h : Nat)
    (hh : (levels n + 1) + h = levels (n + 1))
    (i : Fin (O.selectedNodes S levels n).card) :
    (O.strongBoundaryMap B S levels hs n h hh).endpoint
      (((O.toLevelEvolution B).tail (levels n)).target 0
        ((O.selectedSublevel S levels n).index i)
        ((B (levels n)).defaultChild ((O.selectedSublevel S levels n).index i))) =
      some ((O.strongChildSafety B S levels hs n h hh).defaultChild i).1 := by
  have he : O.strongChildIndex B S levels hs n h hh i
      ((B (levels n)).defaultChild ((O.selectedSublevel S levels n).index i)) =
      ((O.strongChildSafety B S levels hs n h hh).defaultChild i).1 := by
    rw [O.strongChildSafety_defaultChild B S levels hs n h hh i]
    rfl
  rw [← he]
  exact O.strongChildIndex_spec B S levels hs n h hh i
    ((B (levels n)).defaultChild ((O.selectedSublevel S levels n).index i))

end OrderedForest
end BoringMilliken

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- The default successor of a full retained level follows the original
default path through the skipped ambient levels. -/
theorem thin_defaultChild (s : Nat) (jump : Nat → Nat) (k : Nat)
    (x : Fin ((O.thinEvolution B s jump).width k)) :
    (((O.thinEvolution B s jump).safety k).defaultChild x).1 =
      ((O.toLevelEvolution B).tail (retainedLevel s jump k)).defaultPath x (jump k) := by
  exact (O.shiftedEdges B (retainedLevel s jump k)).gapOrderedSafety_default (jump k)
    (O.shifted_edges_injective B (retainedLevel s jump k)) x

end OrderedForest
end BoringMilliken
