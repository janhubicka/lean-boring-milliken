import BoringMilliken.DefaultSuccessors
import BoringMilliken.LongGapSafety

/-! # Default successors through skipped levels

The safe successor for an empty prescription over a long gap is exactly the
original default path to the retained level.
-/
namespace BoringMilliken
namespace LevelEvolution
namespace ParentEdges
variable {E : LevelEvolution} (D : E.ParentEdges)

/-- The selected safe long path for the empty prescription is the default
path in the original level evolution. -/
theorem gapSafe_empty_default (h : Nat) (x : Fin (E.width 0)) :
    (D.gapSafe (Prescription.empty : Prescription (D.GapChild h)) x).1 = E.defaultPath x h := by
  have he : (D.gapPaths (Prescription.empty : Prescription (D.GapChild h))).induced
      (D.gapActive (Prescription.empty : Prescription (D.GapChild h))) = E.emptyMaps := by
    funext k y
    classical
    simp [PathFamily.induced, gapActive, Prescription.empty, LevelEvolution.emptyMaps]
  change E.walk ((D.gapPaths (Prescription.empty : Prescription (D.GapChild h))).induced
    (D.gapActive (Prescription.empty : Prescription (D.GapChild h)))) x h = E.walk E.emptyMaps x h
  rw [he]

/-- The default successor in the retained-level safety system follows the
original default path across the skipped levels. -/
theorem gapOrderedSafety_default (h : Nat)
    (hE : ∀ k, Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x =>
      E.target k p.1 p.2)) (x : Fin (E.width 0)) :
    ((D.gapOrderedSafety h hE).defaultChild x).1 = E.defaultPath x h :=
  D.gapSafe_empty_default h x

end ParentEdges
end LevelEvolution
end BoringMilliken
