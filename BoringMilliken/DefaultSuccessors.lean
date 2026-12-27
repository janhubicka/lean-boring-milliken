import BoringMilliken.LeftStabilization

/-! # Default successors and safe completion

The default successor is the safe choice for the empty earlier prescription.
It is not assumed to be the least child in the local lexicographic order.
Existing `left`-named declarations remain available as compatibility APIs.
-/

namespace BoringMilliken
namespace OrderedSafety
variable {n : Nat} {Child : Fin n → Type u} (B : OrderedSafety Child)

/-- The default successor of a node, with no earlier prescriptions. -/
def defaultChild (x : Fin n) : Child x := B.safe x Prescription.empty

/-- The full basic map made entirely of default successors. -/
def defaultMap : Prescription Child := fun x => some (B.defaultChild x)

/-- Safe completion of the empty map chooses the default at every node. -/
theorem complete_empty_eq_defaultMap : B.complete Prescription.empty = B.defaultMap := by
  funext x
  change B.complete Prescription.empty x = some (B.safe x Prescription.empty)
  have he : Prescription.empty.before x = (Prescription.empty : Prescription Child) := by
    funext y
    simp [Prescription.before, Prescription.restrict, Prescription.empty]
  have hm := B.complete_missing Prescription.empty x rfl
  rw [he] at hm
  exact hm

/-- The full map of default successors is boring. -/
theorem defaultMap_boring : B.boring B.defaultMap := by
  rw [← B.complete_empty_eq_defaultMap]
  exact B.complete_boring Prescription.empty B.boring_empty

theorem defaultMap_full : B.defaultMap.Full := by
  intro x
  exact ⟨B.defaultChild x, rfl⟩

end OrderedSafety

namespace LevelEvolution
variable (E : LevelEvolution)

/-- The full basic default map on every level. -/
def defaultMaps : E.Maps := fun k => (E.safety k).defaultMap

theorem defaultMaps_boring (k : Nat) : (E.safety k).boring (E.defaultMaps k) :=
  (E.safety k).defaultMap_boring

/-- The canonical default path is obtained by completing the empty maps. -/
noncomputable def defaultPath (x : Fin (E.width 0)) (k : Nat) : Fin (E.width k) :=
  E.walk E.emptyMaps x k

theorem defaultPath_step (x : Fin (E.width 0)) (k : Nat) :
    E.defaultPath x (k + 1) = E.target k (E.defaultPath x k)
      ((E.safety k).defaultChild (E.defaultPath x k)) := by
  exact E.walk_empty_left x k

/-- On infinitely many levels a finite vector of default-path colors is
constant. This is one pigeonhole step, not the whole stabilization fusion. -/
theorem infinite_constant_default_vector {κ : Type u} [Finite κ]
    (colour : ∀ k, Fin (E.width k) → κ) :
    ∃ v : Fin (E.width 0) → κ,
      {k : Nat | ∀ x, colour k (E.defaultPath x k) = v x}.Infinite :=
  E.infinite_constant_left_vector colour

end LevelEvolution
end BoringMilliken
