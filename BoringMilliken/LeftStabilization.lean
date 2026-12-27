import BoringMilliken.Paths
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi

/-! # Finite-vector stabilization on left paths

The infinite pigeonhole step used at one stage of the manuscript's fusion.
This does not construct the entire fusion or prove the one-dimensional
Halpern–Läuchli theorem.
-/

namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- The empty prescription at every level. -/
def emptyMaps : E.Maps := fun _ => Prescription.empty

theorem emptyMaps_boring (k : Nat) : (E.safety k).boring (E.emptyMaps k) :=
  (E.safety k).boring_empty

/-- Completion of empty maps follows the distinguished left successors. -/
theorem walk_empty_left (x : Fin (E.width 0)) (k : Nat) :
    E.walk E.emptyMaps x (k + 1) =
      E.target k (E.walk E.emptyMaps x k)
        ((E.safety k).safe (E.walk E.emptyMaps x k) Prescription.empty) := by
  rw [E.walk_succ, transition, (E.safety k).completedChild_left]
  intro y hy
  rfl

/-- On infinitely many levels, all the left paths from a fixed finite
starting level have the same finite vector of colors. This is the single
pigeonhole step used before the manuscript's fusion. -/
theorem infinite_constant_left_vector {κ : Type u} [Finite κ]
    (colour : ∀ k, Fin (E.width k) → κ) :
    ∃ v : Fin (E.width 0) → κ,
      {k : Nat | ∀ x, colour k (E.walk E.emptyMaps x k) = v x}.Infinite := by
  classical
  letI : Fintype κ := Fintype.ofFinite κ
  let vector : Nat → Fin (E.width 0) → κ := fun k x => colour k (E.walk E.emptyMaps x k)
  obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber vector
  have heq : {k : Nat | ∀ x, colour k (E.walk E.emptyMaps x k) = v x} =
      vector ⁻¹' {v} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => funext h, fun h x => congrFun h x⟩
  refine ⟨v, ?_⟩
  rw [heq]
  exact Set.infinite_coe_iff.mp hv

end LevelEvolution
end BoringMilliken
