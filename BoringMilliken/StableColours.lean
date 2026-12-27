import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Basic

/-! # Stabilizing the finite set of colors above a point

This is the finite-color minimality argument used in the one-dimensional
Halpern–Läuchli base case. It applies to any preorder, including a type whose
elements are already restricted to the boring nodes of a tree.
-/

namespace BoringMilliken
namespace StableColours

variable {α κ : Type*} [Preorder α] [Fintype κ]

/-- The colors attained at or above a point. -/
noncomputable def upperColours (colour : α → κ) (x : α) : Finset κ := by
  classical
  exact Finset.univ.filter (fun c => ∃ y, x ≤ y ∧ colour y = c)

theorem mem_upperColours (colour : α → κ) (x : α) (c : κ) :
    c ∈ upperColours colour x ↔ ∃ y, x ≤ y ∧ colour y = c := by
  classical
  simp [upperColours]

theorem upperColours_anti (colour : α → κ) {x y : α} (hxy : x ≤ y) :
    upperColours colour y ⊆ upperColours colour x := by
  intro c hc
  obtain ⟨z, hyz, hz⟩ := (mem_upperColours colour y c).1 hc
  exact (mem_upperColours colour x c).2 ⟨z, le_trans hxy hyz, hz⟩

/-- Above any starting point is a point whose reachable color set is
unchanged by every further extension. -/
theorem exists_stable_upperColours (colour : α → κ) (x₀ : α) :
    ∃ x, x₀ ≤ x ∧ ∀ y, x ≤ y → upperColours colour y = upperColours colour x := by
  classical
  let R : Nat → Prop := fun n => ∃ x, x₀ ≤ x ∧ (upperColours colour x).card = n
  have hex : ∃ n, R n := ⟨(upperColours colour x₀).card, x₀, le_rfl, rfl⟩
  obtain ⟨x, hx, hcard⟩ := Nat.find_spec hex
  refine ⟨x, hx, ?_⟩
  intro y hxy
  apply Finset.eq_of_subset_of_card_le (upperColours_anti colour hxy)
  have hmin : Nat.find hex ≤ (upperColours colour y).card :=
    Nat.find_min' hex ⟨y, le_trans hx hxy, rfl⟩
  simpa [hcard] using hmin

/-- Every color reachable above a stable point is reachable above each of
its extensions. -/
theorem stable_colour_reachable (colour : α → κ) {x : α}
    (stable : ∀ y, x ≤ y → upperColours colour y = upperColours colour x)
    {y : α} (hxy : x ≤ y) {c : κ} (hc : c ∈ upperColours colour x) :
    ∃ z, y ≤ z ∧ colour z = c := by
  apply (mem_upperColours colour y c).1
  rw [stable y hxy]
  exact hc

end StableColours
end BoringMilliken
