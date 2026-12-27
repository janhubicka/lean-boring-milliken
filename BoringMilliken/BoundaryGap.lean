import BoringMilliken.GapTransport
import BoringMilliken.PathComposition
import Mathlib.Data.Finset.Sort

/-! # Ordered boundaries for finite selected levels

Every finite collection of selected nodes inherits the ambient order. This
removes the need to supply a separate order-preserving enumeration when
applying the gap-completion lemma. The reindexing lemma identifies the
gap's continuation with a tail at the actual next ambient level.
-/

namespace BoringMilliken
namespace OrderedSublevel

/-- Enumerate exactly the selected indices, in ambient order. -/
noncomputable def ofFinset {n : Nat} (s : Finset (Fin n)) : OrderedSublevel s.card n where
  index := s.orderEmbOfFin rfl
  injective := (s.orderEmbOfFin rfl).injective
  lt_iff := fun _ _ => (s.orderEmbOfFin rfl).lt_iff_lt

@[simp] theorem mem_range_ofFinset {n : Nat} (s : Finset (Fin n)) (x : Fin n) :
    (∃ i, (ofFinset s).index i = x) ↔ x ∈ s := by
  change x ∈ Set.range (s.orderEmbOfFin rfl) ↔ _
  rw [Finset.range_orderEmbOfFin]
  rfl

end OrderedSublevel

namespace LevelEvolution

private theorem dependent_heq' {α : Sort u} {β : α → Sort v} (f : ∀ a, β a)
    {x y : α} (h : x = y) : HEq (f x) (f y) := by
  cases h
  rfl

/-- Dropping the first level is the same evolution as rebasing at level one. -/
theorem afterFirst_eq_tail (E : LevelEvolution) : E.afterFirst = E.tail 1 := by
  cases E with
  | mk width child target order safety =>
      simp [afterFirst, tail, Nat.one_add]
      refine ⟨?_, ?_, ?_⟩
      · apply Function.hfunext rfl
        intro k k' hk
        cases hk
        exact dependent_heq' child (Nat.one_add k).symm
      · apply Function.hfunext rfl
        intro k k' hk
        cases hk
        exact dependent_heq' target (Nat.one_add k).symm
      · apply Function.hfunext rfl
        intro k k' hk
        cases hk
        exact dependent_heq' safety (Nat.one_add k).symm

/-- After rebasing at `s`, the next level is ambient level `s + 1`. -/
theorem tail_afterFirst (E : LevelEvolution) (s : Nat) :
    (E.tail s).afterFirst = E.tail (s + 1) := by
  rw [afterFirst_eq_tail, tail_tail]

end LevelEvolution
end BoringMilliken
