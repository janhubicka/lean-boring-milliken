import BoringMilliken.NestedLevelFusion

namespace BoringMilliken.NestedLevelFusionExample

/-- The tested vector changes with both its stage and its candidate level. -/
def stageColour (n k : Nat) : Bool := (n + k) % 2 == 0

example : ∃ levels : Nat → Nat, StrictMono levels ∧
    ∀ n k, n < k → stageColour (levels n) (levels (k + 1)) =
      stageColour (levels n) (levels (n + 1)) := by
  obtain ⟨levels, _, hstrict, _, hstable⟩ :=
    NestedLevelFusion.exists_nested_levels stageColour 0 Set.univ Set.infinite_univ
  exact ⟨levels, hstrict, hstable⟩

end BoringMilliken.NestedLevelFusionExample
