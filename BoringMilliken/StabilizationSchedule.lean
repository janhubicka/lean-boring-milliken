import BoringMilliken.FiniteStabilization

/-! # Scheduling the finite stabilization stages

Each successive state has a longer stable initial segment; the actual
finite chain between consecutive states fixes all earlier level numbers
and transports its colour back to the preceding state. Constructing the
single ambient strong-product fusion limit remains separate.
-/
namespace BoringMilliken
namespace StabilizationState

universe u

variable {d : Nat} {κ : Type u} [Fintype κ]

/-- A state in which all levels strictly below the frontier are stable. -/
structure StablePrefix (n : Nat) where
  state : StabilizationState d κ
  stable : ∀ m < n, ∀ x : state.Tuple m, state.Stable m x

namespace StablePrefix

/-- At the next frontier, choose the actual finite chain and its stable
endpoint state. -/
noncomputable def advance {n : Nat} (P : StablePrefix (d := d) (κ := κ) n)
    (hstrong : VectorStrong d κ) :
    Σ Q : StablePrefix (d := d) (κ := κ) (n + 1), ProtectedChain n P.state Q.state := by
  let h := P.state.exists_finite_stabilization_through n hstrong P.stable
  let Y := Classical.choose h
  let C := Classical.choose (Classical.choose_spec h)
  have hc := Classical.choose_spec (Classical.choose_spec h)
  exact ⟨⟨Y, fun m hm x => hc.1 m (by omega) x⟩, C⟩

end StablePrefix

/-- Starting with the original forest, choose successively longer stable
initial segments. No density statement is used in this schedule. -/
noncomputable def stabilizationSchedule (X : StabilizationState d κ)
    (hstrong : VectorStrong d κ) : (n : Nat) → StablePrefix (d := d) (κ := κ) n
  | 0 => ⟨X, by omega⟩
  | n + 1 => ((stabilizationSchedule X hstrong n).advance hstrong).1

/-- The actual finite chain connecting consecutive scheduled states. -/
noncomputable def stabilizationScheduleChain (X : StabilizationState d κ)
    (hstrong : VectorStrong d κ) (n : Nat) :
    ProtectedChain n (stabilizationSchedule X hstrong n).state
      (stabilizationSchedule X hstrong (n + 1)).state :=
  ((stabilizationSchedule X hstrong n).advance hstrong).2

/-- Every level of the schedule through its current processed frontier
is stable. -/
theorem stabilizationSchedule_stable (X : StabilizationState d κ)
    (hstrong : VectorStrong d κ) (n m : Nat) (hm : m ≤ n) :
    ∀ x : (stabilizationSchedule X hstrong (n + 1)).state.Tuple m,
      (stabilizationSchedule X hstrong (n + 1)).state.Stable m x :=
  (stabilizationSchedule X hstrong (n + 1)).stable m (by omega)

/-- Each finite stage fixes all earlier level numbers in the preceding
state, as required for fusion. -/
theorem stabilizationSchedule_levels_fixed (X : StabilizationState d κ)
    (hstrong : VectorStrong d κ) (n m : Nat) (hm : m < n) :
    (stabilizationScheduleChain X hstrong n).ambientLevels m = m :=
  (stabilizationScheduleChain X hstrong n).ambientLevels_fixed m hm

end StabilizationState
end BoringMilliken
