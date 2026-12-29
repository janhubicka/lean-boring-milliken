import BoringMilliken.RefinementStabilityComposition

/-! # Collapse finite stabilization to a single actual refinement

A finite chain is not merely a sequence of abstract states. Geometric
composition and the exact stability equivalence let us choose one
actual ambient refinement for each processed frontier.
-/
namespace BoringMilliken
namespace StabilizationState
universe u
variable {d n : Nat} {κ : Type u} {X Y : StabilizationState d κ}

namespace ProtectedChain

/-- A collapsed chain either acts as the identity on levels and stable
levels, or is realized by one actual boring refinement. -/
inductive Collapsed (C : ProtectedChain n X Y) where
  | identity (levels : C.ambientLevels = id)
      (stable : ∀ m, (∀ x : X.Tuple m, X.Stable m x) ↔ (∀ y : Y.Tuple m, Y.Stable m y))
  | actual (R : X.Refinement) (levels : R.levels = C.ambientLevels)
      (stable : ∀ m, (∀ x : R.target.Tuple m, R.target.Stable m x) ↔
        (∀ y : Y.Tuple m, Y.Stable m y))

/-- Prepending a protected step to a collapsed chain always gives a
single actual refinement, with its level and stability certificates. -/
noncomputable def prependCollapsed (P : X.ProtectedStep n) (C : ProtectedChain n P.target Y)
    (D : C.Collapsed) :
    {R : X.Refinement // R.levels = (ProtectedChain.cons P C).ambientLevels ∧
      ∀ m, (∀ x : R.target.Tuple m, R.target.Stable m x) ↔ (∀ y : Y.Tuple m, Y.Stable m y)} := by
  cases D with
  | identity hl hs =>
    refine ⟨P.refinement, ?_, hs⟩
    funext m
    change P.refinement.levels m = P.refinement.levels (C.ambientLevels m)
    rw [hl]
    rfl
  | actual Q hl hs =>
    refine ⟨P.refinement.compose Q, ?_, fun m =>
      (P.refinement.compositeStableLevel_iff Q m).trans (hs m)⟩
    funext m
    change P.refinement.levels (Q.levels m) = P.refinement.levels (C.ambientLevels m)
    rw [hl]

/-- Collapse all the refinements of a finite chain, retaining exact
level and stability certificates. The empty chain needs no compression. -/
noncomputable def collapse : {A D : StabilizationState d κ} →
    (C : ProtectedChain n A D) → C.Collapsed
  | _, _, .nil _ => .identity rfl (fun _ => Iff.rfl)
  | _, _, .cons P C =>
    let R := prependCollapsed P C (collapse C)
    .actual R.1 R.2.1 R.2.2

end ProtectedChain

variable [Fintype κ]

/-- At each frontier, a single actual boring strong refinement stabilizes
every level through that frontier and fixes all earlier level numbers. -/
theorem exists_actual_stabilization (X : StabilizationState d κ) (n : Nat)
    (hstrong : VectorStrong d κ)
    (hprev : ∀ m < n, ∀ x : X.Tuple m, X.Stable m x) :
    ∃ R : X.Refinement, (∀ m < n, R.levels m = m) ∧
      ∀ m ≤ n, ∀ x : R.target.Tuple m, R.target.Stable m x := by
  obtain ⟨x, hx⟩ := X.evolution.exists_boring_rootTuple n
  obtain ⟨P, _⟩ := X.exists_protectedStep n ⟨x, hx⟩ hstrong
  have hp : ∀ m < n, ∀ y : P.target.Tuple m, P.target.Stable m y := by
    intro m hm y
    obtain ⟨z, rfl⟩ := (P.transport m (Nat.le_of_lt hm)).surjective y
    exact P.preserves m (Nat.le_of_lt hm) z (hprev m hm z)
  obtain ⟨Y, C, hY, _⟩ := P.target.exists_finite_stabilization_through n hstrong hp
  let R := ProtectedChain.prependCollapsed P C C.collapse
  refine ⟨R.1, ?_, ?_⟩
  · intro m hm
    rw [R.2.1]
    exact (ProtectedChain.cons P C).ambientLevels_fixed m hm
  · intro m hm
    exact (R.2.2 m).2 (hY m hm)

end StabilizationState
end BoringMilliken
