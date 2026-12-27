import BoringMilliken.EndpointPaths

/-! # Uniqueness of parent decoders

When child labels at a fixed parent determine distinct target nodes, the
parent and child decoder of a level evolution is uniquely determined.
This applies in particular when comparing the actual decoder of a compressed
forest with a decoder transported from its long-gap evolution.
-/

namespace BoringMilliken
namespace LevelEvolution
namespace ParentEdges

theorem eq_of_child_target_injective {E : LevelEvolution} (D₁ D₂ : E.ParentEdges)
    (hinj : ∀ k x, Function.Injective (E.target k x)) : D₁ = D₂ := by
  have hp : D₁.parent = D₂.parent := by
    funext k z
    have h := D₁.parent_target k (D₂.parent k z) (D₂.child k z)
    rw [D₂.target_eq k z] at h
    exact h
  cases D₁ with
  | mk p₁ c₁ t₁ =>
    cases D₂ with
    | mk p₂ c₂ t₂ =>
      dsimp only at hp
      cases hp
      have hc : c₁ = c₂ := by
        funext k z
        apply hinj k (p₁ k z)
        exact (t₁ k z).trans (t₂ k z).symm
      cases hc
      rfl

/-- A version using injectivity on the dependent sum of all child edges,
matching the injectivity supplied by the actual and thinned forests. -/
theorem eq_of_edges_injective {E : LevelEvolution} (D₁ D₂ : E.ParentEdges)
    (hinj : ∀ k, Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x =>
      E.target k p.1 p.2)) : D₁ = D₂ := by
  apply eq_of_child_target_injective D₁ D₂
  intro k x a b h
  have hp : (⟨x, a⟩ : Σ y : Fin (E.width k), E.child k y) = ⟨x, b⟩ := hinj k h
  exact eq_of_heq (Sigma.mk.inj hp).2

end ParentEdges
end LevelEvolution
end BoringMilliken
