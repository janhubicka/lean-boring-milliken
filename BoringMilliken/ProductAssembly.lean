import BoringMilliken.ForestTuples

/-! # Product tuple images under actual endpoint maps

Assemble the zero-shifted product representation with the unshifted
root-tuple theorem. The resulting image is represented by its actual
root-indexed endpoint paths; the theorem does not prove a Ramsey result.
-/


/-! Equality transport for level evolutions and their boring tuples. -/
namespace BoringMilliken
namespace LevelEvolution

private theorem transport_dep_heq {α : Sort u} {β : α → Sort v} (f : ∀ a, β a)
    {x y : α} (h : x = y) : HEq (f x) (f y) := by cases h; rfl

/-- Rebasing at level zero is exactly the original evolution. -/
theorem tail_zero (E : LevelEvolution) : E.tail 0 = E := by
  cases E with
  | mk width child target order safety =>
    simp [tail]
    refine ⟨?_, ?_, ?_⟩
    · apply Function.hfunext rfl
      intro k k' hk
      cases hk
      exact transport_dep_heq child (Nat.zero_add k)
    · apply Function.hfunext rfl
      intro k k' hk
      cases hk
      exact transport_dep_heq target (Nat.zero_add k)
    · apply Function.hfunext rfl
      intro k k' hk
      cases hk
      exact transport_dep_heq safety (Nat.zero_add k)

/-- Boringness is invariant when the evolution, level and tuple are
identified by equality. -/
theorem RootTuple.boring_heq {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    {h₁ h₂ : Nat} (hh : h₁ = h₂) {x : E₁.RootTuple h₁} {y : E₂.RootTuple h₂}
    (hxy : HEq x y) : x.Boring ↔ y.Boring := by
  cases he
  cases hh
  cases hxy
  rfl

end LevelEvolution
end BoringMilliken

namespace BoringMilliken
namespace OrderedForest
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- The actual image of a product tuple under a boring partial endpoint map
is boring exactly when its original root-to-endpoint map is boring. -/
theorem product_endpoint_image_boring_iff {h j : Nat}
    (v : T.ProductLevel (0 + h)) (F : O.EndpointMap (0 + h) j)
    (hf : F.Boring B) (hdom : ∀ a, F.active ((O.productToRoot B v) a)) :
    LevelEvolution.RootTuple.Boring (O.toLevelEvolution B)
      (fun a => (F.paths B).node ((O.productToRoot B v) a) j) ↔
    (O.rootTupleEndpoint B (O.productToRoot B v) (O.productToRoot_follows B v)).Boring B := by
  let E := O.toLevelEvolution B
  let x0 := O.productToRoot B v
  let x : E.RootTuple (0 + h) := x0
  have hbor : x0.Boring ↔ x.Boring :=
    LevelEvolution.RootTuple.boring_heq (E.tail_zero) (Nat.zero_add h).symm HEq.rfl
  calc
    LevelEvolution.RootTuple.Boring E (fun a => (F.paths B).node (x a) j) ↔ x.Boring :=
      O.rootTuple_endpoint_image_boring_iff B F x hf hdom
    _ ↔ x0.Boring := hbor.symm
    _ ↔ (O.rootTupleEndpoint B (O.productToRoot B v) (O.productToRoot_follows B v)).Boring B :=
      O.product_boring_iff_endpoint B v

end OrderedForest
end BoringMilliken
