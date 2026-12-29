import BoringMilliken.ActualFusionStability

/-! # The boring Halpern–Läuchli theorem

Induct uniformly over finite colour types: at the next dimension the
finite stabilization stages need arbitrary finite vectors of colours
in the preceding dimension. The stabilized actual fusion supplies
the missing premise of the checked somewhere-dense/dense/strong
induction.
-/
namespace BoringMilliken
universe u

/-- The non-density somewhere-dense boring Halpern–Läuchli theorem in
every positive dimension, uniformly over finite colour types. -/
theorem productSomewhereDense_positive (n : Nat) :
    ∀ (κ : Type u) [Fintype κ], ProductSomewhereDenseStatement (n+1) κ := by
  induction n with
  | zero =>
    intro κ _
    exact productSomewhereDense_one
  | succ n ih =>
    intro κ _
    have hvec : StabilizationState.VectorStrong (n+1) κ := by
      intro ι _
      let : Fintype (ι → κ) := Fintype.ofFinite _
      exact productSomewhereDense_implies_strong (ih (ι → κ))
    exact productSomewhereDense_succ_of_somewhereDense_and_stabilization
      (ih κ) (productDefaultStabilization_of_vectorStrong hvec)

/-- The non-density dense-matrix boring Halpern–Läuchli theorem in
every positive dimension. -/
theorem productDense_positive (n : Nat) (κ : Type u) [Fintype κ] :
    ProductDenseStatement (n+1) κ :=
  productSomewhereDense_implies_dense (productSomewhereDense_positive n κ)

/-- The boring strong-subtree Halpern–Läuchli theorem in every positive
finite dimension, with no additional stabilization premise. -/
theorem productStrong_positive (n : Nat) (κ : Type u) [Fintype κ] :
    ProductStrongStatement (n+1) κ :=
  productDenseStatement_implies_strong (productDense_positive n κ)

end BoringMilliken
