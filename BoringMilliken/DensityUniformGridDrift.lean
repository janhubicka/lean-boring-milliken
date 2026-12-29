import BoringMilliken.DensityMixedGrid

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι] {B X : ι → Type*}
variable [∀ i, Fintype (B i)] [∀ i, Fintype (X i)] [∀ i, Nonempty (B i)]

/-- The uniform mixture of the coordinate laws. -/
noncomputable def uniformMixture (v : ∀ i, B i → X i → ℝ) : ∀ i, X i → ℝ :=
  fun i x => uniformAverage (fun a => v i a x)

omit [Fintype ι] [∀ i, Fintype (X i)] [∀ i, Nonempty (B i)] in
theorem uniformMixture_nonneg (v : ∀ i, B i → X i → ℝ)
    (hv : ∀ i k x, 0 ≤ v i k x) (i : ι) (x : X i) : 0 ≤ uniformMixture v i x := by
  unfold uniformMixture uniformAverage
  exact div_nonneg (Finset.sum_nonneg (fun a _ => hv i a x)) (Nat.cast_nonneg _)

omit [Fintype ι] in
theorem uniformMixture_total (v : ∀ i, B i → X i → ℝ)
    (hn : ∀ i k, ∑ x, v i k x = 1) (i : ι) : ∑ x, uniformMixture v i x = 1 := by
  unfold uniformMixture uniformAverage
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [hn, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem uniformMixture_grid_jensen (b : ι → ℕ) (hb : ∀ i, 0 < b i)
    (v : ∀ i, B i → X i → ℝ) (hv : ∀ i k x, 0 ≤ v i k x)
    (hn : ∀ i k, ∑ x, v i k x = 1) (D : (∀ i, X i) → Prop) :
    independentProbability (uniformMixture v) D ^ (∏ i, b i) ≤
      gridProbability (fun i (_ : Fin (b i)) => uniformMixture v i) D := by
  classical
  have h := gridProbability_jensen
      (fun i => (⟨0,hb i⟩ : Fin (b i))) (uniformMixture v)
      (uniformMixture_nonneg v hv) (uniformMixture_total v hn) D
  simp only [Fintype.card_fin] at h
  exact h

end BoringMilliken.Density
