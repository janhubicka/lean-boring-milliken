import BoringMilliken.DensityBlockCorrelation

/-! # Dense pullbacks of independent laws under random supported maps -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι] {X Y : ι → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

/-- Sampling one continuation independently for every input slot
and then a random input has the mixture law. -/
theorem independent_pullback_expectation
    (u : ∀ i, X i → ℝ) (v : ∀ i, X i → Y i → ℝ)
    (hn : ∀ i x, ∑ y, v i x y = 1) (D : (∀ i, Y i) → Prop) :
    independentExpectation (fun i => independentWeight (v i))
      (fun r : ∀ i, X i → Y i => independentProbability u (fun x => D (fun i => r i (x i)))) =
      independentProbability (fun i y => ∑ x, u i x * v i x y) D := by
  classical
  rw [independent_mixture_probability]
  simp only [independentProbability, independentExpectation]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  calc
    _ = independentWeight u x * independentExpectation (fun i => independentWeight (v i))
        (fun r : ∀ i, X i → Y i => if D (fun i => r i (x i)) then 1 else 0) := by
      unfold independentExpectation
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = _ := by
      rw [independent_row_readout v hn x (fun y => if D y then (1 : ℝ) else 0)]
      unfold independentExpectation
      rw [Finset.mul_sum]

/-- Some supported map has a pullback event at least as dense as under
the mixture law. -/
theorem independent_dense_pullback
    (u : ∀ i, X i → ℝ) (v : ∀ i, X i → Y i → ℝ)
    (hv : ∀ i x y, 0 ≤ v i x y) (hn : ∀ i x, ∑ y, v i x y = 1)
    (D : (∀ i, Y i) → Prop) :
    ∃ r : ∀ i, X i → Y i, (∀ i x, 0 < v i x (r i x)) ∧
      independentProbability (fun i y => ∑ x, u i x * v i x y) D ≤
        independentProbability u (fun x => D (fun i => r i (x i))) := by
  classical
  obtain ⟨r, hr, hmean⟩ := independentExpectation_supported_ge
    (fun i => independentWeight (v i))
    (fun i => independentWeight_nonneg (v i) (hv i))
    (fun i => independentWeight_total (v i) (hn i))
    (fun r : ∀ i, X i → Y i => independentProbability u (fun x => D (fun i => r i (x i))))
  refine ⟨r, ?_, ?_⟩
  · intro i x
    by_contra! h
    have hz : v i x (r i x) = 0 := le_antisymm h (hv i x _)
    have hz' : independentWeight (v i) (r i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) hz
    have hz'' : independentWeight (fun i => independentWeight (v i)) r = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz'
    linarith
  · rwa [independent_pullback_expectation u v hn D] at hmean

end BoringMilliken.Density
