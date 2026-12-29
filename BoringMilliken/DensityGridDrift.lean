import BoringMilliken.DensityAveraging

/-! # Grid probability drift and its telescoping consequence

This file separates the averaging over successor prescriptions from the
actual construction of the random grids. The pointwise AM--GM comparison,
uniform conditional marginal, and probability of a surjective prescription
are explicit hypotheses. This is the numerical transfer in the mixed-grid
argument, not the proof of those hypotheses.
-/

open scoped BigOperators
namespace BoringMilliken.Density

/-- Jensen for an integer power on a finite probability space. -/
theorem weighted_power_jensen {ι : Type*} (S : Finset ι) (w t : ι → ℝ)
    (M : ℕ) (hw : ∀ i ∈ S, 0 ≤ w i) (hS : ∑ i ∈ S, w i = 1)
    (ht : ∀ i ∈ S, 0 ≤ t i) :
    (∑ i ∈ S, w i * t i) ^ M ≤ ∑ i ∈ S, w i * t i ^ M := by
  let a := ∑ i ∈ S, w i * t i
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (ht i hi))
  have h := weighted_pow_tangent S w t M ha hw ht
  have hzero : (∑ i ∈ S, w i * (t i - a)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hS, one_mul]
    change a - a = 0
    ring
  rw [hzero, mul_zero, add_zero, ← Finset.sum_mul, hS, one_mul] at h
  exact h

/-- The two inequalities of the mixed-grid drift, given the pointwise
AM--GM estimate and the surjective-prescription conditions.

Here `F` is the family of surjective successor prescriptions. Its
conditional `R`-average is precisely `Qnext`, and the pointwise
good-grid probability `q` on that family is bounded by `H`.
The weighting is arbitrary as long as it has the stated marginals. -/
theorem mixed_grid_drift {ι : Type*} (S F : Finset ι)
    (w q R : ι → ℝ) (Q Qnext P H γ : ℝ)
    (hF : F ⊆ S) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hpoint : ∀ i ∈ S, q i ≤ R i)
    (hQ : ∑ i ∈ S, w i * q i = Q)
    (hQnext : ∑ i ∈ S, w i * R i = Qnext)
    (hγ : 0 ≤ γ) (hmass : γ ≤ ∑ i ∈ F, w i)
    (haverage : ∑ i ∈ F, w i * R i = (∑ i ∈ F, w i) * Qnext)
    (hH : ∀ i ∈ F, q i ≤ H) (hP : P ≤ Q) :
    0 ≤ Qnext - Q ∧ γ * (P - H) ≤ Qnext - Q := by
  classical
  have hn : ∀ i ∈ S, 0 ≤ w i * (R i - q i) :=
    fun i hi => mul_nonneg (hw i hi) (sub_nonneg.mpr (hpoint i hi))
  have hdiff : ∑ i ∈ S, w i * (R i - q i) = Qnext - Q := by
    simp only [mul_sub, Finset.sum_sub_distrib, hQ, hQnext]
  have hnon : 0 ≤ Qnext - Q := hdiff ▸ Finset.sum_nonneg hn
  have hsub : (∑ i ∈ F, w i * (R i - q i)) ≤ Qnext - Q := by
    rw [← hdiff]
    exact Finset.sum_le_sum_of_subset_of_nonneg hF (fun i hi _ => hn i hi)
  have hqh : (∑ i ∈ F, w i * q i) ≤ (∑ i ∈ F, w i) * H := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hH i hi) (hw i (hF hi)))
  have hFdiff : (∑ i ∈ F, w i) * (Qnext - H) ≤ Qnext - Q := by
    simp only [mul_sub, Finset.sum_sub_distrib, haverage] at hsub ⊢
    linarith
  refine ⟨hnon, ?_⟩
  have hpnext : P ≤ Qnext := by linarith
  by_cases hh : H ≤ Qnext
  · have hmul := mul_le_mul_of_nonneg_right hmass (sub_nonneg.mpr hh)
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hpnext H) hγ).trans (hmul.trans hFdiff)
  · exact (mul_nonpos_of_nonneg_of_nonpos hγ (by linarith : P - H ≤ 0)).trans hnon

/-- From local grid drift on each finite level to the exact grid
amplification bound. `D j` is the dense subset of the entire level
`A j`. The conservation equation identifies the weighted average of
the successor potential with the next level's potential. -/
theorem grid_amplification_of_local_drift {ι : Type*} (n : ℕ)
    (A D : ℕ → Finset ι) (w drift loss : ℕ → ι → ℝ) (Q : ℕ → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (hzero : 0 ≤ Q 0)
    (hsub : ∀ j < n, D j ⊆ A j)
    (hw : ∀ j < n, ∀ x ∈ A j, 0 ≤ w j x)
    (hnon : ∀ j < n, ∀ x ∈ A j, 0 ≤ drift j x)
    (hloss : ∀ j < n, ∀ x ∈ D j, γ * loss j x ≤ drift j x)
    (hconserve : ∀ j < n, ∑ x ∈ A j, w j x * drift j x = Q (j + 1) - Q j) :
    ∑ j ∈ Finset.range n, ∑ x ∈ D j, w j x * loss j x ≤ Q n / γ := by
  apply telescope_loss n Q (fun j => ∑ x ∈ D j, w j x * loss j x) hγ hzero
  intro j hj
  rw [Finset.mul_sum, ← hconserve j hj]
  calc
    _ ≤ ∑ x ∈ D j, w j x * drift j x := by
      apply Finset.sum_le_sum
      intro x hx
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hloss j hj x hx) (hw j hj x (hsub j hj hx))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (hsub j hj) (fun x hx _ =>
      mul_nonneg (hw j hj x hx) (hnon j hj x hx))

end BoringMilliken.Density
