import BoringMilliken.DensityGridLaw

/-! # Mixed-grid comparison in all coordinates

Average over a single chosen position per row. Applying the actual one-row
AM--GM inequality and resampling the chosen position preserves the law of the
other choices. Thus the original mixed-grid probability is bounded by the
average of the grids with constant prescriptions in every row.
-/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J X : ι → Type*}
variable [∀ i, Fintype (J i)] [∀ i, Fintype (X i)] [∀ i, Nonempty (J i)]

/-- Choose one position uniformly in each nonempty row. -/
noncomputable def uniformPosition (J : ι → Type*) [∀ i, Fintype (J i)] (i : ι) (_ : J i) : ℝ :=
  1 / (Fintype.card (J i) : ℝ)

theorem uniformPosition_total (i : ι) : ∑ k : J i, uniformPosition J i k = 1 := by
  have hc : (0 : ℝ) < Fintype.card (J i) := Nat.cast_pos.mpr Fintype.card_pos
  simp [uniformPosition, Finset.sum_const, nsmul_eq_mul, ne_of_gt hc]

/-- Constantize a chosen family of rows using selected positions. -/
noncomputable def constantRows (S : Finset ι) (l : ∀ i, J i)
    (w : ∀ i, J i → X i → ℝ) : ∀ i, J i → X i → ℝ :=
  fun i k => if i ∈ S then w i (l i) else w i k

theorem constantRows_empty (l : ∀ i, J i) (w : ∀ i, J i → X i → ℝ) :
    constantRows ∅ l w = w := by funext i k; simp [constantRows]

theorem constantRows_nonneg (S : Finset ι) (l : ∀ i, J i)
    (w : ∀ i, J i → X i → ℝ) (hw : ∀ i j x, 0 ≤ w i j x) :
    ∀ i j x, 0 ≤ constantRows S l w i j x := by
  intro i j x
  unfold constantRows
  split <;> apply hw

theorem constantRows_insert (S : Finset ι) (i : ι) (h : i ∉ S)
    (l : ∀ i, J i) (k : J i) (w : ∀ i, J i → X i → ℝ) :
    constantRow i k (constantRows S l w) =
      constantRows (insert i S) (Function.update l i k) w := by
  funext j t
  by_cases he : j = i
  · subst j
    simp [constantRow, constantRows, h]
  · simp [constantRow, constantRows, he, Function.update_of_ne]

/-- Averaging over constant choices on any set of rows can only increase
the original good-grid probability. -/
theorem gridProbability_constantRows_le (S : Finset ι)
    (w : ∀ i, J i → X i → ℝ) (hw : ∀ i j x, 0 ≤ w i j x)
    (D : (∀ i, X i) → Prop) :
    gridProbability w D ≤ independentExpectation (uniformPosition J)
      (fun l => gridProbability (constantRows S l w) D) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [constantRows_empty, independentExpectation, ← Finset.sum_mul,
      independentWeight_total _ uniformPosition_total, one_mul, le_refl]
  | insert i S hi ih =>
    refine ih.trans ?_
    rw [← independentExpectation_resample i (uniformPosition J) (uniformPosition_total i)
      (fun l => gridProbability (constantRows (insert i S) l w) D)]
    unfold independentExpectation
    refine Finset.sum_le_sum ?_
    intro l hl
    apply mul_le_mul_of_nonneg_left
    · have h := gridProbability_row_amgm i (constantRows S l w)
        (constantRows_nonneg S l w hw) D
      simp only [constantRows_insert S i hi] at h
      have he : (∑ k, uniformPosition J i k *
          gridProbability (constantRows (insert i S) (Function.update l i k) w) D) =
          (∑ k, gridProbability (constantRows (insert i S) (Function.update l i k) w) D) /
            (Fintype.card (J i) : ℝ) := by
        simp only [uniformPosition, ← Finset.mul_sum]
        ring
      change gridProbability (constantRows S l w) D ≤
        ∑ k, uniformPosition J i k *
          gridProbability (constantRows (insert i S) (Function.update l i k) w) D
      rw [he]
      exact h
    · exact independentWeight_nonneg _ (fun j k => by unfold uniformPosition; positivity) l

/-- All-row mixed-grid comparison: the right side is exactly the uniform
average over all readout position tuples. -/
theorem gridProbability_mixed_le (w : ∀ i, J i → X i → ℝ)
    (hw : ∀ i j x, 0 ≤ w i j x) (D : (∀ i, X i) → Prop) :
    gridProbability w D ≤ independentExpectation (uniformPosition J)
      (fun l => gridProbability (fun (i : ι) (_ : J i) => w i (l i)) D) := by
  have h := gridProbability_constantRows_le (Finset.univ : Finset ι) w hw D
  have he (l : ∀ i, J i) : constantRows (Finset.univ : Finset ι) l w =
      (fun (i : ι) (_ : J i) => w i (l i)) := by
    funext i k
    simp [constantRows]
  simp only [he] at h
  exact h

end BoringMilliken.Density
