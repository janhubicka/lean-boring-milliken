import BoringMilliken.DensityIndependent

/-! # Independent rectangular grids

Rows may have different lengths and different probability laws in every
slot. Goodness means that all readouts belong to the same event. Conditioning
on the other rows produces the product of individual success probabilities
in the chosen row. -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι] {J X : ι → Type*}
variable [∀ i, Fintype (J i)] [∀ i, Fintype (X i)]

/-- All choices of one entry in each row lie in the good event. -/
def gridGood (D : (∀ i, X i) → Prop) (r : ∀ i, J i → X i) : Prop :=
  ∀ l : ∀ i, J i, D (fun i => r i (l i))

/-- The probability of a good rectangular grid with independent entries. -/
noncomputable def gridProbability (w : ∀ i, J i → X i → ℝ)
    (D : (∀ i, X i) → Prop) : ℝ :=
  independentProbability (fun i => independentWeight (w i)) (gridGood D)

theorem gridProbability_bounds (w : ∀ i, J i → X i → ℝ)
    (hw : ∀ i j x, 0 ≤ w i j x) (hn : ∀ i j, ∑ x, w i j x = 1)
    (D : (∀ i, X i) → Prop) :
    0 ≤ gridProbability w D ∧ gridProbability w D ≤ 1 :=
  independentProbability_bounds _ (fun i => independentWeight_nonneg _ (hw i))
    (fun i => independentWeight_total _ (hn i)) _

variable [DecidableEq ι]

/-- With other rows fixed, a single candidate entry in row i works if
every readout using that entry is good. -/
def rowWorks (i : ι) (D : (∀ i, X i) → Prop)
    (z : ∀ j : {j // j ≠ i}, J j → X j) (x : X i) : Prop :=
  ∀ l : ∀ j, J j, D ((Equiv.piSplitAt i X).symm (x, fun j => z j (l j)))

/-- The good-grid event conditioned on the other rows is a slotwise event.
The selected coordinate of the readout can be changed independently. -/
theorem gridGood_splitAt (i : ι) (D : (∀ i, X i) → Prop)
    (z : ∀ j : {j // j ≠ i}, J j → X j) (r : J i → X i) :
    gridGood D ((Equiv.piSplitAt i (fun j => J j → X j)).symm (r,z)) ↔
      ∀ k, rowWorks i D z (r k) := by
  constructor
  · intro h k l
    let l' : ∀ j, J j := Function.update l i k
    have hh := h l'
    convert hh using 1
    apply (Equiv.piSplitAt i X).injective
    apply Prod.ext
    · simp [l', Equiv.piSplitAt]
    · funext j
      simp [l', Equiv.piSplitAt, j.property, Function.update_of_ne]
  · intro h l
    have hh := h (l i) l
    convert hh using 1
    apply (Equiv.piSplitAt i X).injective
    apply Prod.ext
    · simp [Equiv.piSplitAt]
    · funext j
      simp [Equiv.piSplitAt, j.property]

/-- The success probability of one entry in a fixed row. -/
noncomputable def rowChance (i : ι) (w : ∀ i, J i → X i → ℝ)
    (D : (∀ i, X i) → Prop) (z : ∀ j : {j // j ≠ i}, J j → X j) (k : J i) : ℝ :=
  ∑ x, w i k x * (if rowWorks i D z x then 1 else 0)

theorem rowChance_nonneg (i : ι) (w : ∀ i, J i → X i → ℝ)
    (hw : ∀ i j x, 0 ≤ w i j x) (D : (∀ i, X i) → Prop)
    (z : ∀ j : {j // j ≠ i}, J j → X j) (k : J i) :
    0 ≤ rowChance i w D z k := by
  apply Finset.sum_nonneg
  intro x hx
  exact mul_nonneg (hw i k x) (by split <;> norm_num)

/-- Condition on other rows and factor the remaining good event into the
product of single-entry chances. -/
theorem gridProbability_condition_row (i : ι) (w : ∀ i, J i → X i → ℝ)
    (D : (∀ i, X i) → Prop) :
    gridProbability w D =
      independentExpectation (fun j : {j // j ≠ i} => independentWeight (w j))
        (fun z => ∏ k, rowChance i w D z k) := by
  unfold gridProbability independentProbability
  rw [independentExpectation_splitAt i]
  unfold independentExpectation
  refine Finset.sum_congr (by ext z; simp) ?_
  intro z hz
  congr 1
  change independentProbability (w i) (fun r =>
    gridGood D ((Equiv.piSplitAt i (fun j => J j → X j)).symm (r,z))) = _
  rw [show (fun r => gridGood D ((Equiv.piSplitAt i (fun j => J j → X j)).symm (r,z))) =
      (fun r => ∀ k, rowWorks i D z (r k)) by
        funext r
        exact propext (gridGood_splitAt i D z r)]
  exact independentProbability_slotwise (w i) (fun _ x => rowWorks i D z x)

/-- Make all positions of row i use the same distribution, that of position k. -/
noncomputable def constantRow (i : ι) (k : J i) (w : ∀ i, J i → X i → ℝ) :
    ∀ i, J i → X i → ℝ :=
  Function.update w i (fun _ => w i k)

theorem constantRow_self (i : ι) (k t : J i) (w : ∀ i, J i → X i → ℝ) :
    constantRow i k w i t = w i k := by simp [constantRow]

theorem constantRow_other (i : ι) (k : J i) (w : ∀ i, J i → X i → ℝ)
    (j : ι) (hj : j ≠ i) :
    constantRow i k w j = w j := by simp [constantRow, Function.update_of_ne hj]

/-- After constantizing the row, the conditional probability is a power. -/
theorem gridProbability_constantRow (i : ι) (k : J i)
    (w : ∀ i, J i → X i → ℝ) (D : (∀ i, X i) → Prop) :
    gridProbability (constantRow i k w) D =
      independentExpectation (fun j : {j // j ≠ i} => independentWeight (w j))
        (fun z => (rowChance i w D z k)^(Fintype.card (J i))) := by
  rw [gridProbability_condition_row i]
  have ho : (fun j : {j // j ≠ i} => independentWeight (constantRow i k w j)) =
      (fun j : {j // j ≠ i} => independentWeight (w j)) := by
    funext j
    rw [constantRow_other i k w j j.property]
  rw [ho]
  unfold independentExpectation
  refine Finset.sum_congr (by ext z; simp) ?_
  intro z hz
  congr 1
  have he (t : J i) : rowChance i (constantRow i k w) D z t = rowChance i w D z k := by
    simp [rowChance, constantRow_self]
  simp [he, Finset.prod_const]

/-- Mixed-grid comparison in one row, for actual independent grid laws.
The other rows have arbitrary distributions. -/
theorem gridProbability_row_amgm (i : ι) [Nonempty (J i)]
    (w : ∀ i, J i → X i → ℝ) (hw : ∀ i j x, 0 ≤ w i j x)
    (D : (∀ i, X i) → Prop) :
    gridProbability w D ≤
      (∑ k, gridProbability (constantRow i k w) D) / (Fintype.card (J i) : ℝ) := by
  rw [gridProbability_condition_row i]
  simp only [gridProbability_constantRow]
  unfold independentExpectation
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z hz
  rw [mul_assoc, ← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _
  · apply independentWeight_nonneg
    intro j y
    exact independentWeight_nonneg _ (hw j) y
  · simpa only [Finset.card_univ] using prod_le_mean_of_powers (Finset.univ : Finset (J i))
      (rowChance i w D z) Finset.univ_nonempty (fun k _ => rowChance_nonneg i w hw D z k)

end BoringMilliken.Density
