import BoringMilliken.DensityGridLaw
import BoringMilliken.DensityIndependentMap
import BoringMilliken.DensityGridDrift

/-! # Jensen amplification of independent rectangular grids

Activate rows one at a time, keeping a single distinguished readout
in each remaining row. Each activation raises the preceding lower bound
to the power given by the length of the newly activated row. -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J X : ι → Type*}
variable [∀ i, Fintype (J i)] [∀ i, Fintype (X i)]

/-- Goodness on active rows, with all other readouts fixed. -/
def gridGoodOn (S : Finset ι) (l₀ : ∀ i, J i)
    (D : (∀ i, X i) → Prop) (r : ∀ i, J i → X i) : Prop :=
  ∀ l : ∀ i, J i, (∀ j ∉ S, l j = l₀ j) → D (fun j => r j (l j))

/-- The probability of goodness on the active rows. -/
noncomputable def gridProbabilityOn (S : Finset ι) (l₀ : ∀ i, J i)
    (w : ∀ i, X i → ℝ) (D : (∀ i, X i) → Prop) : ℝ :=
  independentProbability (fun i => independentWeight (fun (_ : J i) => w i))
    (gridGoodOn S l₀ D)

/-- The event imposed on an individual candidate in the distinguished row. -/
def rowWorksOn (S : Finset ι) (l₀ : ∀ i, J i) (i : ι)
    (D : (∀ i, X i) → Prop) (z : ∀ j : {j // j ≠ i}, J j → X j)
    (x : X i) : Prop :=
  ∀ l : ∀ j, J j, (∀ j ∉ S, j ≠ i → l j = l₀ j) →
    D ((Equiv.piSplitAt i X).symm (x, fun j => z j (l j)))

omit [Fintype ι] [∀ i, Fintype (J i)] [∀ i, Fintype (X i)] in
theorem gridGoodOn_insert (S : Finset ι) (l₀ : ∀ i, J i) (i : ι)
    (D : (∀ i, X i) → Prop) (z : ∀ j : {j // j ≠ i}, J j → X j)
    (r : J i → X i) :
    gridGoodOn (insert i S) l₀ D ((Equiv.piSplitAt i (fun j => J j → X j)).symm (r,z)) ↔
      ∀ k, rowWorksOn S l₀ i D z (r k) := by
  constructor
  · intro h k l hl
    let l' : ∀ j, J j := Function.update l i k
    have hh := h l' (by
      intro j hj
      have hji : j ≠ i := fun e => hj (e ▸ Finset.mem_insert_self i S)
      have hjs : j ∉ S := fun e => hj (Finset.mem_insert_of_mem e)
      simpa [l', Function.update_of_ne hji] using hl j hjs hji)
    convert hh using 1
    apply (Equiv.piSplitAt i X).injective
    apply Prod.ext
    · simp [l', Equiv.piSplitAt]
    · funext j
      simp [l', Equiv.piSplitAt, j.property, Function.update_of_ne]
  · intro h l hl
    have hh := h (l i) l (by
      intro j hjs hji
      apply hl j
      simp [hjs, hji])
    convert hh using 1
    apply (Equiv.piSplitAt i X).injective
    apply Prod.ext
    · simp [Equiv.piSplitAt]
    · funext j
      simp [Equiv.piSplitAt, j.property]

omit [Fintype ι] [∀ i, Fintype (J i)] [∀ i, Fintype (X i)] in
theorem gridGoodOn_readout (S : Finset ι) (l₀ : ∀ i, J i) (i : ι) (hi : i ∉ S)
    (D : (∀ i, X i) → Prop) (z : ∀ j : {j // j ≠ i}, J j → X j)
    (r : J i → X i) :
    gridGoodOn S l₀ D ((Equiv.piSplitAt i (fun j => J j → X j)).symm (r,z)) ↔
      rowWorksOn S l₀ i D z (r (l₀ i)) := by
  constructor
  · intro h l hl
    let l' : ∀ j, J j := Function.update l i (l₀ i)
    have hh := h l' (by
      intro j hj
      by_cases e : j = i
      · subst j; simp [l']
      · simpa [l', Function.update_of_ne e] using hl j hj e)
    convert hh using 1
    apply (Equiv.piSplitAt i X).injective
    apply Prod.ext
    · simp [l', Equiv.piSplitAt]
    · funext j
      simp [l', Equiv.piSplitAt, j.property, Function.update_of_ne]
  · intro h l hl
    have hh := h l (fun j hj _ => hl j hj)
    convert hh using 1
    apply (Equiv.piSplitAt i X).injective
    apply Prod.ext
    · simp [Equiv.piSplitAt, hl i hi]
    · funext j
      simp [Equiv.piSplitAt, j.property]

/-- Probability of the conditioned one-entry event. -/
noncomputable def rowChanceOn (S : Finset ι) (l₀ : ∀ i, J i) (i : ι)
    (w : ∀ i, X i → ℝ) (D : (∀ i, X i) → Prop)
    (z : ∀ j : {j // j ≠ i}, J j → X j) : ℝ :=
  ∑ x, w i x * (if rowWorksOn S l₀ i D z x then 1 else 0)

theorem gridProbabilityOn_insert (S : Finset ι) (l₀ : ∀ i, J i) (i : ι)
    (w : ∀ i, X i → ℝ) (D : (∀ i, X i) → Prop) :
    gridProbabilityOn (insert i S) l₀ w D =
      independentExpectation (fun j : {j // j ≠ i} =>
        independentWeight (fun (_ : J j) => w j))
        (fun z => rowChanceOn S l₀ i w D z ^ Fintype.card (J i)) := by
  unfold gridProbabilityOn independentProbability
  rw [independentExpectation_splitAt i]
  unfold independentExpectation
  refine Finset.sum_congr (by ext z; simp) ?_
  intro z hz
  congr 1
  change independentProbability (fun (_ : J i) => w i) (fun r =>
    gridGoodOn (insert i S) l₀ D ((Equiv.piSplitAt i (fun j => J j → X j)).symm (r,z))) = _
  rw [show (fun r => gridGoodOn (insert i S) l₀ D ((Equiv.piSplitAt i (fun j => J j → X j)).symm (r,z))) =
      (fun r => ∀ k, rowWorksOn S l₀ i D z (r k)) by
        funext r
        exact propext (gridGoodOn_insert S l₀ i D z r)]
  rw [independentProbability_slotwise]
  simp [rowChanceOn, Finset.prod_const]

theorem gridProbabilityOn_readout (S : Finset ι) (l₀ : ∀ i, J i) (i : ι)
    (hi : i ∉ S) (w : ∀ i, X i → ℝ) (hn : ∀ i, ∑ x, w i x = 1)
    (D : (∀ i, X i) → Prop) :
    gridProbabilityOn S l₀ w D =
      independentExpectation (fun j : {j // j ≠ i} =>
        independentWeight (fun (_ : J j) => w j)) (rowChanceOn S l₀ i w D) := by
  unfold gridProbabilityOn independentProbability
  rw [independentExpectation_splitAt i]
  unfold independentExpectation
  refine Finset.sum_congr (by ext z; simp) ?_
  intro z hz
  congr 1
  change independentProbability (fun (_ : J i) => w i) (fun r =>
    gridGoodOn S l₀ D ((Equiv.piSplitAt i (fun j => J j → X j)).symm (r,z))) = _
  rw [show (fun r => gridGoodOn S l₀ D ((Equiv.piSplitAt i (fun j => J j → X j)).symm (r,z))) =
      (fun r => rowWorksOn S l₀ i D z (r (l₀ i))) by
        funext r
        exact propext (gridGoodOn_readout S l₀ i hi D z r)]
  classical
  simpa only [rowChanceOn] using
    independent_readout_probability (l₀ i) (fun (_ : J i) => w i) (fun _ => hn i)
      (rowWorksOn S l₀ i D z)

theorem gridProbabilityOn_jensen (S : Finset ι) (l₀ : ∀ i, J i) (i : ι)
    (hi : i ∉ S) (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (hn : ∀ i, ∑ x, w i x = 1) (D : (∀ i, X i) → Prop) :
    gridProbabilityOn S l₀ w D ^ Fintype.card (J i) ≤
      gridProbabilityOn (insert i S) l₀ w D := by
  rw [gridProbabilityOn_readout S l₀ i hi w hn D, gridProbabilityOn_insert]
  unfold independentExpectation
  apply weighted_power_jensen
  · intro z hz
    exact independentWeight_nonneg (fun j : {j // j ≠ i} => independentWeight (fun (_ : J j) => w j))
      (fun j => independentWeight_nonneg _ (fun _ => hw j)) z
  · exact independentWeight_total _ (fun j => independentWeight_total _ (fun _ => hn j))
  · intro z hz
    apply Finset.sum_nonneg
    intro x hx
    exact mul_nonneg (hw i x) (by split <;> norm_num)

omit [DecidableEq ι] in
theorem gridProbabilityOn_empty (l₀ : ∀ i, J i)
    (w : ∀ i, X i → ℝ) (hn : ∀ i, ∑ x, w i x = 1)
    (D : (∀ i, X i) → Prop) :
    gridProbabilityOn ∅ l₀ w D = independentProbability w D := by
  unfold gridProbabilityOn independentProbability
  have he : (fun r => gridGoodOn ∅ l₀ D r) =
      (fun r => D (fun j => r j (l₀ j))) := by
    funext r
    apply propext
    constructor
    · intro h
      exact h l₀ (by simp)
    · intro h l hl
      have e : l = l₀ := funext (fun j => hl j (by simp))
      subst l
      exact h
  simp only [show ∀ r, gridGoodOn ∅ l₀ D r = D (fun j => r j (l₀ j)) from congrFun he]
  have hh := independent_row_readout (fun i (_ : J i) => w i) (fun i _ => hn i) l₀
    (fun x => if D x then (1 : ℝ) else 0)
  convert hh using 1

/-- All-row Jensen lower bound, including heterogeneous row lengths. -/
theorem gridProbability_jensen (l₀ : ∀ i, J i)
    (w : ∀ i, X i → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (hn : ∀ i, ∑ x, w i x = 1) (D : (∀ i, X i) → Prop) :
    independentProbability w D ^ (∏ i, Fintype.card (J i)) ≤
      gridProbability (fun i (_ : J i) => w i) D := by
  have h (S : Finset ι) : independentProbability w D ^ (∏ i ∈ S, Fintype.card (J i)) ≤
      gridProbabilityOn S l₀ w D := by
    induction S using Finset.induction_on with
    | empty => simp [gridProbabilityOn_empty l₀ w hn D]
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, mul_comm, pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg (independentProbability_bounds w hw hn D).1 _) ih _).trans
        (gridProbabilityOn_jensen S l₀ i hi w hw hn D)
  have he : gridProbabilityOn Finset.univ l₀ w D =
      gridProbability (fun i (_ : J i) => w i) D := by
    unfold gridProbabilityOn gridProbability
    congr 1
    funext r
    apply propext
    constructor
    · intro h l
      exact h l (by simp)
    · intro h l _
      exact h l
  exact he ▸ h Finset.univ

end BoringMilliken.Density
