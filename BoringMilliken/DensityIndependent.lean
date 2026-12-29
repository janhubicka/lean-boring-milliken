import BoringMilliken.DensityFiniteAMGM
import Mathlib.Data.Fintype.BigOperators

/-! # Finite independent-product laws

A finite set of possibly heterogeneous slots is sufficient for all
random lists. The event, mixture and partial-readout identities are
proved with finite sums, without a probability-space axiom.
-/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- Product weight of independent choices in finitely many slots. -/
noncomputable def independentWeight (w : ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ :=
  ∏ i, w i (x i)

theorem independentWeight_nonneg (w : ∀ i, X i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (x : ∀ i, X i) : 0 ≤ independentWeight w x :=
  Finset.prod_nonneg (fun i _ => hw i (x i))

/-- The product law is normalized when each slot is normalized. -/
theorem independentWeight_total (w : ∀ i, X i → ℝ)
    (hw : ∀ i, ∑ x, w i x = 1) :
    ∑ x, independentWeight w x = 1 := by
  classical
  unfold independentWeight
  rw [← Fintype.prod_sum]
  simp [hw]

/-- Expectation of an arbitrary function under the product law. -/
noncomputable def independentExpectation (w : ∀ i, X i → ℝ)
    (f : (∀ i, X i) → ℝ) : ℝ :=
  ∑ x, independentWeight w x * f x

/-- Probability of a finite event. -/
noncomputable def independentProbability (w : ∀ i, X i → ℝ)
    (E : (∀ i, X i) → Prop) : ℝ :=
  independentExpectation w (fun x => if E x then 1 else 0)

theorem independentProbability_mono (w : ∀ i, X i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) {E F : (∀ i, X i) → Prop}
    (hEF : ∀ x, E x → F x) :
    independentProbability w E ≤ independentProbability w F := by
  classical
  unfold independentProbability independentExpectation
  apply Finset.sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (independentWeight_nonneg w hw x)
  by_cases he : E x
  · simp [he, hEF x he]
  · simp [he]; split <;> norm_num

theorem independentProbability_bounds (w : ∀ i, X i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hn : ∀ i, ∑ x, w i x = 1)
    (E : (∀ i, X i) → Prop) :
    0 ≤ independentProbability w E ∧ independentProbability w E ≤ 1 := by
  classical
  refine ⟨?_, ?_⟩
  · apply Finset.sum_nonneg
    intro x hx
    apply mul_nonneg (independentWeight_nonneg w hw x)
    change 0 ≤ (if E x then (1 : ℝ) else 0)
    split <;> norm_num
  · rw [← independentWeight_total w hn]
    apply Finset.sum_le_sum
    intro x hx
    conv_rhs => rw [← mul_one (independentWeight w x)]
    apply mul_le_mul_of_nonneg_left _ (independentWeight_nonneg w hw x)
    change (if E x then (1 : ℝ) else 0) ≤ 1
    split <;> norm_num

/-- The probability of independent slotwise events factors as a product. -/
theorem independentProbability_slotwise (w : ∀ i, X i → ℝ)
    (E : ∀ i, X i → Prop) :
    independentProbability w (fun x => ∀ i, E i (x i)) =
      ∏ i, ∑ x, w i x * (if E i x then 1 else 0) := by
  classical
  unfold independentProbability independentExpectation independentWeight
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.prod_mul_distrib]
  congr 1
  by_cases h : ∀ i, E i (x i)
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hn : ¬ ∀ i, E i (x i) := fun h => hi (h i)
    simp only [if_neg hn]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Independent probability under componentwise mixtures equals the iterated
expectation over all label prescriptions and the corresponding conditional
independent probability. This is the finite law of total probability. -/
theorem independent_mixture_expectation {B : ι → Type*} [∀ i, Fintype (B i)]
    (v : ∀ i, B i → ℝ) (w : ∀ i, B i → X i → ℝ)
    (f : (∀ i, X i) → ℝ) :
    independentExpectation (fun i x => ∑ b, v i b * w i b x) f =
      independentExpectation v (fun b => independentExpectation (fun i => w i (b i)) f) := by
  classical
  unfold independentExpectation independentWeight
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- The event version of the independent mixture identity. -/
theorem independent_mixture_probability {B : ι → Type*} [∀ i, Fintype (B i)]
    (v : ∀ i, B i → ℝ) (w : ∀ i, B i → X i → ℝ)
    (E : (∀ i, X i) → Prop) :
    independentProbability (fun i x => ∑ b, v i b * w i b x) E =
      independentExpectation v (fun b => independentProbability (fun i => w i (b i)) E) :=
  independent_mixture_expectation v w _

/-- Separate independent slots into a subfamily and its complement. -/
theorem independentExpectation_split (p : ι → Prop) [DecidablePred p]
    (w : ∀ i, X i → ℝ) (f : (∀ i, X i) → ℝ) :
    independentExpectation w f =
      independentExpectation (fun i : {i // ¬ p i} => w i)
        (fun z => independentExpectation (fun i : {i // p i} => w i)
          (fun y => f ((Equiv.piEquivPiSubtypeProd p X).symm (y,z)))) := by
  let e := Equiv.piEquivPiSubtypeProd p X
  unfold independentExpectation
  calc
    _ = ∑ v : (∀ i : {i // p i}, X i) × (∀ i : {i // ¬ p i}, X i),
        (independentWeight (fun i : {i // p i} => w i) v.1 *
         independentWeight (fun i : {i // ¬p i} => w i) v.2) * f (e.symm v) := by
      apply Fintype.sum_equiv e
      intro x
      simp only [Equiv.symm_apply_apply]
      unfold independentWeight
      rw [← Fintype.prod_subtype_mul_prod_subtype p (fun i => w i (x i))]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr (by ext z; simp) ?_
      intro z hz
      refine Finset.sum_congr (by ext y; simp) ?_
      intro y hy
      ring


/-- Coordinate projection to any selected subfamily preserves its product law. -/
theorem independentProjection (p : ι → Prop) [DecidablePred p]
    (w : ∀ i, X i → ℝ) (hn : ∀ i, ∑ x, w i x = 1)
    (f : (∀ i : {i // p i}, X i) → ℝ) :
    independentExpectation w (fun x => f (fun i => x i)) =
      independentExpectation (fun i : {i // p i} => w i) f := by
  rw [independentExpectation_split p]
  have he (y : ∀ i : {i // p i}, X i) (z : ∀ i : {i // ¬p i}, X i) :
      (fun i : {i // p i} => (Equiv.piEquivPiSubtypeProd p X).symm (y,z) i) = y := by
    funext i
    simp [Equiv.piEquivPiSubtypeProd, i.property]
  simp only [he]
  unfold independentExpectation
  rw [← Finset.sum_mul]
  have hwt := independentWeight_total (fun i : {i // ¬p i} => w i) (fun i => hn i)
  rw [hwt, one_mul]


/-- Condition on every slot except one. -/
theorem independentExpectation_splitAt [DecidableEq ι] (i : ι)
    (w : ∀ i, X i → ℝ) (f : (∀ i, X i) → ℝ) :
    independentExpectation w f =
      independentExpectation (fun j : {j // j ≠ i} => w j)
        (fun z => ∑ y, w i y * f ((Equiv.piSplitAt i X).symm (y,z))) := by
  let e := Equiv.piSplitAt i X
  unfold independentExpectation
  calc
    _ = ∑ v : X i × (∀ j : {j // j ≠ i}, X j),
        (w i v.1 * independentWeight (fun j : {j // j ≠ i} => w j) v.2) *
          f (e.symm v) := by
      apply Finset.sum_equiv e (by simp)
      intro x hx
      simp only [Equiv.symm_apply_apply]
      unfold independentWeight
      have hp : (∏ j : {j // j ≠ i}, w j (x j)) =
          ∏ j ∈ (Finset.univ : Finset ι).erase i, w j (x j) := by
        exact (Finset.prod_subtype (p := fun j => j ≠ i) (Finset.univ.erase i)
          (by intro j; simp) (fun j => w j (x j))).symm
      change _ = (w i (x i) * (∏ j : {j // j ≠ i}, w j (x j))) * _
      rw [hp]
      have he := Finset.mul_prod_erase (Finset.univ : Finset ι) (fun j => w j (x j))
        (Finset.mem_univ i)
      exact congrArg (fun t => t * f x) he.symm
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr (by ext z; simp) ?_
      intro z hz
      refine Finset.sum_congr (by ext y; simp) ?_
      intro y hy
      ring


/-- Resampling one slot from its own law does not change expectations. -/
theorem independentExpectation_resample [DecidableEq ι] (i : ι)
    (w : ∀ i, X i → ℝ) (hn : ∑ x, w i x = 1)
    (f : (∀ i, X i) → ℝ) :
    independentExpectation w (fun x => ∑ y, w i y * f (Function.update x i y)) =
      independentExpectation w f := by
  let e := Equiv.piSplitAt i X
  rw [independentExpectation_splitAt i, independentExpectation_splitAt i w f]
  unfold independentExpectation
  refine Finset.sum_congr (by ext z; simp) ?_
  intro z hz
  congr 1
  have he (r y : X i) : Function.update (e.symm (r,z)) i y = e.symm (y,z) := by
    apply e.injective
    simp only [Equiv.apply_symm_apply]
    apply Prod.ext
    · simp [e, Equiv.piSplitAt]
    · funext j
      simp [e, Equiv.piSplitAt, j.property, Function.update_of_ne]
  change (∑ y, w i y * ∑ y', w i y' * f (Function.update (e.symm (y,z)) i y')) =
    ∑ y, w i y * f (e.symm (y,z))
  simp only [he]
  rw [← Finset.sum_mul, hn, one_mul]


end BoringMilliken.Density
