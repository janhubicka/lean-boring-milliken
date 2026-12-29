import BoringMilliken.DensityIndependentMap
import BoringMilliken.DensityGridWitness

/-! # Finite product conditioning for rectangular grids

After fixing supported choices on one block, the good-grid probability
is still at least its original average for some choice. Every readout
on the remaining block then has at least that density in its own
product of conditional laws.
-/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

/-- An outcome of positive weight attains at least the weighted mean. -/
theorem independentExpectation_supported_ge {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (w : ∀ i, X i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hn : ∀ i, ∑ x, w i x = 1)
    (f : (∀ i, X i) → ℝ) :
    ∃ x, 0 < independentWeight w x ∧ independentExpectation w f ≤ f x := by
  classical
  by_contra! h
  have ht := independentWeight_total w hn
  have hex : ∃ x, 0 < independentWeight w x := by
    by_contra! hnone
    have hh := Finset.sum_nonpos (s := Finset.univ) (fun x _ => hnone x)
    linarith
  obtain ⟨x,hx⟩ := hex
  have hh : (∑ y, independentWeight w y * f y) <
      ∑ y, independentWeight w y * independentExpectation w f := by
    apply Finset.sum_lt_sum
    · intro y _
      by_cases hy : 0 < independentWeight w y
      · exact mul_le_mul_of_nonneg_left (h y hy).le hy.le
      · have he : independentWeight w y = 0 :=
          le_antisymm (le_of_not_gt hy) (independentWeight_nonneg w hw y)
        simp [he]
    · exact ⟨x,Finset.mem_univ _,mul_lt_mul_of_pos_left (h x hx) hx⟩
  rw [← Finset.sum_mul,ht,one_mul] at hh
  exact lt_irrefl (independentExpectation w f) hh

section Grid
variable {ι : Type*} [Fintype ι] {J X : ι → Type*}
variable [∀ i, Fintype (J i)] [∀ i, Fintype (X i)]
variable (p : ι → Prop) [DecidablePred p]

/-- An individual readout of the retained block works when it works with
every readout of the fixed block. -/
def partialGridEvent (D : (∀ i, X i) → Prop)
    (z : ∀ i : {i // ¬ p i}, J i → X i) (t : ∀ i : {i // p i}, X i) : Prop :=
  ∀ l : ∀ i : {i // ¬ p i}, J i,
    D ((Equiv.piEquivPiSubtypeProd p X).symm (t,fun i => z i (l i)))

theorem gridGood_split_block (D : (∀ i, X i) → Prop)
    (z : ∀ i : {i // ¬p i}, J i → X i) (r : ∀ i : {i // p i}, J i → X i) :
    gridGood D ((Equiv.piEquivPiSubtypeProd p (fun i => J i → X i)).symm (r,z)) ↔
      gridGood (partialGridEvent p D z) r := by
  constructor
  · intro h l l'
    have hh := h ((Equiv.piEquivPiSubtypeProd p J).symm (l,l'))
    convert hh using 1
    funext i
    by_cases hi : p i <;> simp [Equiv.piEquivPiSubtypeProd,hi]
  · intro h l
    have hh := h (fun i => l i) (fun i => l i)
    convert hh using 1
    funext i
    by_cases hi : p i <;> simp [Equiv.piEquivPiSubtypeProd,hi]

/-- Split the grid probability by conditioning on the complementary block. -/
theorem gridProbability_condition_block (w : ∀ i, J i → X i → ℝ) (D : (∀ i, X i) → Prop) :
    gridProbability w D =
      independentExpectation (fun i : {i // ¬p i} => independentWeight (w i))
        (fun z => gridProbability (fun i : {i // p i} => w i) (partialGridEvent p D z)) := by
  unfold gridProbability independentProbability
  rw [independentExpectation_split p]
  unfold independentExpectation
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  change _ * (if gridGood D ((Equiv.piEquivPiSubtypeProd p (fun i => J i → X i)).symm (r,z)) then (1 : ℝ) else 0) = _
  rw [gridGood_split_block p D z r]

/-- Choose a supported array on the fixed block and simultaneously retain
the lower probability bound in every readout of the other block. -/
theorem gridCorrelation (w : ∀ i, J i → X i → ℝ)
    (hw : ∀ i j x, 0 ≤ w i j x) (hn : ∀ i j, ∑ x, w i j x = 1)
    (D : (∀ i, X i) → Prop) :
    ∃ z : ∀ i : {i // ¬p i}, J i → X i,
      (∀ (i : {i // ¬p i}) (a : J i), 0 < w i a (z i a)) ∧
      ∀ l : ∀ i : {i // p i}, J i,
        gridProbability w D ≤ independentProbability (fun i : {i // p i} => w i (l i))
          (partialGridEvent p D z) := by
  classical
  obtain ⟨z,hz,havg⟩ := independentExpectation_supported_ge
    (fun i : {i // ¬p i} => independentWeight (w i))
    (fun i => independentWeight_nonneg (w i) (hw i))
    (fun i => independentWeight_total (w i) (hn i))
    (fun z => gridProbability (fun i : {i // p i} => w i) (partialGridEvent p D z))
  rw [← gridProbability_condition_block p w D] at havg
  refine ⟨z,?_,?_⟩
  · intro i a
    by_contra! hzero
    have he : w i a (z i a) = 0 := le_antisymm hzero (hw i a _)
    have hrow : independentWeight (w i) (z i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) he
    have hprod : independentWeight (fun i : {i // ¬p i} => independentWeight (w i)) z = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hrow
    linarith
  · intro l
    refine havg.trans ?_
    have hh := independentProbability_mono (fun i : {i // p i} => independentWeight (w i))
      (fun i => independentWeight_nonneg (w i) (hw i))
      (E := gridGood (partialGridEvent p D z))
      (F := fun r => partialGridEvent p D z (fun i => r i (l i)))
      (fun r hr => hr l)
    unfold gridProbability
    refine hh.trans_eq ?_
    unfold independentProbability
    exact independent_row_readout (fun i : {i // p i} => w i) (fun i => hn i) l
      (fun t => if partialGridEvent p D z t then 1 else 0)

end Grid
end BoringMilliken.Density
