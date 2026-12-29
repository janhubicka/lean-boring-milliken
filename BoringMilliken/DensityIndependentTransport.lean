import BoringMilliken.DensityGridRestrict
import Mathlib.Data.Fintype.BigOperators

/-! # Independent laws under changes of coordinates and supported embeddings -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

/-- An injective change of a finite sample space preserves the law if
the target law is zero away from the image. -/
theorem independentProbability_supported_map {ι : Type*} [Fintype ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (v : ∀ i, X i → ℝ) (w : ∀ i, Y i → ℝ)
    (g : ∀ i, X i ↪ Y i)
    (hw : ∀ i x, w i (g i x) = v i x)
    (hz : ∀ i y, y ∉ Set.range (g i) → w i y = 0)
    (D : (∀ i, Y i) → Prop) :
    independentProbability v (fun x => D (fun i => g i (x i))) =
      independentProbability w D := by
  classical
  unfold independentProbability
  rw [independentExpectation_map v (fun i => g i) (fun y => if D y then (1 : ℝ) else 0)]
  have he : (fun i y => ∑ x, v i x * (if g i x = y then 1 else 0)) = w := by
    funext i y
    by_cases h : y ∈ Set.range (g i)
    · obtain ⟨x,rfl⟩ := h
      rw [hw]
      simp only [(g i).injective.eq_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    · rw [hz i y h]
      have hh : ∀ x : X i, g i x ≠ y := fun x hx => h ⟨x,hx⟩
      simp only [hh, ite_false, mul_zero, Finset.sum_const_zero]
  rw [he]

/-- Reindex independent slots by a genuine equivalence. -/
theorem independentProbability_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (e : κ ≃ ι) (w : ∀ i, X i → ℝ) (D : (∀ i, X i) → Prop) :
    independentProbability (fun k => w (e k)) (fun x => D (Equiv.piCongrLeft X e x)) =
      independentProbability w D := by
  classical
  unfold independentProbability independentExpectation
  apply Fintype.sum_equiv (Equiv.piCongrLeft X e)
  intro x
  congr 1
  unfold independentWeight
  exact Fintype.prod_equiv e _ _ (by intro k; rw [Equiv.piCongrLeft_apply_apply])

/-- Flatten the independent entries of a rectangular array to one
independent coordinate for every row-position pair. -/
theorem gridProbability_sigma {ι : Type*} [Fintype ι]
    {J X : ι → Type*} [∀ i, Fintype (J i)] [∀ i, Fintype (X i)]
    (w : ∀ i, J i → X i → ℝ) (D : (∀ i, X i) → Prop) :
    gridProbability w D =
      independentProbability (fun a : Σ i, J i => w a.1 a.2)
        (fun r => gridGood D (Equiv.piCurry (fun i (_ : J i) => X i) r)) := by
  classical
  letI : DecidableEq (Σ i, J i) := fun a b => Classical.propDecidable (a = b)
  unfold gridProbability independentProbability independentExpectation
  apply Fintype.sum_equiv (Equiv.piCurry (fun i (_ : J i) => X i)).symm
  intro r
  simp only [Equiv.apply_symm_apply]
  congr 1
  unfold independentWeight
  rw [Fintype.prod_sigma]
  rfl

end BoringMilliken.Density
