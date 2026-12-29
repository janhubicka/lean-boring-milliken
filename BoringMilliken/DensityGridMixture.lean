import BoringMilliken.DensityGridCompare
import BoringMilliken.DensityGridRestrict
import BoringMilliken.DensityGridJensen
import BoringMilliken.DensityPrescriptionCount

/-! # Mixed-grid drift for actual independent finite mixtures

All prescription averages are computed here, including the conditional
average over the surjective prescriptions. -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

/-- Uniform average over a finite type. -/
noncomputable def uniformAverage {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card A : ℝ)

/-- Exchange a finite sum and a uniform average. -/
theorem sum_uniformAverage {A C : Type*} [Fintype A] [Fintype C]
    (f : A → C → ℝ) :
    (∑ a, uniformAverage (f a)) = uniformAverage (fun c => ∑ a, f a c) := by
  unfold uniformAverage
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Exchange two independent uniform averages. -/
theorem uniformAverage_comm {A C : Type*} [Fintype A] [Fintype C]
    (f : A → C → ℝ) :
    uniformAverage (fun a => uniformAverage (f a)) =
      uniformAverage (fun c => uniformAverage (fun a => f a c)) := by
  unfold uniformAverage
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

theorem uniformAverage_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    uniformAverage (fun _ : A => c) = c := by
  unfold uniformAverage
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card A ≠ 0)]

variable {ι : Type*} [Fintype ι] {B J X : ι → Type*}
variable [∀ i, Fintype (B i)] [∀ i, Fintype (J i)] [∀ i, Fintype (X i)]

/-- Uniform independent coordinate choices give the uniform joint law. -/
theorem independentWeight_uniform (x : ∀ i, B i) :
    independentWeight (uniformPosition B) x = 1 / (Fintype.card (∀ i, B i) : ℝ) := by
  classical
  unfold independentWeight uniformPosition
  rw [Fintype.card_pi]
  push_cast
  rw [Finset.prod_div_distrib, Finset.prod_const_one]

theorem independentExpectation_uniform (f : (∀ i, B i) → ℝ) :
    independentExpectation (uniformPosition B) f = uniformAverage f := by
  unfold independentExpectation uniformAverage
  simp only [independentWeight_uniform, ← Finset.mul_sum]
  ring

/-- Two layers of independent mixtures: one for each array entry and
one for the independent rows. -/
theorem gridProbability_mixture (u : ∀ i, B i → ℝ) (v : ∀ i, B i → X i → ℝ)
    (D : (∀ i, X i) → Prop) :
    gridProbability (fun i (_ : J i) x => ∑ a, u i a * v i a x) D =
      independentExpectation (fun i => independentWeight (fun (_ : J i) => u i))
        (fun s => gridProbability (fun i j => v i (s i j)) D) := by
  classical
  unfold gridProbability
  have he (i : ι) (r : J i → X i) :
      independentWeight (fun (_ : J i) x => ∑ a, u i a * v i a x) r =
      ∑ s : J i → B i, independentWeight (fun _ => u i) s *
        independentWeight (fun j => v i (s j)) r := by
    unfold independentWeight
    rw [Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib]
  rw [show (fun i => independentWeight (fun (_ : J i) x => ∑ a, u i a * v i a x)) =
      (fun i r => ∑ s : J i → B i, independentWeight (fun _ => u i) s *
        independentWeight (fun j => v i (s j)) r) by
        funext i r; exact he i r]
  exact independent_mixture_probability
    (fun i => independentWeight (fun (_ : J i) => u i))
    (fun i (s : J i → B i) => independentWeight (fun j => v i (s j))) (gridGood D)

/-- The probability of a good grid drawn from the uniform mixtures is
the uniform average over the full prescription set. -/
theorem gridProbability_uniform_mixture (v : ∀ i, B i → X i → ℝ)
    (D : (∀ i, X i) → Prop) :
    gridProbability (fun i (_ : J i) x => uniformAverage (fun a => v i a x)) D =
      uniformAverage (fun s : ∀ i, J i → B i => gridProbability (fun i j => v i (s i j)) D) := by
  have he (i : ι) (x : X i) :
      uniformAverage (fun a => v i a x) = ∑ a, uniformPosition B i a * v i a x := by
    unfold uniformAverage uniformPosition
    rw [← Finset.mul_sum]
    ring
  rw [show (fun i (_ : J i) x => uniformAverage (fun a => v i a x)) =
      (fun i (_ : J i) x => ∑ a, uniformPosition B i a * v i a x) by
        funext i j x; exact he i x]
  rw [gridProbability_mixture]
  have hw (i : ι) : (fun s : J i → B i => independentWeight
      (fun (_ : J i) => uniformPosition B i) s) =
      uniformPosition (fun i => J i → B i) i := by
    funext s
    change independentWeight (uniformPosition (fun _ : J i => B i)) s = _
    exact independentWeight_uniform s
  rw [show (fun i => independentWeight (fun (_ : J i) => uniformPosition B i)) =
        uniformPosition (fun i => J i → B i) by funext i; exact hw i]
  exact independentExpectation_uniform _

/-- A fixed readout of an unrestricted uniform prescription is uniform. -/
theorem uniformAverage_prescription_readout [∀ i, Nonempty (B i)]
    (l : ∀ i, J i) (f : (∀ i, B i) → ℝ) :
    uniformAverage (fun s : ∀ i, J i → B i => f (fun i => s i (l i))) =
      uniformAverage f := by
  rw [← independentExpectation_uniform, ← independentExpectation_uniform]
  have hw (i : ι) : uniformPosition (fun i => J i → B i) i =
      independentWeight (fun (_ : J i) => uniformPosition B i) := by
    funext s
    exact (independentWeight_uniform s).symm
  rw [show uniformPosition (fun i => J i → B i) =
      (fun i => independentWeight (fun (_ : J i) => uniformPosition B i)) by
        funext i; exact hw i]
  exact independent_row_readout _ (fun i _ => uniformPosition_total i) l f

/-- A fixed readout of the surjective prescriptions has the same uniform
marginal, in unnormalized sum form. -/
theorem onto_prescription_readout_sum [∀ i, Nonempty (B i)]
    (l : ∀ i, J i) (f : (∀ i, B i) → ℝ) :
    (∑ s : OntoPrescription J B, f (prescriptionRead l s)) =
      (Fintype.card (OntoPrescription J B) : ℝ) * uniformAverage f := by
  classical
  have h := prescription_uniform_average l f (fun i => Classical.choice inferInstance)
  have hc : (0 : ℝ) < Fintype.card (∀ i, B i) := Nat.cast_pos.mpr Fintype.card_pos
  unfold uniformAverage
  rw [← mul_div_assoc]
  apply (eq_div_iff hc.ne').2
  linarith

end BoringMilliken.Density
