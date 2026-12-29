import BoringMilliken.DensityGridMixture

/-! # The mixed-grid inequality without unproved probability hypotheses -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι] {B X : ι → Type*}
variable [∀ i, Fintype (B i)] [∀ i, Fintype (X i)] [∀ i, Nonempty (B i)]

/-- The probability fraction uniformly guaranteed by the branching bounds. -/
noncomputable def gridGamma (b : ι → ℕ) : ℝ :=
  ∏ i, ((b i).factorial : ℝ) / (b i : ℝ)^(b i)

theorem gridGamma_pos (b : ι → ℕ) (hb : ∀ i, 0 < b i) : 0 < gridGamma b := by
  unfold gridGamma
  exact Finset.prod_pos (fun i _ => div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (pow_pos (Nat.cast_pos.mpr (hb i)) _))

theorem gridGamma_le_one (b : ι → ℕ) (hb : ∀ i, 0 < b i) : gridGamma b ≤ 1 := by
  unfold gridGamma
  rw [← Finset.prod_const_one (s := (Finset.univ : Finset ι))]
  -- compare each fraction to the one-element list's fraction
  exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => by
    simpa using factorial_fraction_antitone (k := 1) (by decide) (hb i))

/-- The uniform average written as a sum of uniformly weighted terms. -/
theorem sum_uniform_weight {A : Type*} [Fintype A] (f : A → ℝ) :
    (∑ a, (1 / (Fintype.card A : ℝ)) * f a) = uniformAverage f := by
  unfold uniformAverage
  rw [← Finset.mul_sum]
  ring

section Generic

variable {J : ι → Type*} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]

set_option maxHeartbeats 600000 in
/-- Mixed-grid drift for arbitrary nonempty finite row lengths, with
a given lower bound on the mass of surjective prescriptions and on the
mixed potential. All conditional and unconditional averages are proved. -/
theorem gridProbability_mixture_drift (v : ∀ i, B i → X i → ℝ)
    (hv : ∀ i k x, 0 ≤ v i k x) (hn : ∀ i k, ∑ x, v i k x = 1)
    (D : (∀ i, X i) → Prop) (P γ : ℝ) (hγ : 0 ≤ γ)
    (hmass : γ ≤ (Fintype.card (OntoPrescription J B) : ℝ) /
      (Fintype.card (∀ i, J i → B i) : ℝ))
    (hP : P ≤ gridProbability (fun i (_ : J i) x => uniformAverage (fun a => v i a x)) D) :
    let Q := gridProbability (fun i (_ : J i) x => uniformAverage (fun a => v i a x)) D
    let Qnext := uniformAverage (fun a : ∀ i, B i =>
      gridProbability (fun i (_ : J i) => v i (a i)) D)
    let H := gridProbability v D
    0 ≤ Qnext - Q ∧ γ * (P - H) ≤ Qnext - Q := by
  classical
  dsimp only
  let S := (Finset.univ : Finset (∀ i, J i → B i))
  let F := S.filter (fun s => ∀ i, Function.Surjective (s i))
  let W := fun (_ : ∀ i, J i → B i) => 1 / (Fintype.card (∀ i, J i → B i) : ℝ)
  let q := fun s : ∀ i, J i → B i => gridProbability (fun i j => v i (s i j)) D
  let g := fun a : ∀ i, B i => gridProbability (fun i (_ : J i) => v i (a i)) D
  let R := fun s : ∀ i, J i → B i => uniformAverage (fun l : ∀ i, J i => g (fun i => s i (l i)))
  let Q := gridProbability (fun i (_ : J i) x => uniformAverage (fun a => v i a x)) D
  let Qnext := uniformAverage g
  let H := gridProbability v D
  change 0 ≤ Qnext - Q ∧ γ * (P - H) ≤ Qnext - Q
  have hcard : F.card = Fintype.card (OntoPrescription J B) := by
    symm
    exact Fintype.card_of_subtype _ (by intro s; simp [F, S])
  have hQavg : uniformAverage q = Q := (gridProbability_uniform_mixture v D).symm
  have hRavg : uniformAverage R = Qnext := by
    unfold R
    rw [uniformAverage_comm]
    simp only [uniformAverage_prescription_readout]
    exact uniformAverage_const Qnext
  have hRonto : (∑ s ∈ F, R s) = (F.card : ℝ) * Qnext := by
    rw [Finset.sum_subtype (p := fun s : ∀ i, J i → B i => ∀ i, Function.Surjective (s i)) F
      (by intro s; simp [F,S]) R, hcard]
    unfold R
    rw [sum_uniformAverage]
    have hsum (l : ∀ i, J i) :
        (∑ s : OntoPrescription J B, g (fun i => s.val i (l i))) =
          (Fintype.card (OntoPrescription J B) : ℝ) * Qnext :=
      onto_prescription_readout_sum l g
    simp only [hsum]
    exact uniformAverage_const _
  refine mixed_grid_drift S F W q R Q Qnext P H γ (Finset.filter_subset _ _)
    (fun s _ => by dsimp [W]; positivity) ?_ ?_ ?_ hγ ?_ ?_ ?_ hP
  · intro s hs
    have hh := gridProbability_mixed_le (fun i j => v i (s i j))
      (fun i j x => hv i (s i j) x) D
    rw [independentExpectation_uniform] at hh
    exact hh
  · exact (sum_uniform_weight q).trans hQavg
  · exact (sum_uniform_weight R).trans hRavg
  · dsimp [W]
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    simpa only [one_div, div_eq_mul_inv, one_mul] using hmass
  · dsimp [W]
    rw [← Finset.mul_sum, hRonto, Finset.sum_const, nsmul_eq_mul]
    ring
  · intro s hs
    exact gridProbability_surjective s (by simpa [F,S] using hs) v hv hn D

end Generic

end BoringMilliken.Density
