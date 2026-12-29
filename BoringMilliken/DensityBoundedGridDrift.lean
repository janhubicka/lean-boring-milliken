import BoringMilliken.DensityUniformGridDrift
import Mathlib.SetTheory.Cardinal.Finite

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι] {B X : ι → Type*}
variable [∀ i, Fintype (B i)] [∀ i, Fintype (X i)] [∀ i, Nonempty (B i)]

section
variable {J : ι → Type*} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]

/-- Use instance-independent cardinalities for prescription mass, avoiding
a comparison of different decidable equality instances. -/
theorem gridProbability_mixture_drift_natCard (v : ∀ i, B i → X i → ℝ)
    (hv : ∀ i k x, 0 ≤ v i k x) (hn : ∀ i k, ∑ x, v i k x = 1)
    (D : (∀ i, X i) → Prop) (P γ : ℝ) (hγ : 0 ≤ γ)
    (hmass : γ ≤ (Nat.card (OntoPrescription J B) : ℝ) /
      (Nat.card (∀ i, J i → B i) : ℝ))
    (hP : P ≤ gridProbability (fun i (_ : J i) x => uniformAverage (fun a => v i a x)) D) :
    let Q := gridProbability (fun i (_ : J i) x => uniformAverage (fun a => v i a x)) D
    let Qnext := uniformAverage (fun a : ∀ i, B i =>
      gridProbability (fun i (_ : J i) => v i (a i)) D)
    let H := gridProbability v D
    0 ≤ Qnext - Q ∧ γ * (P - H) ≤ Qnext - Q := by
  classical
  exact gridProbability_mixture_drift (J := J) v hv hn D P γ hγ
    (by simpa only [Nat.card_eq_fintype_card] using hmass) hP

end

set_option maxHeartbeats 350000 in
set_option maxRecDepth 4096 in
/-- All estimates assembled for integer branching bounds. -/
theorem uniform_mixed_grid_drift (b : ι → ℕ)
    (hkb : ∀ i, Fintype.card (B i) ≤ b i)
    (v : ∀ i, B i → X i → ℝ) (hv : ∀ i k x, 0 ≤ v i k x)
    (hn : ∀ i k, ∑ x, v i k x = 1) (D : (∀ i, X i) → Prop) :
    let w := uniformMixture v
    let Q := gridProbability (fun i (_ : Fin (b i)) => w i) D
    let Qnext := uniformAverage (fun a : ∀ i, B i =>
      gridProbability (fun i (_ : Fin (b i)) => v i (a i)) D)
    let H := gridProbability v D
    let P := independentProbability w D ^ (∏ i, b i)
    0 ≤ Qnext - Q ∧ gridGamma b * (P - H) ≤ Qnext - Q := by
  classical
  have hb (i : ι) : 0 < b i := (Fintype.card_pos (α := B i)).trans_le (hkb i)
  have hP := uniformMixture_grid_jensen b hb v hv hn D
  have hm : gridGamma b ≤
      (Nat.card (OntoPrescription (fun i => Fin (b i)) B) : ℝ) /
        (Nat.card (∀ i, Fin (b i) → B i) : ℝ) := by
    unfold gridGamma
    simpa only [Nat.card_eq_fintype_card] using
      (onto_prescription_fraction_lower B b (fun i => Fintype.card_pos (α := B i)) hkb)
  letI : ∀ i, Nonempty (Fin (b i)) := fun i => ⟨⟨0,hb i⟩⟩
  exact gridProbability_mixture_drift_natCard (J := fun i => Fin (b i)) v hv hn D (independentProbability (fun i x => uniformAverage (fun a => v i a x)) D ^ (∏ i, b i)) (gridGamma b)
    (gridGamma_pos b hb).le hm hP

end BoringMilliken.Density
