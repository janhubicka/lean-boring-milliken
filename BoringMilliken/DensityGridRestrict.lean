import BoringMilliken.DensityGridLaw
import BoringMilliken.DensityIndependentMap

/-! # Restriction to selected positions in independent grids

A good grid remains good after selecting one slot for each prescribed
label. The selected positions are injective, so their laws are independent. -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι] {J K X : ι → Type*}
variable [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] [∀ i, Fintype (X i)]

/-- Restricting independent rows can only increase the chance of goodness. -/
theorem gridProbability_restrict (e : ∀ i, K i ↪ J i)
    (w : ∀ i, J i → X i → ℝ)
    (hw : ∀ i j x, 0 ≤ w i j x) (hn : ∀ i j, ∑ x, w i j x = 1)
    (D : (∀ i, X i) → Prop) :
    gridProbability w D ≤ gridProbability (fun i k => w i (e i k)) D := by
  unfold gridProbability
  calc
    _ ≤ independentProbability (fun i => independentWeight (w i))
        (fun r : ∀ i, J i → X i => gridGood D (fun i k => r i (e i k))) := by
      apply independentProbability_mono _ (fun i => independentWeight_nonneg _ (hw i))
      intro r hr l
      exact hr (fun i => e i (l i))
    _ = _ := by
      unfold independentProbability
      exact independent_row_restrict e w hn (fun r => if gridGood D r then 1 else 0)

/-- Each surjective prescription permits the choice of exactly one entry
for every label, with no bias in the law of the chosen entries. -/
theorem gridProbability_surjective (s : ∀ i, J i → K i)
    (hs : ∀ i, Function.Surjective (s i))
    (v : ∀ i, K i → X i → ℝ)
    (hv : ∀ i k x, 0 ≤ v i k x) (hn : ∀ i k, ∑ x, v i k x = 1)
    (D : (∀ i, X i) → Prop) :
    gridProbability (fun i j => v i (s i j)) D ≤ gridProbability v D := by
  classical
  let e (i : ι) : K i ↪ J i := ⟨fun k => Classical.choose (hs i k), by
    intro a b hab
    have ha := Classical.choose_spec (hs i a)
    have hb := Classical.choose_spec (hs i b)
    exact ha.symm.trans ((congrArg (s i) hab).trans hb)⟩
  have he (i : ι) (k : K i) : s i (e i k) = k := Classical.choose_spec (hs i k)
  simpa only [he] using gridProbability_restrict e (fun i j => v i (s i j))
    (fun i j => hv i (s i j)) (fun i j => hn i (s i j)) D

end BoringMilliken.Density
