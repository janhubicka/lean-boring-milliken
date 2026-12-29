import BoringMilliken.DensityForestAmplification
import BoringMilliken.DensityDependentExtraction
import BoringMilliken.DensityGridWitness

/-! # Dense root selection on infinite level sets and finite strong grids -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

/-- The infinite dense-extensions lemma on actual ambient forests. -/
theorem forest_infinite_dense_extensions {d : ℕ} (T : Forest d) (b : Fin d → ℕ)
    (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound T b)
    (L : Set ℕ) (hL : L.Infinite) (D : ∀ n, Finset (T.ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hδ : ∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n)) :
    ∃ j ∈ L, ∃ x ∈ D j,
      {n | n ∈ L ∧ (ε / 2)^(∏ i, b i) / 4 ≤ forestLaterExtension T D ⟨j,x⟩ n}.Infinite := by
  classical
  refine infinite_extensions_of_dense_average L hL D (forestLaterExtension T D)
    (by positivity) (gridGamma_pos b hb)
    (fun j x n hn => forestLaterExtension_zero T D ⟨j,x⟩ hn) ?_
  intro s hs hne
  exact forest_dense_extension_average T b hb hbranch s (s.sup id)
    (fun j hj => Finset.le_sup (f := id) hj) hne D hε hε'
    (fun n hn => hδ n (hs hn))

/-- The quantitative finite height-two conclusion, expressed as one
supported good continuation of every immediate successor of the root.
The hypothesis is the exact numerical budget needed by the root average. -/
theorem forest_dense_two_level_grid {d : ℕ} (T : Forest d) (b : Fin d → ℕ)
    (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound T b)
    (L : Finset ℕ) (hL : L.Nonempty) (D : ∀ n, Finset (T.ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hδ : ∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n))
    (hbudget : 3 / (2 * gridGamma b * (L.card : ℝ)) < (ε / 2)^(∏ i, b i)) :
    ∃ j ∈ L, ∃ x ∈ D j, ∃ n ∈ L, j < n ∧
      ∃ r : ∀ i, ForestChild T j x i → NodeLevel (T i) n,
        (∀ i a, (a.val).val ≤ (r i a).val) ∧
        ∀ a : ∀ i, ForestChild T j x i, (fun i => r i (a i)) ∈ D n := by
  classical
  obtain ⟨j,hj,x,hx,havg⟩ := forest_dense_extension_average T b hb hbranch L (L.sup id)
    (fun j hj => Finset.le_sup (f := id) hj) hL D hε hε' hδ
  have hs : 0 < ∑ n ∈ L, forestLaterExtension T D ⟨j,x⟩ n := by
    have hc : 0 < (L.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hL)
    have hh := (le_div_iff₀ hc).mp havg
    exact (mul_pos (sub_pos.mpr hbudget) hc).trans_le hh
  have he : ∃ n ∈ L, 0 < forestLaterExtension T D ⟨j,x⟩ n := by
    by_contra! hnone
    exact (not_le_of_gt hs) (Finset.sum_nonpos hnone)
  obtain ⟨n,hn,hp⟩ := he
  have hjn : j < n := by
    by_contra! hjn
    rw [forestLaterExtension_zero T D ⟨j,x⟩ hjn] at hp
    exact (lt_irrefl 0) hp
  have hp' : 0 < forestExtensionProbability T hjn x (D n) := by
    simpa [forestLaterExtension, hjn] using hp
  obtain ⟨r,hr,hgood⟩ := forestExtensionProbability_pos_exists T hjn x (D n) hp'
  exact ⟨j,hj,x,hx,n,hn,hjn,r,hr,hgood⟩

/-- The finite multiplicity conclusion underlying strong correlation:
at least an `η` fraction of the levels have simultaneous extension
probability at least `η = (ε/2)^M/4`, at the manuscript's budget. -/
theorem forest_many_dense_extensions {d : ℕ} (T : Forest d) (b : Fin d → ℕ)
    (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound T b)
    (L : Finset ℕ) (hL : L.Nonempty) (D : ∀ n, Finset (T.ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hδ : ∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n))
    (hbudget : 1 / (gridGamma b * ((ε / 2)^(∏ i, b i) / 4)) ≤ (L.card : ℝ)) :
    ∃ j ∈ L, ∃ x ∈ D j,
      ((ε / 2)^(∏ i, b i) / 4) * (L.card : ℝ) ≤
        ((L.filter (fun n => (ε / 2)^(∏ i, b i) / 4 ≤
          forestLaterExtension T D ⟨j,x⟩ n)).card : ℝ) := by
  classical
  let α := (ε / 2)^(∏ i, b i)
  let η := α / 4
  have hα : 0 < α := by dsimp [α]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hγ := gridGamma_pos b hb
  have hc : 0 < (L.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hL)
  obtain ⟨j,hj,x,hx,havg⟩ := forest_dense_extension_average T b hb hbranch L (L.sup id)
    (fun j hj => Finset.le_sup (f := id) hj) hL D hε hε' hδ
  refine ⟨j,hj,x,hx,?_⟩
  have h1 : 1 ≤ (L.card : ℝ) * (gridGamma b * η) :=
    (div_le_iff₀ (mul_pos hγ hη)).mp hbudget
  have herror : 3 / (2 * gridGamma b * (L.card : ℝ)) ≤ 3 * η / 2 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have ha : 2 * η ≤ α - 3 / (2 * gridGamma b * (L.card : ℝ)) := by
    dsimp [η] at *
    linarith
  have hsum : 2 * η * (L.card : ℝ) ≤ ∑ n ∈ L, forestLaterExtension T D ⟨j,x⟩ n :=
    (mul_le_mul_of_nonneg_right ha hc.le).trans ((le_div_iff₀ hc).mp havg)
  exact many_large_of_average L (forestLaterExtension T D ⟨j,x⟩)
    (fun n _ => (forestLaterExtension_bounds T D ⟨j,x⟩ n).2) hsum

end BoringMilliken.Density
