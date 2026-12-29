import BoringMilliken.DensityConeLaw
import BoringMilliken.DensityGridJensen

/-! # Independent rectangular grid probabilities in ambient forest cones -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

/-- The good-grid probability on the actual cone of the root tuple. -/
noncomputable def forestGridProbability {d : ℕ} (T : Forest d) (b : Fin d → ℕ)
    {j n : ℕ} (h : j ≤ n) (x : T.ProductLevel j) (D : Finset (T.ProductLevel n)) : ℝ :=
  gridProbability (fun i (_ : Fin (b i)) =>
    coneWeight (treeParent (T i)) (fun _ => 1) h (x i)) (fun y => y ∈ D)

/-- The manuscript's Jensen lower bound for the actual cone measure. -/
theorem forestGridProbability_jensen {d : ℕ} (T : Forest d) (b : Fin d → ℕ)
    (hb : ∀ i, 0 < b i) {j n : ℕ} (h : j ≤ n)
    (x : T.ProductLevel j) (D : Finset (T.ProductLevel n)) :
    coneProbability (productParent T) (fun _ => 1) h x D ^ (∏ i, b i) ≤
      forestGridProbability T b h x D := by
  rw [forest_coneProbability_eq_independent T h]
  unfold forestGridProbability
  simpa only [Fintype.card_fin] using
    gridProbability_jensen (fun i => (⟨0, hb i⟩ : Fin (b i)))
      (fun i => coneWeight (treeParent (T i)) (fun _ => 1) h (x i))
      (fun i y => coneWeight_nonneg _ (treeParent_surjective (T i)) _ (by intro; norm_num) h (x i) y)
      (fun i => coneWeight_total _ (treeParent_surjective (T i)) _ (by intro; norm_num) h (x i))
      (fun y => y ∈ D)

theorem forestGridProbability_bounds {d : ℕ} (T : Forest d) (b : Fin d → ℕ)
    {j n : ℕ} (h : j ≤ n)
    (x : T.ProductLevel j) (D : Finset (T.ProductLevel n)) :
    0 ≤ forestGridProbability T b h x D ∧ forestGridProbability T b h x D ≤ 1 := by
  unfold forestGridProbability
  exact gridProbability_bounds _
    (fun i _ y => coneWeight_nonneg _ (treeParent_surjective (T i)) _ (by intro; norm_num) h (x i) y)
    (fun i _ => coneWeight_total _ (treeParent_surjective (T i)) _ (by intro; norm_num) h (x i))
    _

/-- At the final level, every sampled entry is its root, and the good-grid
potential is the indicator of the dense event. -/
theorem forestGridProbability_terminal {d : ℕ} (T : Forest d) (b : Fin d → ℕ)
    (hb : ∀ i, 0 < b i) (n : ℕ) (x : T.ProductLevel n) (D : Finset (T.ProductLevel n)) :
    forestGridProbability T b (Nat.le_refl n) x D = if x ∈ D then 1 else 0 := by
  classical
  let r₀ (i : Fin d) (_ : Fin (b i)) := x i
  have hw (i : Fin d) (r : Fin (b i) → NodeLevel (T i) n) :
      independentWeight (fun (_ : Fin (b i)) =>
        coneWeight (treeParent (T i)) (fun _ => 1) (Nat.le_refl n) (x i)) r =
          if r = r₀ i then 1 else 0 := by
    unfold independentWeight
    simp only [coneWeight_self (treeParent (T i)) (treeParent_surjective (T i)) (fun _ => 1) (by intro; norm_num) n (x i)]
    by_cases he : r = r₀ i
    · simp [he, r₀]
    · have hh : ∃ k, r k ≠ x i := by
        by_contra! h
        exact he (funext h)
      obtain ⟨k, hk⟩ := hh
      simp only [ite_eq_right he]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  unfold forestGridProbability gridProbability independentProbability independentExpectation
  have hp (r : ∀ i : Fin d, Fin (b i) → NodeLevel (T i) n) :
      independentWeight (fun i => independentWeight (fun (_ : Fin (b i)) =>
        coneWeight (treeParent (T i)) (fun _ => 1) (Nat.le_refl n) (x i))) r =
          if r = r₀ then 1 else 0 := by
    unfold independentWeight
    change (∏ i, independentWeight (fun (_ : Fin (b i)) =>
        coneWeight (treeParent (T i)) (fun _ => 1) (Nat.le_refl n) (x i)) (r i)) = _
    simp only [hw]
    by_cases he : r = r₀
    · simp [he]
    · have hh : ∃ i, r i ≠ r₀ i := by
        by_contra! h
        exact he (funext h)
      obtain ⟨i, hi⟩ := hh
      simp only [ite_eq_right he]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp only [hp, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  have hg : gridGood (fun y => y ∈ D) r₀ ↔ x ∈ D := by
    constructor
    · intro h
      exact h (fun i => ⟨0, hb i⟩)
    · intro h l
      exact h
  by_cases h : x ∈ D <;> simp [hg, h]

end BoringMilliken.Density
