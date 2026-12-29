import BoringMilliken.DensityForestGridLaw

/-! # Positive probability gives a supported good grid -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

/-- A positive finite weighted event has an actual outcome in its support. -/
theorem independentProbability_pos_exists {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (w : ∀ i, X i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (E : (∀ i, X i) → Prop)
    (h : 0 < independentProbability w E) :
    ∃ x, E x ∧ ∀ i, 0 < w i (x i) := by
  classical
  by_contra! hnone
  have hz (x : ∀ i, X i) : independentWeight w x * (if E x then 1 else 0) = 0 := by
    by_cases he : E x
    · obtain ⟨i,hi⟩ := hnone x he
      have hzero : w i (x i) = 0 := le_antisymm hi (hw i (x i))
      have hp : independentWeight w x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      simp [hp]
    · simp [he]
  have hzero : independentProbability w E = 0 := by
    unfold independentProbability independentExpectation
    simp only [hz, Finset.sum_const_zero]
  linarith

/-- Positivity of a good-grid event gives a grid of positive-weight
entries, rather than only an arbitrary member of the event. -/
theorem gridProbability_pos_exists_supported {ι : Type*} [Fintype ι]
    {J X : ι → Type*} [∀ i, Fintype (J i)] [∀ i, Fintype (X i)]
    (v : ∀ i, J i → X i → ℝ) (hv : ∀ i a y, 0 ≤ v i a y)
    (D : (∀ i, X i) → Prop) (h : 0 < gridProbability v D) :
    ∃ r : ∀ i, J i → X i, gridGood D r ∧ ∀ i a, 0 < v i a (r i a) := by
  classical
  obtain ⟨r, hr, hp⟩ := independentProbability_pos_exists
    (fun i => independentWeight (v i))
    (fun i => independentWeight_nonneg (v i) (hv i)) (gridGood D) h
  refine ⟨r,hr,?_⟩
  intro i a
  by_contra! hn
  have hz : v i a (r i a) = 0 := le_antisymm hn (hv i a _)
  have he : independentWeight (v i) (r i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a) hz
  linarith [hp i]

/-- Every positive extension-map probability on an actual forest supplies
one continuation of each immediate successor, all of whose readouts
belong to the dense level. In particular this is a genuine strong
height-two grid, not a set of arbitrary nodes from the terminal level. -/
theorem forestExtensionProbability_pos_exists {d : ℕ} (T : Forest d)
    {j n : ℕ} (h : j+1 ≤ n) (x : T.ProductLevel j) (D : Finset (T.ProductLevel n))
    (hpos : 0 < forestExtensionProbability T h x D) :
    ∃ r : ∀ i, ForestChild T j x i → NodeLevel (T i) n,
      (∀ i a, (a.val).val ≤ (r i a).val) ∧
      ∀ a : ∀ i, ForestChild T j x i, (fun i => r i (a i)) ∈ D := by
  classical
  let v (i : Fin d) (a : ForestChild T j x i) (y : NodeLevel (T i) n) :=
    coneWeight (treeParent (T i)) (fun _ => 1) h a.val y
  have hv : ∀ i a y, 0 ≤ v i a y := fun i a y =>
    coneWeight_nonneg (treeParent (T i)) (treeParent_surjective (T i)) (fun _ => 1)
      (by intro; norm_num) h a.val y
  obtain ⟨r,hgood,hsupp⟩ := gridProbability_pos_exists_supported v hv (fun y => y ∈ D) hpos
  refine ⟨r,?_,hgood⟩
  intro i a
  apply (tree_ancestor_iff (T i) h a.val (r i a)).1
  by_contra he
  have hzero : v i a (r i a) = 0 := by simp [v, coneWeight, he]
  linarith [hsupp i a]

end BoringMilliken.Density
