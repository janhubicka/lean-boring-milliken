import BoringMilliken.DensityConeGrid
import BoringMilliken.DensityUniformGridDrift
import BoringMilliken.DensityWalkDrift

/-! # The mixed-grid inequality in actual forest cones

The generic finite-mixture drift applies to the actual immediate-successor
sets and the normalized conditional continuation laws. -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

/-- The immediate successors of a coordinate of the root tuple. -/
abbrev ForestChild {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j) (i : Fin d) :=
  {y : NodeLevel (T i) (j+1) // treeParent (T i) j y = x i}

noncomputable instance forestChildFintype {d : ℕ} (T : Forest d) (j : ℕ)
    (x : T.ProductLevel j) (i : Fin d) : Fintype (ForestChild T j x i) :=
  Fintype.ofFinite _

instance forestChildNonempty {d : ℕ} (T : Forest d) (j : ℕ)
    (x : T.ProductLevel j) (i : Fin d) : Nonempty (ForestChild T j x i) := by
  obtain ⟨y,hy⟩ := treeParent_surjective (T i) j (x i)
  exact ⟨⟨y,hy⟩⟩

theorem forestChild_card {d : ℕ} (T : Forest d) (j : ℕ)
    (x : T.ProductLevel j) (i : Fin d) :
    Fintype.card (ForestChild T j x i) =
      (children (treeParent (T i)) j (x i)).card :=
  Fintype.card_of_subtype _ (by intro y; simp [children])

/-- The event comprising one independent continuation per actual child
of every coordinate; exactly the probability denoted H in the manuscript. -/
noncomputable def forestExtensionProbability {d : ℕ} (T : Forest d)
    {j n : ℕ} (h : j+1 ≤ n) (x : T.ProductLevel j) (D : Finset (T.ProductLevel n)) : ℝ :=
  gridProbability (fun i (a : ForestChild T j x i) =>
    coneWeight (treeParent (T i)) (fun _ => 1) h a.val) (fun y => y ∈ D)

set_option maxHeartbeats 600000 in
theorem forestExtensionProbability_bounds {d : ℕ} (T : Forest d)
    {j n : ℕ} (h : j+1 ≤ n) (x : T.ProductLevel j) (D : Finset (T.ProductLevel n)) :
    0 ≤ forestExtensionProbability T h x D ∧ forestExtensionProbability T h x D ≤ 1 := by
  unfold forestExtensionProbability
  let v (i : Fin d) (a : ForestChild T j x i) (y : NodeLevel (T i) n) :=
    coneWeight (treeParent (T i)) (fun _ => 1) h a.val y
  have hv : ∀ i a y, 0 ≤ v i a y := fun i a y =>
    coneWeight_nonneg (treeParent (T i)) (treeParent_surjective (T i)) (fun _ => 1)
      (by intro; norm_num) h a.val y
  have hn : ∀ i a, ∑ y, v i a y = 1 := fun i a =>
    coneWeight_total (treeParent (T i)) (treeParent_surjective (T i)) (fun _ => 1)
      (by intro; norm_num) h a.val
  exact gridProbability_bounds v hv hn (fun y => y ∈ D)

set_option maxHeartbeats 600000 in
/-- The child's conditional law has the exact uniform mixture on its
finite subtype of successors. -/
theorem forestConeWeight_uniform_mixture {d : ℕ} (T : Forest d)
    {j n : ℕ} (h : j+1 ≤ n) (x : T.ProductLevel j) (i : Fin d) (y : NodeLevel (T i) n) :
    coneWeight (treeParent (T i)) (fun _ => 1) (Nat.le_of_succ_le h) (x i) y =
      uniformAverage (fun a : ForestChild T j x i =>
        coneWeight (treeParent (T i)) (fun _ => 1) h a.val y) := by
  classical
  rw [coneWeight_child_mixture _ (treeParent_surjective (T i)) _ (by intro; norm_num) h]
  unfold uniformAverage
  rw [forestChild_card T j x i, ← Finset.mul_sum]
  rw [Finset.sum_subtype (p := fun a => treeParent (T i) j a = x i)
    _ (by intro a; simp [children]) (fun a => coneWeight (treeParent (T i)) (fun _ => 1) h a y)]
  ring

set_option maxHeartbeats 600000 in
/-- Averaging over coordinate children is exactly the product-walk
child average, via its actual cartesian-product fibre. -/
theorem forest_childAverage_eq_uniform {d : ℕ} (T : Forest d) (j : ℕ)
    (x : T.ProductLevel j) (f : T.ProductLevel (j+1) → ℝ) :
    childAverage (productParent T) j f x =
      uniformAverage (fun a : ∀ i, ForestChild T j x i => f (fun i => (a i).val)) := by
  classical
  let e := productChildEquiv T j x
  have hc : (children (productParent T) j x).card = Fintype.card (∀ i, ForestChild T j x i) := by
    rw [← Fintype.card_congr e]
    exact (Fintype.card_of_subtype _ (by intro a; simp [children])).symm
  unfold childAverage uniformAverage
  rw [hc]
  congr 1
  rw [Finset.sum_subtype (p := fun a => productParent T j a = x)
    _ (by intro a; simp [children]) f]
  exact Fintype.sum_equiv e _ _ (by intro a; rfl)

end BoringMilliken.Density
