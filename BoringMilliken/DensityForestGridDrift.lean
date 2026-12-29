import BoringMilliken.DensityForestGridLaw
import BoringMilliken.DensityBoundedGridDrift

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Both local drift inequalities with no abstract probability hypotheses. -/
theorem forestGridProbability_drift {d : ℕ} (T : Forest d) (b : Fin d → ℕ)
    {j n : ℕ} (h : j+1 ≤ n) (x : T.ProductLevel j)
    (hkb : ∀ i, (children (treeParent (T i)) j (x i)).card ≤ b i)
    (D : Finset (T.ProductLevel n)) :
    let Q := forestGridProbability T b (Nat.le_of_succ_le h) x D
    let Qnext := childAverage (productParent T) j (fun y => forestGridProbability T b h y D) x
    let P := coneProbability (productParent T) (fun _ => 1) (Nat.le_of_succ_le h) x D ^ (∏ i, b i)
    let H := forestExtensionProbability T h x D
    0 ≤ Qnext - Q ∧ gridGamma b * (P - H) ≤ Qnext - Q := by
  classical
  dsimp only
  rw [forest_childAverage_eq_uniform, forest_coneProbability_eq_independent T]
  unfold forestGridProbability forestExtensionProbability
  let v (i : Fin d) (a : ForestChild T j x i) (y : NodeLevel (T i) n) :=
    coneWeight (treeParent (T i)) (fun _ => 1) h a.val y
  have hv : ∀ i a y, 0 ≤ v i a y := fun i a y =>
    coneWeight_nonneg (treeParent (T i)) (treeParent_surjective (T i)) (fun _ => 1)
      (by intro; norm_num) h a.val y
  have hn : ∀ i a, ∑ y, v i a y = 1 := fun i a =>
    coneWeight_total (treeParent (T i)) (treeParent_surjective (T i)) (fun _ => 1)
      (by intro; norm_num) h a.val
  have hc : ∀ i, Fintype.card (ForestChild T j x i) ≤ b i := fun i => by
    rw [forestChild_card]; exact hkb i
  have hm : (fun i : Fin d => coneWeight (treeParent (T i)) (fun _ => 1)
      (Nat.le_of_succ_le h) (x i)) = uniformMixture v := by
    funext i y
    exact forestConeWeight_uniform_mixture T h x i y
  have hQ : gridProbability (fun i (_ : Fin (b i)) =>
      coneWeight (treeParent (T i)) (fun _ => 1) (Nat.le_of_succ_le h) (x i))
      (fun y => y ∈ D) =
      gridProbability (fun i (_ : Fin (b i)) => uniformMixture v i) (fun y => y ∈ D) :=
    congrArg (fun w : ∀ i : Fin d, NodeLevel (T i) n → ℝ =>
      gridProbability (fun i (_ : Fin (b i)) => w i) (fun y => y ∈ D)) hm
  rw [hQ, hm]
  have hh := @uniform_mixed_grid_drift (Fin d) (Fin.fintype d)
    (fun i => ForestChild T j x i) (fun i => NodeLevel (T i) n)
    (forestChildFintype T j x) (fun i => nodeLevelFintype (T i) n)
    (forestChildNonempty T j x) b hc v hv hn (fun y => y ∈ D)
  have he : @Pi.instFintype (Fin d) (ForestChild T j x)
      (instDecidableEqFin d) (Fin.fintype d) (forestChildFintype T j x) =
      @Pi.instFintype (Fin d) (ForestChild T j x)
      (fun a b => Classical.propDecidable (a = b)) (Fin.fintype d) (forestChildFintype T j x) :=
    Subsingleton.elim _ _
  rw [he]
  simpa only [v] using hh

end BoringMilliken.Density
