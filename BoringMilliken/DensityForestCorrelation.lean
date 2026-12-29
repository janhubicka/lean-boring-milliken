import BoringMilliken.DensityBlockCorrelation
import BoringMilliken.DensityForestSelection

/-! # Strong correlation on actual bounded-branching forests -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

/-- At a later level, fix one supported continuation per immediate child of
each fixed coordinate. Every product of child cones in the retained block
has conditional density at least η in the event of tuples working against
all of the fixed choices. The predicate p specifies the retained block.
-/
def ForestCorrelationAt {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)
    (n : ℕ) (D : Finset (T.ProductLevel n)) (p : Fin d → Prop) [DecidablePred p]
    (η : ℝ) : Prop :=
  ∃ h : j < n, ∃ z : ∀ i : {i // ¬p i}, ForestChild T j x i → NodeLevel (T i) n,
    (∀ (i : {i // ¬p i}) (a : ForestChild T j x i), (a.val).val ≤ (z i a).val) ∧
    ∀ a : ∀ i : {i // p i}, ForestChild T j x i,
      η ≤ independentProbability
        (fun i : {i // p i} => coneWeight (treeParent (T i)) (fun _ => 1) h (a i).val)
        (partialGridEvent p (fun y => y ∈ D) z)

/-- The simultaneous-extension probability controls the conditional density
in every product of retained child cones, with one common fixed array. -/
theorem forestCorrelationAt_of_le {d : ℕ} (T : Forest d) (j : ℕ)
    (x : T.ProductLevel j) (n : ℕ) (D : ∀ m, Finset (T.ProductLevel m))
    (p : Fin d → Prop) [DecidablePred p] {η : ℝ} (hη : 0 < η)
    (hn : η ≤ forestLaterExtension T D ⟨j,x⟩ n) :
    ForestCorrelationAt T j x n (D n) p η := by
  classical
  have hjn : j < n := by
    by_contra! h
    rw [forestLaterExtension_zero T D ⟨j,x⟩ h] at hn
    linarith
  let w (i : Fin d) (a : ForestChild T j x i) :=
    coneWeight (treeParent (T i)) (fun _ => 1) hjn a.val
  have hw (i : Fin d) (a : ForestChild T j x i) (y : NodeLevel (T i) n) :
      0 ≤ w i a y :=
    coneWeight_nonneg (treeParent (T i)) (treeParent_surjective (T i))
      (fun _ => 1) (by intro; norm_num) hjn a.val y
  have htotal (i : Fin d) (a : ForestChild T j x i) : ∑ y, w i a y = 1 :=
    coneWeight_total (treeParent (T i)) (treeParent_surjective (T i))
      (fun _ => 1) (by simp) hjn a.val
  have hp : η ≤ gridProbability w (fun y => y ∈ D n) := by
    simpa [forestLaterExtension,hjn,forestExtensionProbability,w] using hn
  obtain ⟨z,hz,hgood⟩ := gridCorrelation p w hw htotal (fun y => y ∈ D n)
  refine ⟨hjn,z,?_,fun a => hp.trans (hgood a)⟩
  intro i a
  apply (tree_ancestor_iff (T i) hjn a.val (z i a)).1
  by_contra h
  have he : w i a (z i a) = 0 := by simp [w,coneWeight,h]
  linarith [hz i a]

/-- The density retained by the strong-correlation corollary. -/
noncomputable def correlationThreshold {d : ℕ} (b : Fin d → ℕ) (ε : ℝ) : ℝ :=
  (ε/2)^(∏ i, b i)/4

theorem correlationThreshold_pos {d : ℕ} (b : Fin d → ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < correlationThreshold b ε := by unfold correlationThreshold; positivity

/-- Finite strong correlation, with the exact level count and budget of
the manuscript. Both blocks may even be empty. -/
theorem forest_strong_correlation_finite {d : ℕ} (T : Forest d) (b : Fin d → ℕ)
    (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound T b)
    (L : Finset ℕ) (D : ∀ n, Finset (T.ProductLevel n))
    (p : Fin d → Prop) [DecidablePred p] {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n))
    (hbudget : 1 / (gridGamma b * correlationThreshold b ε) ≤ (L.card : ℝ)) :
    ∃ j ∈ L, ∃ x ∈ D j, ∃ K : Finset ℕ, K ⊆ L ∧
      correlationThreshold b ε * (L.card : ℝ) ≤ (K.card : ℝ) ∧
      ∀ n ∈ K, ForestCorrelationAt T j x n (D n) p (correlationThreshold b ε) := by
  classical
  have hη := correlationThreshold_pos b hε
  have hL : L.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    ((div_pos (by norm_num) (mul_pos (gridGamma_pos b hb) hη)).trans_le hbudget))
  obtain ⟨j,hj,x,hx,hcount⟩ := forest_many_dense_extensions T b hb hbranch L hL D
    hε hε' hden hbudget
  let K := L.filter (fun n => correlationThreshold b ε ≤ forestLaterExtension T D ⟨j,x⟩ n)
  refine ⟨j,hj,x,hx,K,Finset.filter_subset _ _,hcount,?_⟩
  intro n hn
  exact forestCorrelationAt_of_le T j x n D p hη (Finset.mem_filter.mp hn).2

/-- Infinite strong correlation on the same retained density threshold. -/
theorem forest_strong_correlation_infinite {d : ℕ} (T : Forest d) (b : Fin d → ℕ)
    (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound T b)
    (L : Set ℕ) (hL : L.Infinite) (D : ∀ n, Finset (T.ProductLevel n))
    (p : Fin d → Prop) [DecidablePred p] {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n)) :
    ∃ j ∈ L, ∃ x ∈ D j,
      {n | n ∈ L ∧ ForestCorrelationAt T j x n (D n) p (correlationThreshold b ε)}.Infinite := by
  obtain ⟨j,hj,x,hx,h⟩ := forest_infinite_dense_extensions T b hb hbranch L hL D hε hε' hden
  refine ⟨j,hj,x,hx,h.mono ?_⟩
  intro n hn
  exact ⟨hn.1,forestCorrelationAt_of_le T j x n D p (correlationThreshold_pos b hε) hn.2⟩

end BoringMilliken.Density
