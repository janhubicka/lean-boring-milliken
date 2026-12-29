import BoringMilliken.DensityQuantitative
import BoringMilliken.DensityPullback
import BoringMilliken.StrongTerminalFrontier

/-! # Density on the prescribed last level -/

open scoped BigOperators
namespace BoringMilliken.Density
open Milliken Milliken.GeneralTree

attribute [local instance] Classical.propDecidable

/-- Pull a terminal event back along one coordinatewise node map. -/
noncomputable def forestPullback {d : ℕ} (T : Forest d) {j n : ℕ}
    (r : ∀ i, NodeLevel (T i) j → NodeLevel (T i) n)
    (D : Finset (T.ProductLevel n)) : Finset (T.ProductLevel j) :=
  Finset.univ.filter (fun x => (fun i => r i (x i)) ∈ D)

theorem mem_forestPullback {d : ℕ} (T : Forest d) {j n : ℕ}
    (r : ∀ i, NodeLevel (T i) j → NodeLevel (T i) n)
    (D : Finset (T.ProductLevel n)) (x : T.ProductLevel j) :
    x ∈ forestPullback T r D ↔ (fun i => r i (x i)) ∈ D := by
  simp [forestPullback]

/-- The mixture of cone laws is exactly the terminal walk law. -/
theorem treeWeight_cone_mixture (U : AmbientTree) {j n : ℕ}
    (h : j ≤ n) (y : NodeLevel U n) :
    ∑ x, treeWeight U j x * coneWeight (treeParent U) (fun _ => 1) h x y =
      treeWeight U n y := by
  classical
  unfold coneWeight treeWeight
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hp := walkWeight_pos (treeParent U) (treeParent_surjective U)
    (fun _ => 1) (by simp) j (ancestor (treeParent U) j h y)
  field_simp [hp.ne']

set_option maxHeartbeats 600000 in
/-- Some supported coordinatewise continuation has a pullback of at
least the original terminal density. -/
theorem forest_dense_pullback {d : ℕ} (T : Forest d)
    {j n : ℕ} (h : j ≤ n) (D : Finset (T.ProductLevel n)) :
    ∃ r : ∀ i, NodeLevel (T i) j → NodeLevel (T i) n,
      (∀ i x, x.val ≤ (r i x).val) ∧
      walkDensity (productParent T) (fun _ => 1) n D ≤
        walkDensity (productParent T) (fun _ => 1) j (forestPullback T r D) := by
  classical
  let v (i : Fin d) (x : NodeLevel (T i) j) (y : NodeLevel (T i) n) :=
    coneWeight (treeParent (T i)) (fun _ => 1) h x y
  have hv : ∀ i x y, 0 ≤ v i x y := fun i x y =>
    coneWeight_nonneg (treeParent (T i)) (treeParent_surjective (T i)) _ (by simp) h x y
  have hn : ∀ i x, ∑ y, v i x y = 1 := fun i x =>
    coneWeight_total (treeParent (T i)) (treeParent_surjective (T i)) _ (by simp) h x
  obtain ⟨r, hr, hmean⟩ := independent_dense_pullback (fun i => treeWeight (T i) j)
    v hv hn (fun y : T.ProductLevel n => y ∈ D)
  refine ⟨r, ?_, ?_⟩
  · intro i x
    apply (tree_ancestor_iff (T i) h x (r i x)).1
    by_contra he
    have hz : v i x (r i x) = 0 := by simp [v, coneWeight, he]
    linarith [hr i x]
  · have he : (fun i y => ∑ x, treeWeight (T i) j x * v i x y) =
        fun i => treeWeight (T i) n := by
      funext i y
      exact treeWeight_cone_mixture (T i) h y
    rw [he] at hmean
    rw [forest_walkDensity_eq_independent, forest_walkDensity_eq_independent]
    have hpred : (fun x => x ∈ forestPullback T r D) =
        (fun x => (fun i => r i (x i)) ∈ D) := by
      funext x
      exact propext (mem_forestPullback T r D x)
    rw [hpred]
    exact hmean

set_option maxHeartbeats 1000000 in
/-- The last-level corollary at exactly the finite density-HL budget.
The selected terminal frontier lies in D at the prescribed maximum n.
No density assumptions on earlier levels are required. -/
theorem finite_densityHL_last_level {d : ℕ} (T : Forest d) (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound T b)
    (k : ℕ) (hk : 0 < k) (L : Finset ℕ) (n : ℕ) (hn : n ∈ L)
    (hmax : ∀ j ∈ L, j ≤ n) (D : Finset (T.ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ε ≤ walkDensity (productParent T) (fun _ => 1) n D)
    (hR : densityHLBound b k ε ≤ L.card) :
    ∃ S : StrongVectorSubtree T, (∀ q < k, S.levels q ∈ L) ∧ S.levels (k-1) = n ∧
      ∀ z : T.ProductLevel n, (∀ i, (z i).val ∈ (S.coordinate i).sourceLevel (k-1)) → z ∈ D := by
  classical
  let f (j : ℕ) (hj : j ≤ n) := (forest_dense_pullback T hj D).choose
  let E (j : ℕ) : Finset (T.ProductLevel j) :=
    if hj : j ≤ n then forestPullback T (f j hj) D else ∅
  have hE (j : ℕ) (hj : j ∈ L) :
      ε ≤ walkDensity (productParent T) (fun _ => 1) j (E j) := by
    rw [show E j = forestPullback T (f j (hmax j hj)) D by simp [E,hmax j hj]]
    exact hden.trans (forest_dense_pullback T (hmax j hj) D).choose_spec.2
  obtain ⟨S,hS⟩ := finite_densityHL_explicit T hd b hb hbranch k hk L E hε hε' hE hR
  let r := k-1
  have hr : r < k := by dsimp [r]; omega
  have hj : S.levels r ≤ n := hmax _ (hS r hr).1
  let g := f (S.levels r) hj
  have hg (i : Fin d) (x : NodeLevel (T i) (S.levels r)) : x.val ≤ (g i x).val :=
    (forest_dense_pullback T hj D).choose_spec.1 i x
  let C (i : Fin d) := terminalSelection (S.coordinate i) S.levels (S.synchronized i) r n hj (g i) (hg i)
  let R : StrongVectorSubtree T :=
    { coordinate := fun i => (C i).toStrongSubtree
      levels := terminalLevels S.levels r n
      levels_strictMono := terminalLevels_strict S.levels_strictMono hj
      synchronized := fun i => rfl
      dimension_pos := hd }
  refine ⟨R,?_,?_,?_⟩
  · intro q hq
    change terminalLevels S.levels r n q ∈ L
    by_cases hqr : q < r
    · simpa [terminalLevels,hqr] using (hS q hq).1
    · have he : q = r := by dsimp [r] at *; omega
      subst q
      simpa [terminalLevels] using hn
  · change terminalLevels S.levels r n r = n
    simp [terminalLevels]
  · intro z hz
    have hex (i : Fin d) : ∃ x : NodeLevel (T i) (S.levels r),
        x.val ∈ (S.coordinate i).sourceLevel r ∧ (z i).val = (g i x).val := by
      have hh := hz i
      change (z i).val ∈ (C i).toStrongSubtree.sourceLevel r at hh
      rw [SelectedStrongTree.toStrongSubtree_sourceLevel] at hh
      have htar := terminalSelection_frontier_subset (S.coordinate i) S.levels
        (S.synchronized i) r n hj (g i) (hg i) r le_rfl hh
      simpa [terminalTarget] using htar
    choose x hx using hex
    have hm := (hS r hr).2 x (fun i => (hx i).1)
    rw [show E (S.levels r) = forestPullback T g D by simp [E,g,hj]] at hm
    have hgD := (mem_forestPullback T g D x).1 hm
    have he : z = fun i => g i (x i) := by
      funext i
      exact Subtype.ext (hx i).2
    exact he.symm ▸ hgD

end BoringMilliken.Density
