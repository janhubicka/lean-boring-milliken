import BoringMilliken.DensityForestGridDrift
import BoringMilliken.DensityWalkAverage

/-! # Grid amplification and finite dense root selection in actual forests -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

/-- Uniform branching bounds, expressed in terms of actual child sets. -/
def ForestBranchingBound {d : ℕ} (T : Forest d) (b : Fin d → ℕ) : Prop :=
  ∀ j (x : T.ProductLevel j) i, (children (treeParent (T i)) j (x i)).card ≤ b i

/-- The extension-map success probability, zero unless the target is strictly later. -/
noncomputable def forestLaterExtension {d : ℕ} (T : Forest d)
    (D : ∀ n, Finset (T.ProductLevel n)) (x : Σ j, T.ProductLevel j) (n : ℕ) : ℝ :=
  if h : x.1 < n then forestExtensionProbability T h x.2 (D n) else 0

theorem forestLaterExtension_bounds {d : ℕ} (T : Forest d)
    (D : ∀ n, Finset (T.ProductLevel n)) (x : Σ j, T.ProductLevel j) (n : ℕ) :
    0 ≤ forestLaterExtension T D x n ∧ forestLaterExtension T D x n ≤ 1 := by
  unfold forestLaterExtension
  split
  · exact forestExtensionProbability_bounds T _ _ _
  · norm_num

theorem forestLaterExtension_zero {d : ℕ} (T : Forest d)
    (D : ∀ n, Finset (T.ProductLevel n)) (x : Σ j, T.ProductLevel j) {n : ℕ} (h : n ≤ x.1) :
    forestLaterExtension T D x n = 0 := by
  simp [forestLaterExtension, Nat.not_lt_of_ge h]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The full grid-amplification lemma: the weighted loss of replacing
individual continuation success by simultaneous child-cone success is
bounded by the final level's density divided by the prescription fraction. -/
theorem forest_grid_amplification {d : ℕ} (T : Forest d) (b : Fin d → ℕ)
    (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound T b)
    (L : Finset ℕ) (D : ∀ n, Finset (T.ProductLevel n)) (n : ℕ) :
    ∑ j ∈ L, ∑ x ∈ D j,
        walkWeight (productParent T) (fun _ => 1) j x *
          (laterProbability (productParent T) (fun _ => 1) D ⟨j,x⟩ n ^ (∏ i, b i) -
            forestLaterExtension T D ⟨j,x⟩ n) ≤
      walkDensity (productParent T) (fun _ => 1) n (D n) / gridGamma b := by
  classical
  let p := productParent T
  let ν : T.ProductLevel 0 → ℝ := fun _ => 1
  let Q (j : ℕ) (x : T.ProductLevel j) :=
    if h : j ≤ n then forestGridProbability T b h x (D n) else 0
  let loss (j : ℕ) (x : T.ProductLevel j) :=
    laterProbability p ν D ⟨j,x⟩ n ^ (∏ i, b i) - forestLaterExtension T D ⟨j,x⟩ n
  let D' (j : ℕ) := if j ∈ L then D j else ∅
  have hM : 0 < ∏ i, b i := Finset.prod_pos (fun i _ => hb i)
  have hzero (x : T.ProductLevel 0) : 0 ≤ Q 0 x := by
    simp only [Q, Nat.zero_le, dite_true]
    exact (forestGridProbability_bounds T b _ x _).1
  have hdrift (j : ℕ) (hj : j < n) (x : T.ProductLevel j) :
      0 ≤ childAverage p j (Q (j+1)) x - Q j x ∧
        gridGamma b * loss j x ≤ childAverage p j (Q (j+1)) x - Q j x := by
    have hh := forestGridProbability_drift T b (Nat.succ_le_of_lt hj) x (hbranch j x) (D n)
    simpa only [Q, dite_eq_left hj.le, dite_eq_left (Nat.succ_le_of_lt hj),
      loss, laterProbability, forestLaterExtension, hj, dite_true, p, ν] using hh
  have h := walk_grid_amplification p (productParent_surjective T) ν (by intro; norm_num [ν])
    n D' Q loss (gridGamma_pos b hb) hzero
    (fun j hj x => (hdrift j hj x).1) (fun j hj x _ => (hdrift j hj x).2)
  have hterminal : ∑ x, walkWeight p ν n x * Q n x = walkDensity p ν n (D n) := by
    simp only [Q, le_refl, dite_true, forestGridProbability_terminal T b hb, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    unfold walkDensity
    apply Finset.sum_congr (by ext x; simp)
    intro x hx
    rfl
  rw [hterminal] at h
  have hsum : (∑ j ∈ L, ∑ x ∈ D j, walkWeight p ν j x * loss j x) =
      ∑ j ∈ Finset.range n, ∑ x ∈ D' j, walkWeight p ν j x * loss j x := by
    calc
      _ = ∑ j ∈ L.filter (fun j => j < n), ∑ x ∈ D j, walkWeight p ν j x * loss j x := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j hj hn
        have hnj : n ≤ j := by simpa [hj, Nat.not_lt] using hn
        apply Finset.sum_eq_zero
        intro x hx
        have hh : loss j x = 0 := by
          simp [loss, laterProbability, Nat.not_lt_of_ge hnj, forestLaterExtension_zero T D ⟨j,x⟩ hnj,
            zero_pow hM.ne']
        simp [hh]
      _ = ∑ j ∈ (Finset.range n).filter (fun j => j ∈ L), ∑ x ∈ D j,
          walkWeight p ν j x * loss j x := by
        apply Finset.sum_congr (by ext j; simp [and_comm])
        intro j hj
        rfl
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases he : j ∈ L <;> simp [D', he]
  change (∑ j ∈ L, ∑ x ∈ D j, walkWeight p ν j x * loss j x) ≤ _
  exact hsum.symm ▸ h

set_option maxHeartbeats 600000 in
/-- The finite root-selection inequality of the dense-extensions lemma,
with actual extension-map probabilities and no grid-loss assumptions. -/
theorem forest_dense_extension_average {d : ℕ} (T : Forest d) (b : Fin d → ℕ)
    (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound T b)
    (L : Finset ℕ) (N : ℕ) (hN : ∀ j ∈ L, j ≤ N) (hL : L.Nonempty)
    (D : ∀ n, Finset (T.ProductLevel n)) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hδ : ∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n)) :
    ∃ j ∈ L, ∃ x ∈ D j, (ε / 2)^(∏ i, b i) - 3 / (2 * gridGamma b * (L.card : ℝ)) ≤
      (∑ n ∈ L, forestLaterExtension T D ⟨j,x⟩ n) / (L.card : ℝ) := by
  exact walk_dense_extension_average (productParent T) (productParent_surjective T)
    (fun _ => 1) (by intro; norm_num) (by simp) L N hN hL D
    (forestLaterExtension T D) (∏ i, b i) hε hε' (gridGamma_pos b hb)
    (gridGamma_le_one b hb) hδ (fun n _ => forest_grid_amplification T b hb hbranch L D n)

end BoringMilliken.Density
