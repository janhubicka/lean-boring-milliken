import BoringMilliken.DensityWalk

/-! # Exact random-walk path-pair counting

The common terminal law and the continuation probabilities are constructed
by DensityWalk. These lemmas establish the pair-moment hypothesis of the
finite dense-extension average without any further probabilistic assumption.
-/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {A : ℕ → Type*} [∀ n, Fintype (A n)]

/-- Density of a finite event in the actual level law. -/
noncomputable def walkDensity (p : ∀ n, A (n+1) → A n) (ν : A 0 → ℝ)
    (n : ℕ) (D : Finset (A n)) : ℝ :=
  ∑ x ∈ D, walkWeight p ν n x

/-- Hit indicator at a level at or before the common terminal level. -/
noncomputable def levelHit (p : ∀ n, A (n+1) → A n)
    (N : ℕ) (D : ∀ n, Finset (A n)) (z : A N) (j : ℕ) : ℝ :=
  if h : j ≤ N then if ancestor p j h z ∈ D j then 1 else 0 else 0

/-- Averaging the indicator at the terminal level gives its earlier density. -/
theorem levelHit_average (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    {N j : ℕ} (hj : j ≤ N) (D : ∀ n, Finset (A n)) :
    ∑ z, walkWeight p ν N z * levelHit p N D z j = walkDensity p ν j (D j) := by
  classical
  simp only [levelHit, dif_pos hj]
  rw [walkWeight_marginal p hp ν hj (fun x => if x ∈ D j then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, walkDensity]
  congr 1
  ext x
  simp

/-- A terminal hit pair is the earlier event times the conditional
probability of the later event. -/
theorem levelHit_pair_average (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    (hν : ∀ x, 0 < ν x) {j n N : ℕ} (hjn : j ≤ n) (hn : n ≤ N)
    (D : ∀ n, Finset (A n)) :
    ∑ z, walkWeight p ν N z * (levelHit p N D z j * levelHit p N D z n) =
      ∑ x ∈ D j, walkWeight p ν j x * coneProbability p ν hjn x (D n) := by
  classical
  have hj : j ≤ N := hjn.trans hn
  simp only [levelHit, dif_pos hj, dif_pos hn]
  rw [coneProbability_joint p hp ν hν hjn]
  have h := walkWeight_marginal p hp ν hn
    (fun z => (if ancestor p j hjn z ∈ D j then 1 else 0) * (if z ∈ D n then 1 else 0))
  simp only [ancestor_trans p hjn hn] at h
  refine h.trans ?_
  simp only [Finset.sum_filter]
  have ht : (∑ z, walkWeight p ν n z *
      ((if ancestor p j hjn z ∈ D j then 1 else 0) * (if z ∈ D n then 1 else 0))) =
      ∑ z, if ancestor p j hjn z ∈ D j ∧ z ∈ D n then walkWeight p ν n z else 0 := by
    apply Finset.sum_congr rfl
    intro z hz
    by_cases h1 : ancestor p j hjn z ∈ D j <;> by_cases h2 : z ∈ D n <;> simp [h1,h2]
  rw [ht, ← Finset.sum_filter]
  rw [← Finset.sum_filter]
  congr 1
  ext z
  simp [and_comm]

/-- The weighted pair estimate for actual uniform-successor walks, using
any finite set of selected levels with a common terminal level. -/
theorem walk_pair_moment (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    (hν : ∀ x, 0 < ν x) (hνsum : ∑ x, ν x = 1)
    (L : Finset ℕ) (N : ℕ) (hL : ∀ j ∈ L, j ≤ N)
    (D : ∀ n, Finset (A n)) :
    let s := ∑ j ∈ L, walkDensity p ν j (D j)
    s * (s-1) / 2 ≤ ∑ j ∈ L, ∑ n ∈ L,
      if h : j < n then ∑ x ∈ D j, walkWeight p ν j x *
        coneProbability p ν h.le x (D n) else 0 := by
  classical
  dsimp only
  have he := path_pair_average (Finset.univ : Finset (A N)) L
    (walkWeight p ν N) (levelHit p N D)
    (fun z _ => (walkWeight_pos p hp ν hν N z).le)
    (walkWeight_total p hp ν hνsum N) (by
      intro z hz j hj
      simp only [levelHit, dif_pos (hL j hj)]
      split_ifs <;> norm_num)
  dsimp only at he
  have hmass : (∑ j ∈ L, ∑ z, walkWeight p ν N z * levelHit p N D z j) =
      ∑ j ∈ L, walkDensity p ν j (D j) := by
    exact Finset.sum_congr rfl (fun j hj => levelHit_average p hp ν (hL j hj) D)
  rw [hmass] at he
  refine he.trans_eq ?_
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs with h
  · exact levelHit_pair_average p hp ν hν h.le (hL n hn) D
  · rfl

end BoringMilliken.Density
