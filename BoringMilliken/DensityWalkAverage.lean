import BoringMilliken.DensityWalkPairs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Dense extension averages for actual finite random walks

This assembles the checked pair count and the numerical root-average
theorem. The only remaining probabilistic hypothesis in this statement
is the grid amplification bound.
-/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable
variable {A : ℕ → Type*} [∀ n, Fintype (A n)]

/-- A continuation is counted only on strictly later levels. -/
noncomputable def laterProbability (p : ∀ n, A (n+1) → A n) (ν : A 0 → ℝ)
    (D : ∀ n, Finset (A n)) (x : Σ j, A j) (n : ℕ) : ℝ :=
  if h : x.1 < n then coneProbability p ν h.le x.2 (D n) else 0

/-- Finite dense-extension selection from a grid-loss estimate, now on the
actual disjoint union of the selected levels. The path-pair hypothesis is
proved by the walk, not assumed. -/
theorem walk_dense_extension_average (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    (hν : ∀ x, 0 < ν x) (hνsum : ∑ x, ν x = 1)
    (L : Finset ℕ) (N : ℕ) (hN : ∀ j ∈ L, j ≤ N) (hL : L.Nonempty)
    (D : ∀ n, Finset (A n)) (H : (Σ j, A j) → ℕ → ℝ) (M : ℕ)
    {ε γ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hδ : ∀ n ∈ L, ε ≤ walkDensity p ν n (D n))
    (hloss : ∀ n ∈ L, ∑ j ∈ L, ∑ x ∈ D j,
       walkWeight p ν j x * ((laterProbability p ν D ⟨j, x⟩ n)^M - H ⟨j, x⟩ n) ≤
       walkDensity p ν n (D n) / γ) :
    ∃ j ∈ L, ∃ x ∈ D j, (ε / 2)^M - 3 / (2 * γ * (L.card : ℝ)) ≤
      (∑ n ∈ L, H ⟨j,x⟩ n) / (L.card : ℝ) := by
  classical
  let X := L.sigma D
  let w : (Σ j, A j) → ℝ := fun x => walkWeight p ν x.1 x.2
  let P := laterProbability p ν D
  let δ := fun n => walkDensity p ν n (D n)
  have hmass : ∑ x ∈ X, w x = ∑ n ∈ L, δ n := by
    exact Finset.sum_sigma L D w
  have hpair : (∑ x ∈ X, w x) * ((∑ x ∈ X, w x) - 1) / 2 ≤
      ∑ x ∈ X, ∑ n ∈ L, w x * P x n := by
    rw [hmass, Finset.sum_sigma]
    refine (walk_pair_moment p hp ν hν hνsum L N hN D).trans_eq ?_
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp [w, P, laterProbability]
    split_ifs with h
    · rfl
    · simp
  obtain ⟨z, hz, hz'⟩ := dense_extension_average X L w P H δ M hε hε' hγ hγ'
    hL (fun z hz => (walkWeight_pos p hp ν hν z.1 z.2).le)
    (fun z hz n hn => by
      dsimp [P, laterProbability]
      split_ifs with h
      · exact (coneProbability_bounds p hp ν hν h.le z.2 (D n)).1
      · exact le_rfl)
    hmass hδ hpair (fun n hn => by
      rw [Finset.sum_sigma]
      exact hloss n hn)
  have hzmem := Finset.mem_sigma.mp hz
  exact ⟨z.1, hzmem.1, z.2, hzmem.2, hz'⟩

end BoringMilliken.Density
