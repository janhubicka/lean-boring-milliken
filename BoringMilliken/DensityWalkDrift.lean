import BoringMilliken.DensityWalk
import BoringMilliken.DensityGridDrift

/-! # Conserved grid potentials on uniform-successor walks

The conservation equality is now a theorem of the actual finite walk,
rather than an extra hypothesis. The pointwise grid drift is still supplied
as a hypothesis; its verification requires the random-grid prescriptions.
-/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable
variable {A : ℕ → Type*} [∀ n, Fintype (A n)]

/-- Uniform average of the next-level potential over actual children. -/
noncomputable def childAverage (p : ∀ n, A (n+1) → A n) (n : ℕ)
    (Q : A (n+1) → ℝ) (x : A n) : ℝ :=
  (∑ y ∈ children p n x, Q y) / (children p n x).card

/-- Child averages conserve the next-level potential exactly. -/
theorem walkWeight_childAverage (p : ∀ n, A (n+1) → A n)
    (ν : A 0 → ℝ) (n : ℕ) (Q : A (n+1) → ℝ) :
    ∑ x, walkWeight p ν n x * childAverage p n Q x =
      ∑ y, walkWeight p ν (n+1) y * Q y := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (p n)]
  apply Finset.sum_congr rfl
  intro x hx
  change _ = ∑ y ∈ children p n x, walkWeight p ν (n+1) y * Q y
  calc
    _ = ∑ y ∈ children p n x, (walkWeight p ν n x / (children p n x).card) * Q y := by
      rw [← Finset.mul_sum]
      unfold childAverage
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y hy
      have h : p n y = x := by simpa [children] using hy
      simp only [walkWeight, h]

/-- Telescoping the grid loss on concrete dependent finite levels.
The only grid-specific inputs are nonnegative local drift and its stated
lower bound on the dense event. -/
theorem walk_grid_amplification (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    (hν : ∀ x, 0 < ν x) (N : ℕ) (D : ∀ n, Finset (A n))
    (Q loss : ∀ n, A n → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hzero : ∀ x, 0 ≤ Q 0 x)
    (hnon : ∀ j < N, ∀ x, 0 ≤ childAverage p j (Q (j+1)) x - Q j x)
    (hloss : ∀ j < N, ∀ x ∈ D j, γ * loss j x ≤
      childAverage p j (Q (j+1)) x - Q j x) :
    ∑ j ∈ Finset.range N, ∑ x ∈ D j, walkWeight p ν j x * loss j x ≤
      (∑ x, walkWeight p ν N x * Q N x) / γ := by
  classical
  let V (j : ℕ) := ∑ x, walkWeight p ν j x * Q j x
  apply telescope_loss N V _ hγ
  · exact Finset.sum_nonneg (fun x _ => mul_nonneg (hν x).le (hzero x))
  · intro j hj
    have hc : ∑ x, walkWeight p ν j x *
        (childAverage p j (Q (j+1)) x - Q j x) = V (j+1) - V j := by
      simp only [mul_sub, Finset.sum_sub_distrib, walkWeight_childAverage, V]
    rw [← hc, Finset.mul_sum]
    calc
      _ ≤ ∑ x ∈ D j, walkWeight p ν j x * (childAverage p j (Q (j+1)) x - Q j x) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hloss j hj x hx) (walkWeight_pos p hp ν hν j x).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ =>
        mul_nonneg (walkWeight_pos p hp ν hν j x).le (hnon j hj x))

end BoringMilliken.Density
