import BoringMilliken.DensityAveraging

/-! # Counting hit pairs on a finite terminal probability space

Counting the same pairs of hit levels either by a terminal outcome or by
their earlier level is the second ingredient of dense extension averaging.
This abstract probability-space formulation uses no uniformity assumption.
-/

open scoped BigOperators
namespace BoringMilliken.Density

/-- Count each pair of distinct hit levels exactly once. -/
theorem ordered_hit_pairs (L : Finset ℕ) (u : ℕ → ℝ)
    (hu : ∀ j ∈ L, u j * u j = u j) :
    (∑ j ∈ L, ∑ n ∈ L, if j < n then u j * u n else 0) =
      (∑ j ∈ L, u j) * ((∑ j ∈ L, u j) - 1) / 2 := by
  classical
  let A := ∑ j ∈ L, ∑ n ∈ L, if j < n then u j * u n else 0
  let B := ∑ j ∈ L, ∑ n ∈ L, if n < j then u j * u n else 0
  let C := ∑ j ∈ L, ∑ n ∈ L, if j = n then u j * u n else 0
  let U := ∑ j ∈ L, u j
  have hB : B = A := by
    dsimp [A, B]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro n hn
    rw [mul_comm]
  have hC : C = U := by
    dsimp [C, U]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_eq_single j]
    · simp [hu j hj]
    · intro n hn hne
      simp [Ne.symm hne]
    · intro h
      exact False.elim (h hj)
  have hsplit : ∑ j ∈ L, ∑ n ∈ L, u j * u n = A + B + C := by
    dsimp [A, B, C]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rcases lt_trichotomy j n with h | h | h
    · simp [h, not_lt_of_gt h, ne_of_lt h]
    · subst n; simp
    · simp [h, not_lt_of_gt h, ne_of_gt h]
  rw [← Finset.sum_mul_sum] at hsplit
  change U * U = A + B + C at hsplit
  rw [hB, hC] at hsplit
  change A = U * (U - 1) / 2
  linarith

/-- Weighted pair moment over a common terminal probability space. The
variables `u ω n` are hit indicators, with their idempotence stated
explicitly. This proves the branch-pair estimate before identifying the
joint masses with conditional continuation probabilities. -/
theorem path_pair_average {Ω : Type*} (S : Finset Ω) (L : Finset ℕ)
    (w : Ω → ℝ) (u : Ω → ℕ → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hS : ∑ x ∈ S, w x = 1)
    (hu : ∀ x ∈ S, ∀ j ∈ L, 0 ≤ u x j ∧ u x j * u x j = u x j) :
    let s := ∑ n ∈ L, ∑ x ∈ S, w x * u x n
    s * (s - 1) / 2 ≤
      ∑ j ∈ L, ∑ n ∈ L, if j < n then ∑ x ∈ S, w x * (u x j * u x n) else 0 := by
  classical
  dsimp only
  let t (x : Ω) := ∑ n ∈ L, u x n
  let s := ∑ n ∈ L, ∑ x ∈ S, w x * u x n
  have hs : s = ∑ x ∈ S, w x * t x := by
    dsimp [s, t]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have h := weighted_pair_moment S w t hw hS
    (fun x hx => Finset.sum_nonneg (fun j hj => (hu x hx j hj).1))
  rw [← hs] at h
  change s * (s - 1) / 2 ≤ _
  refine h.trans_eq ?_
  have hper : ∀ x ∈ S, t x * (t x - 1) / 2 =
      ∑ j ∈ L, ∑ n ∈ L, if j < n then u x j * u x n else 0 := by
    intro x hx
    exact (ordered_hit_pairs L (u x) (fun j hj => (hu x hx j hj).2)).symm
  calc
    _ = ∑ x ∈ S, w x * (∑ j ∈ L, ∑ n ∈ L, if j < n then u x j * u x n else 0) :=
      Finset.sum_congr rfl (fun x hx => congrArg (w x * ·) (hper x hx))
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := S) (t := L)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm (s := S) (t := L)]
      apply Finset.sum_congr rfl
      intro n hn
      split_ifs with h
      · simp [h]
      · simp [h]

end BoringMilliken.Density
