import BoringMilliken.Density
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Card

/-! # Finite-to-infinite density extraction

An exact abstract form of the second paragraph of the dense-extensions
lemma.  Finite per-level root sets are important: the bad continuation
levels for finitely many roots can all be avoided at once.
-/

open scoped BigOperators
namespace BoringMilliken.Density

variable {α : Type*}

/-- If every finite selection of `N` levels has a root with large mean
success, some root has success at least `η` at infinitely many levels.
The zero hypothesis reflects that only proper later extensions count. -/
theorem infinite_extensions_of_finite_average
    (L : Set ℕ) (hL : L.Infinite) (D : ℕ → Finset α)
    (H : ℕ → α → ℕ → ℝ) {η : ℝ} (hη : 0 < η) {N : ℕ} (hN : 0 < N)
    (hzero : ∀ j x n, n ≤ j → H j x n = 0)
    (hav : ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ L → s.card = N →
      ∃ j ∈ s, ∃ x ∈ D j, 2 * η * (s.card : ℝ) ≤ ∑ n ∈ s, H j x n) :
    ∃ j ∈ L, ∃ x ∈ D j, {n | n ∈ L ∧ η ≤ H j x n}.Infinite := by
  classical
  by_contra hno
  have hbad : ∀ j ∈ L, ∀ x ∈ D j, {n | n ∈ L ∧ η ≤ H j x n}.Finite := by
    intro j hj x hx
    by_contra hi
    exact hno ⟨j, hj, x, hx, hi⟩
  have hchoose : ∀ k : ℕ, ∃ s : Finset ℕ, (↑s : Set ℕ) ⊆ L ∧ s.card = k ∧
      ∀ j ∈ s, ∀ x ∈ D j, ∀ n ∈ s, H j x n < η := by
    intro k
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨s, hsL, hsk, hs⟩ := ih
      let bad : Set ℕ := ⋃ j ∈ (↑s : Set ℕ), ⋃ x ∈ (↑(D j) : Set α),
        {n | n ∈ L ∧ η ≤ H j x n}
      let low : Set ℕ := ⋃ j ∈ (↑s : Set ℕ), (↑(Finset.range (j + 1)) : Set ℕ)
      have hbfin : bad.Finite := s.finite_toSet.biUnion (fun j hj =>
        (D j).finite_toSet.biUnion (fun x hx => hbad j (hsL hj) x hx))
      have hlfin : low.Finite := s.finite_toSet.biUnion (fun j _ => (Finset.range (j + 1)).finite_toSet)
      obtain ⟨n, hnL, hn⟩ := hL.exists_notMem_finite (hbfin.union hlfin)
      have hlt : ∀ j ∈ s, j < n := by
        intro j hj
        by_contra h
        apply hn
        right
        exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, Finset.mem_range.mpr (by omega)⟩⟩
      have hns : n ∉ s := fun h => (Nat.lt_irrefl n) (hlt n h)
      refine ⟨insert n s, ?_, by rw [Finset.card_insert_of_notMem hns, hsk], ?_⟩
      · intro j hj
        change j ∈ insert n s at hj
        rcases Finset.mem_insert.mp hj with he | ho
        · simpa [he] using hnL
        · exact hsL ho
      · intro j hj x hx m hm
        rcases Finset.mem_insert.mp hj with he | ho
        · subst j
          rcases Finset.mem_insert.mp hm with hm | hm
          · subst m; rw [hzero _ _ _ (by omega)]; exact hη
          · rw [hzero _ _ _ (by have := hlt m hm; omega)]; exact hη
        · rcases Finset.mem_insert.mp hm with hm | hm
          · subst m
            by_contra hh
            apply hn
            left
            exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨ho,
              Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, hnL, le_of_not_gt hh⟩⟩⟩⟩
          · exact hs j ho x hx m hm
  obtain ⟨s, hsL, hsk, hs⟩ := hchoose N
  obtain ⟨j, hj, x, hx, hsum⟩ := hav s hsL hsk
  have hbound : (∑ n ∈ s, H j x n) ≤ η * (s.card : ℝ) := by
    calc
      _ ≤ ∑ n ∈ s, η := Finset.sum_le_sum (fun n hn => le_of_lt (hs j hj x hx n hn))
      _ = _ := by simp [mul_comm]
  have hp : 0 < η * (s.card : ℝ) := mul_pos hη (Nat.cast_pos.mpr (hsk ▸ hN))
  linarith

end BoringMilliken.Density
