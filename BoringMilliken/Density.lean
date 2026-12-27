import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reusable numerical pieces of the density argument

The grid probability is a potential on levels.  This file isolates the
finite telescoping inequality and the weighted averaging step.  It does not
assume or prove the mixed-grid AM–GM estimate for the actual tree measure.
-/

open scoped BigOperators

namespace BoringMilliken.Density

/-- The potential loss bound used at the end of grid amplification. The
actual per-level mixed-grid estimate must be supplied separately. -/
theorem telescope_loss (n : ℕ) (Q loss : ℕ → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hzero : 0 ≤ Q 0)
    (hstep : ∀ j < n, γ * loss j ≤ Q (j + 1) - Q j) :
    ∑ j ∈ Finset.range n, loss j ≤ Q n / γ := by
  have htel : ∀ k : ℕ, (∑ j ∈ Finset.range k, (Q (j + 1) - Q j)) = Q k - Q 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hs : (∑ j ∈ Finset.range n, γ * loss j) ≤
      ∑ j ∈ Finset.range n, (Q (j + 1) - Q j) := by
    exact Finset.sum_le_sum (fun j hj => hstep j (Finset.mem_range.mp hj))
  rw [← Finset.mul_sum, htel] at hs
  apply (le_div_iff₀ hγ).2
  rw [mul_comm]
  linarith

/-- A positive total weight and a lower bound on the weighted sum guarantee
one term meeting the stated average. Zero-weight entries cause no issue. -/
theorem exists_ge_of_weighted_sum {α : Type*} (s : Finset α) (w h : α → ℝ)
    (c : ℝ) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hpos : 0 < ∑ x ∈ s, w x)
    (hs : c * (∑ x ∈ s, w x) ≤ ∑ x ∈ s, w x * h x) :
    ∃ x ∈ s, c ≤ h x := by
  classical
  by_contra hn
  push Not at hn
  have hex : ∃ x ∈ s, 0 < w x := by
    by_contra hno
    push Not at hno
    have hnon : (∑ x ∈ s, w x) ≤ 0 := Finset.sum_nonpos hno
    linarith
  obtain ⟨x, hx, hwx⟩ := hex
  have hlt : (∑ y ∈ s, w y * h y) < ∑ y ∈ s, w y * c :=
    Finset.sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_left (le_of_lt (hn y hy)) (hw y hy))
      ⟨x, hx, mul_lt_mul_of_pos_left (hn x hx) hwx⟩
  rw [← Finset.sum_mul, mul_comm _ c] at hlt
  linarith

end BoringMilliken.Density
