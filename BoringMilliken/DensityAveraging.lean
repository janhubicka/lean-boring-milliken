import BoringMilliken.Density
import Mathlib.Tactic.FieldSimp

/-! # Finite weighted moments and dense extension averages

The supporting-line inequality for integer powers suffices for both Jensen
steps of density Halpern--Läuchli. At the fixed point `ε/2`, it also removes
the small-number-of-levels case and the subsequent Bernoulli estimate.
All grid-loss and path-count hypotheses remain explicit.
-/

open scoped BigOperators
namespace BoringMilliken.Density

/-- Supporting-line inequality for natural powers on the nonnegative reals. -/
theorem pow_tangent (m : ℕ) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    a ^ m + (m : ℝ) * a ^ (m - 1) * (z - a) ≤ z ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hmono : 0 ≤ (z - a) * (z ^ (k + 1) - a ^ (k + 1)) := by
        rcases le_total a z with h | h
        · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ ha h _))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
            (sub_nonpos.mpr (pow_le_pow_left₀ hz h _))
      have hmul := mul_le_mul_of_nonneg_left ih ha
      push_cast at hmul ⊢
      simp only [pow_succ] at hmul hmono ⊢
      nlinarith

/-- Weighted finite power inequality in unnormalized form. It can be
used at any fixed reference point, not just the mean. -/
theorem weighted_pow_tangent {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    (∑ i ∈ s, w i * a ^ m) +
      (m : ℝ) * a ^ (m - 1) * (∑ i ∈ s, w i * (z i - a)) ≤
      ∑ i ∈ s, w i * z i ^ m := by
  calc
    _ = ∑ i ∈ s, w i * (a ^ m + (m : ℝ) * a ^ (m - 1) * (z i - a)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ _ := Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (pow_tangent m ha (hz i hi)) (hw i hi))

/-- The derivative of the positive integer power at any point in
`[0, 1/2]` is at most one. -/
theorem power_slope_le_one (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    (m : ℝ) * a ^ (m - 1) ≤ 1 := by
  cases m with
  | zero => simp
  | succ k =>
    induction k with
    | zero => simp
    | succ k ih =>
      have hc : ((k + 2 : ℕ) : ℝ) * a ≤ (k + 1 : ℕ) := by
        have h := mul_le_mul_of_nonneg_left ha' (show 0 ≤ ((k + 2 : ℕ) : ℝ) by positivity)
        push_cast at h ⊢
        linarith
      have hm := mul_le_mul_of_nonneg_right hc (pow_nonneg ha k)
      simp only [Nat.succ_sub_one] at ih ⊢
      calc
        _ = (((k + 2 : ℕ) : ℝ) * a) * a ^ k := by
          push_cast
          rw [pow_succ]
          ring
        _ ≤ _ := hm.trans ih

/-- Pair-counting convexity on a finite probability space: the expected
number of unordered hit pairs is at least the quadratic in the expected
number of hits. The statement also works for real-valued nonnegative counts. -/
theorem weighted_pair_moment {ι : Type*} (s : Finset ι) (w t : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (ht : ∀ i ∈ s, 0 ≤ t i) :
    let a := ∑ i ∈ s, w i * t i
    a * (a - 1) / 2 ≤ ∑ i ∈ s, w i * (t i * (t i - 1) / 2) := by
  dsimp only
  let a := ∑ i ∈ s, w i * t i
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (ht i hi))
  have h := weighted_pow_tangent s w t 2 ha hw ht
  have hzero : (∑ i ∈ s, w i * (t i - a)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    change a - a = 0
    ring
  rw [hzero, mul_zero, add_zero, ← Finset.sum_mul, hs, one_mul] at h
  have he : (∑ i ∈ s, w i * (t i * (t i - 1) / 2)) =
      ((∑ i ∈ s, w i * t i ^ 2) - a) / 2 := by
    rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he]
  nlinarith

/-- The numerical conclusion of the finite dense-extensions lemma.

`X` is the disjoint set of dense tuples on the selected levels `L`;
`w` is their random-walk weight. The pair moment supplies `hpair`, and
grid amplification supplies `hloss` for all levels. No tree or probability
assumptions are concealed in the statement. -/
theorem dense_extension_average {ι : Type*} (X : Finset ι) (L : Finset ℕ)
    (w : ι → ℝ) (p H : ι → ℕ → ℝ) (δ : ℕ → ℝ) (M : ℕ)
    {ε γ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hL : L.Nonempty) (hw : ∀ x ∈ X, 0 ≤ w x)
    (hp : ∀ x ∈ X, ∀ n ∈ L, 0 ≤ p x n)
    (hmass : ∑ x ∈ X, w x = ∑ n ∈ L, δ n)
    (hδ : ∀ n ∈ L, ε ≤ δ n)
    (hpair : (∑ x ∈ X, w x) * ((∑ x ∈ X, w x) - 1) / 2 ≤
      ∑ x ∈ X, ∑ n ∈ L, w x * p x n)
    (hloss : ∀ n ∈ L, ∑ x ∈ X, w x * (p x n ^ M - H x n) ≤ δ n / γ) :
    ∃ x ∈ X, (ε / 2) ^ M - 3 / (2 * γ * (L.card : ℝ)) ≤
      (∑ n ∈ L, H x n) / (L.card : ℝ) := by
  classical
  let s := ∑ x ∈ X, w x
  let R : ℝ := L.card
  let a := ε / 2
  let c := (M : ℝ) * a ^ (M - 1)
  have hR : 0 < R := Nat.cast_pos.mpr hL.card_pos
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ 1 / 2 := by dsimp [a]; linarith
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : c ≤ 1 := power_slope_le_one M ha ha'
  have hs : ε * R ≤ s := by
    dsimp [s, R]
    rw [hmass]
    calc
      _ = ∑ n ∈ L, ε := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hδ
  have hspos : 0 < s := lt_of_lt_of_le (mul_pos hε hR) hs
  have hpair' : a * (s * R) - s / 2 ≤
      ∑ x ∈ X, ∑ n ∈ L, w x * p x n := by
    change s * (s - 1) / 2 ≤ _ at hpair
    have hm := mul_le_mul_of_nonneg_left hs hspos.le
    dsimp [a]
    nlinarith
  let P := ∑ x ∈ X, ∑ n ∈ L, w x * p x n
  let V := ∑ x ∈ X, ∑ n ∈ L, w x * p x n ^ M
  let W := ∑ x ∈ X, ∑ n ∈ L, w x * H x n
  have htan : a ^ M * (s * R) + c * (P - a * (s * R)) ≤ V := by
    let A := X ×ˢ L
    let wt : ι × ℕ → ℝ := fun q => w q.1
    let z : ι × ℕ → ℝ := fun q => p q.1 q.2
    have hwt : ∀ q ∈ A, 0 ≤ wt q := fun q hq => hw q.1 (Finset.mem_product.mp hq).1
    have hz : ∀ q ∈ A, 0 ≤ z q := fun q hq =>
      hp q.1 (Finset.mem_product.mp hq).1 q.2 (Finset.mem_product.mp hq).2
    have h := weighted_pow_tangent A wt z M ha hwt hz
    have hsum : ∑ q ∈ A, wt q = s * R := by
      simp [A, wt, Finset.sum_product, s, R, ← Finset.sum_mul, mul_comm]
    have hP : ∑ q ∈ A, wt q * z q = P := by simp [A, wt, z, P, Finset.sum_product]
    have hV : ∑ q ∈ A, wt q * z q ^ M = V := by simp [A, wt, z, V, Finset.sum_product]
    rw [← Finset.sum_mul, hsum, hV] at h
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hP] at h
    simpa [c, mul_sub, mul_comm (s * R) (a ^ M), mul_comm (s * R) a] using h
  have hV : a ^ M * (s * R) - s / 2 ≤ V := by
    have hh : -(s / 2) ≤ P - a * (s * R) := by dsimp [P]; linarith
    have hmul := mul_le_mul_of_nonneg_left hh hc
    have hsmall := mul_le_mul_of_nonneg_right hc' (show 0 ≤ s / 2 by positivity)
    linarith
  have hVW : V - W ≤ s / γ := by
    have h := Finset.sum_le_sum (fun n hn => hloss n hn)
    simp only [mul_sub, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, ← hmass] at h
    rw [Finset.sum_comm (s := L) (t := X), Finset.sum_comm (s := L) (t := X)] at h
    simpa [V, W, s, div_eq_mul_inv] using h
  have hγinv : s / 2 ≤ s / (2 * γ) := by
    apply (le_div_iff₀ (by positivity)).2
    have ht := mul_le_mul_of_nonneg_left hγ' hspos.le
    nlinarith
  have hbound : (a ^ M - 3 / (2 * γ * R)) * s ≤ W / R := by
    apply (le_div_iff₀ hR).2
    have h1 : (a ^ M - 3 / (2 * γ * R)) * s * R =
        a ^ M * (s * R) - 3 * s / (2 * γ) := by
      field_simp [ne_of_gt hR, ne_of_gt hγ]
      <;> ring
    rw [h1]
    have h2 : 3 * s / (2 * γ) = s / γ + s / (2 * γ) := by
      field_simp [ne_of_gt hγ] <;> ring
    linarith
  have hav : (a ^ M - 3 / (2 * γ * R)) * (∑ x ∈ X, w x) ≤
      ∑ x ∈ X, w x * ((∑ n ∈ L, H x n) / R) := by
    calc
      _ ≤ W / R := hbound
      _ = _ := by
        dsimp only [W]
        rw [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        rw [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum]
  exact exists_ge_of_weighted_sum X w (fun x => (∑ n ∈ L, H x n) / R)
    (a ^ M - 3 / (2 * γ * R)) hw hspos hav

end BoringMilliken.Density
