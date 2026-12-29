import BoringMilliken.DensityAveraging
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Finite threshold extraction

The quantitative height induction can take its starting threshold directly
as `α/2`. This replaces the real root of the number of levels and the
infinite layer-cake sum by a finite geometric sum. -/

open scoped BigOperators
namespace BoringMilliken.Density

/-- Finite layer-cake bound for the geometric sequence of thresholds. -/
theorem geometric_layer_cake (K : ℕ) {θ : ℝ} (_hθ : 0 ≤ θ) (h : ℝ) :
    min h (θ * (3 / 2 : ℝ) ^ K) ≤ θ +
      (1 / 2 : ℝ) * ∑ r ∈ Finset.range K,
        if θ * (3 / 2 : ℝ) ^ r ≤ h then θ * (3 / 2 : ℝ) ^ r else 0 := by
  classical
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    by_cases hle : θ * (3 / 2 : ℝ) ^ k ≤ h
    · rw [min_eq_right hle] at ih
      rw [ite_eq_left hle]
      have hmin := min_le_right h (θ * ((3 / 2 : ℝ) ^ k * (3 / 2)))
      linarith
    · rw [ite_eq_right hle, mul_zero, add_zero, min_eq_left (le_of_not_ge hle)] at *
      exact (min_le_left _ _).trans ih

/-- A finite geometric sum, avoiding an appeal to convergence of a series. -/
theorem geometric_third_sum (K : ℕ) :
    (∑ r ∈ Finset.range K, (1 / 3 : ℝ) ^ r) =
      (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ K) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private theorem threshold_above_one {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℕ, 1 ≤ θ * (3 / 2 : ℝ) ^ K := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / θ)
  have hlin : ∀ k : ℕ, 1 + (k : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      push_cast
      have hk : 0 ≤ (k : ℝ) := by positivity
      linarith
  have h1 := mul_le_mul_of_nonneg_left (hlin K) hθ.le
  have h2 := (div_lt_iff₀ hθ).1 hK
  use K
  linarith

/-- A threshold with sufficiently many successes for the next height.
The sole numerical budget is `8^E ≤ |L| θ^E`; no real root is used. -/
theorem geometric_threshold_exists {ι : Type*} (L : Finset ι) (H : ι → ℝ)
    (E : ℕ) (hE : 4 ≤ E) {θ : ℝ} (hθ : 0 < θ)
    (hH : ∀ n ∈ L, H n ≤ 1) (hR : L.Nonempty)
    (hbudget : (8 : ℝ) ^ E ≤ (L.card : ℝ) * θ ^ E)
    (havg : (7 / 4 : ℝ) * θ * (L.card : ℝ) < ∑ n ∈ L, H n) :
    ∃ r : ℕ, (8 / (θ * (3 / 2 : ℝ) ^ r)) ^ E ≤
      ((L.filter (fun n => θ * (3 / 2 : ℝ) ^ r ≤ H n)).card : ℝ) := by
  classical
  by_contra hn
  push Not at hn
  let R : ℝ := L.card
  let a (r : ℕ) := θ * (3 / 2 : ℝ) ^ r
  let C (r : ℕ) : ℝ := (L.filter (fun n => a r ≤ H n)).card
  have hRpos : 0 < R := Nat.cast_pos.mpr hR.card_pos
  have hpoint : ∀ r, a r * C r ≤ θ * R * (1 / 3 : ℝ) ^ r := by
    intro r
    let q : ℝ := (3 / 2 : ℝ) ^ r
    have hq : 0 < q := by dsimp [q]; positivity
    have hq1 : 1 ≤ q := one_le_pow₀ (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    have ha : 0 < a r := mul_pos hθ hq
    have hCard : 0 ≤ C r := by dsimp [C]; positivity
    have hcount : C r * (a r) ^ E ≤ (8 : ℝ) ^ E := by
      have h : C r ≤ (8 / a r) ^ E := le_of_lt (hn r)
      rw [div_pow] at h
      exact (le_div_iff₀ (pow_pos ha E)).1 h
    have hpow : C r * q ^ E ≤ R := by
      change C r * (θ * q) ^ E ≤ _ at hcount
      rw [mul_pow] at hcount
      apply le_of_mul_le_mul_left _ (pow_pos hθ E)
      calc
        θ ^ E * (C r * q ^ E) = C r * (θ ^ E * q ^ E) := by ring
        _ ≤ _ := hcount.trans (by simpa [R, mul_comm] using hbudget)
    have hq3 : (3 : ℝ) ^ r ≤ q ^ 3 := by
      have hh := pow_le_pow_left₀ (show 0 ≤ (3 : ℝ) by norm_num)
        (show (3 : ℝ) ≤ (3 / 2 : ℝ) ^ 3 by norm_num) r
      dsimp [q]
      simpa only [← pow_mul, Nat.mul_comm 3 r] using hh
    have hqE : q ^ 3 ≤ q ^ (E - 1) := pow_le_pow_right₀ hq1 (by omega)
    have hmul := mul_le_mul_of_nonneg_left (hq3.trans hqE) (mul_nonneg hCard hq.le)
    have he : q * q ^ (E - 1) = q ^ E := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ E)]
    rw [mul_assoc (C r) q (q ^ (E - 1)), he] at hmul
    have hC : C r * q * (3 : ℝ) ^ r ≤ R := hmul.trans hpow
    have hC' : C r * q ≤ R / (3 : ℝ) ^ r := (le_div_iff₀ (by positivity)).2 hC
    have h := mul_le_mul_of_nonneg_left hC' hθ.le
    change θ * q * C r ≤ _
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    simpa [mul_assoc, mul_comm q, mul_div_assoc] using h
  obtain ⟨K, hK⟩ := threshold_above_one hθ
  have hall : ∀ n ∈ L,
      H n ≤ θ + (1 / 2 : ℝ) * ∑ r ∈ Finset.range K, if a r ≤ H n then a r else 0 := by
    intro n hn
    have h := geometric_layer_cake K hθ.le (H n)
    rw [min_eq_left ((hH n hn).trans hK)] at h
    exact h
  have Hsum := Finset.sum_le_sum hall
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at Hsum
  rw [Finset.sum_comm (s := L) (t := Finset.range K)] at Hsum
  have hcnt : ∀ r : ℕ, (∑ n ∈ L, if a r ≤ H n then a r else 0) = a r * C r := by
    intro r
    rw [← Finset.sum_filter]
    simp [C, mul_comm]
  simp_rw [hcnt] at Hsum
  have hsum : ∑ r ∈ Finset.range K, a r * C r ≤
      θ * R * (3 / 2 : ℝ) := by
    calc
      _ ≤ ∑ r ∈ Finset.range K, θ * R * (1 / 3 : ℝ) ^ r :=
        Finset.sum_le_sum (fun r _ => hpoint r)
      _ = θ * R * ((3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ K)) := by
        rw [← Finset.mul_sum, geometric_third_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hθ.le hRpos.le)
        have hk : 0 ≤ (1 / 3 : ℝ) ^ K := by positivity
        linarith
  change (7 / 4 : ℝ) * θ * R < _ at havg
  change _ ≤ R * θ + (1 / 2 : ℝ) * ∑ r ∈ Finset.range K, a r * C r at Hsum
  linarith

/-- The manuscript budget supplies the simpler initial threshold
`θ = (ε/2)^M/2` whenever `M ≥ 2`. -/
theorem finite_height_threshold_budget (M E : ℕ) {ε R : ℝ} (hM : 2 ≤ M)
    (hε : 0 < ε) (hR : (8 / ε) ^ (M * E) ≤ R) :
    (8 : ℝ) ^ E ≤ R * (((ε / 2) ^ M) / 2) ^ E := by
  let θ := (ε / 2) ^ M / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hfour : (16 : ℝ) ≤ (4 : ℝ) ^ M := by
    exact (show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num) ▸
      pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hM
  have h8 : (8 : ℝ) ≤ (8 / ε) ^ M * θ := by
    have he : (8 / ε) ^ M * θ = (4 : ℝ) ^ M / 2 := by
      dsimp [θ]
      rw [← mul_div_assoc, ← mul_pow]
      congr 2
      field_simp [ne_of_gt hε] <;> ring
    rw [he]
    linarith
  have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 8 by norm_num) h8 E
  rw [mul_pow, ← pow_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hR (pow_nonneg hθ.le E))

/-- The quantitative high-density tail selection at the induction step. -/
theorem finite_height_threshold {ι : Type*} (L : Finset ι) (H : ι → ℝ)
    (M E : ℕ) (hM : 2 ≤ M) (hE : 4 ≤ E)
    {ε : ℝ} (hε : 0 < ε) (hL : L.Nonempty)
    (hH : ∀ n ∈ L, H n ≤ 1)
    (hR : (8 / ε) ^ (M * E) ≤ (L.card : ℝ))
    (havg : (7 / 8 : ℝ) * (ε / 2) ^ M * (L.card : ℝ) < ∑ n ∈ L, H n) :
    ∃ r : ℕ, (8 / (((ε / 2) ^ M / 2) * (3 / 2 : ℝ) ^ r)) ^ E ≤
      ((L.filter (fun n => ((ε / 2) ^ M / 2) * (3 / 2 : ℝ) ^ r ≤ H n)).card : ℝ) := by
  apply geometric_threshold_exists L H E hE (by positivity) hH hL
    (finite_height_threshold_budget M E hM hε hR)
  linarith

/-- At least `η |L|` success probabilities are at least `η` when their
mean is at least `2η` and every probability is at most one. -/
theorem many_large_of_average {ι : Type*} (L : Finset ι) (H : ι → ℝ)
    {η : ℝ} (hH : ∀ n ∈ L, H n ≤ 1)
    (havg : 2 * η * (L.card : ℝ) ≤ ∑ n ∈ L, H n) :
    η * (L.card : ℝ) ≤ ((L.filter (fun n => η ≤ H n)).card : ℝ) := by
  classical
  by_cases hη : 0 ≤ η
  · have h : ∑ n ∈ L, H n ≤ ∑ n ∈ L, (η + if η ≤ H n then 1 else 0) := by
      apply Finset.sum_le_sum
      intro n hn
      split_ifs with h
      · linarith [hH n hn]
      · linarith
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
    rw [← Finset.sum_filter] at h
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hη) (by positivity)).trans (by positivity)

end BoringMilliken.Density
