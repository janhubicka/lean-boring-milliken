import BoringMilliken.DensityGridDrift
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Elementary finite AM--GM for grid comparison

Only real arithmetic and finite products are used. Normalize the sum,
then equalize a low and high entry, deleting the low entry after replacing
it by one. This avoids analytic imports and works with zero entries.
The final power-mean inequality also uses the checked integer Jensen lemma.
-/

open scoped BigOperators
namespace BoringMilliken.Density

/-- If nonnegative entries have average one, their product is at most one. -/
theorem prod_le_one_of_sum_eq_card {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hs : ∑ i ∈ s, f i = (s.card : ℝ)) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.strongInductionOn generalizing f
  rename_i s ih
  by_cases hle : ∀ i ∈ s, f i ≤ 1
  · calc
      _ ≤ ∏ i ∈ s, (1 : ℝ) := Finset.prod_le_prod₀ hf hle
      _ = _ := by simp
  · push_neg at hle
    obtain ⟨a, ha, hfa⟩ := hle
    have hlow : ∃ b ∈ s, f b < 1 := by
      by_contra! h
      have hlt : (∑ i ∈ s, (1 : ℝ)) < ∑ i ∈ s, f i :=
        Finset.sum_lt_sum h ⟨a, ha, hfa⟩
      simpa [hs] using hlt
    obtain ⟨b, hb, hfb⟩ := hlow
    have hne : a ≠ b := by intro he; subst b; linarith
    let g : ι → ℝ := fun i => if i = a then f a + f b - 1 else f i
    have ha' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hne, ha⟩
    have hg : ∀ i ∈ s.erase b, 0 ≤ g i := by
      intro i hi
      by_cases he : i = a
      · subst i
        simp [g]
        linarith [hf b hb]
      · simpa [g, he] using hf i (Finset.mem_of_mem_erase hi)
    have hsum : ∑ i ∈ s.erase b, g i = ((s.erase b).card : ℝ) := by
      have han := Finset.add_sum_erase (s.erase b) g ha'
      have hfn := Finset.add_sum_erase (s.erase b) f ha'
      have hfbn := Finset.add_sum_erase s f hb
      have hre : (∑ i ∈ (s.erase b).erase a, g i) =
          ∑ i ∈ (s.erase b).erase a, f i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [g, (Finset.mem_erase.mp hi).1]
      rw [hre] at han
      have hc : ((s.erase b).card : ℝ) + 1 = s.card := by
        exact_mod_cast (Finset.card_erase_add_one hb)
      simp only [g, if_pos rfl] at han
      linarith
    have hprod := ih (s.erase b) (Finset.erase_ssubset hb) g hg hsum
    have hbase : f b * f a ≤ f a + f b - 1 := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show f b - 1 ≤ 0 by linarith)
        (show 0 ≤ f a - 1 by linarith)]
    let C := (s.erase b).erase a
    have hC : 0 ≤ ∏ i ∈ C, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))
    have hpold : ∏ i ∈ s, f i = (f b * f a) * ∏ i ∈ C, f i := by
      rw [← Finset.mul_prod_erase s f hb, ← Finset.mul_prod_erase (s.erase b) f ha', mul_assoc]
    have hpnew : ∏ i ∈ s.erase b, g i = (f a + f b - 1) * ∏ i ∈ C, f i := by
      rw [← Finset.mul_prod_erase (s.erase b) g ha']
      simp only [g, if_pos rfl]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      simp [(Finset.mem_erase.mp hi).1]
    rw [hpold]
    exact (mul_le_mul_of_nonneg_right hbase hC).trans (hpnew ▸ hprod)

/-- AM--GM in the form needed for repeated independent samples. -/
theorem prod_le_average_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / (s.card : ℝ))^s.card := by
  classical
  let m := (∑ i ∈ s, f i) / (s.card : ℝ)
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hm : 0 ≤ m := div_nonneg (Finset.sum_nonneg hf) hc.le
  by_cases hm0 : m = 0
  · have hsum : ∑ i ∈ s, f i = 0 := (div_eq_zero_iff.mp hm0).resolve_right (ne_of_gt hc)
    obtain ⟨i, hi⟩ := hs
    have hz : f i = 0 := by
      have hl := Finset.single_le_sum (f := f) hf hi
      linarith [hf i hi]
    rw [← Finset.mul_prod_erase s f hi, hz, zero_mul]
    exact pow_nonneg hm _
  · have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    have hnorm : (∑ i ∈ s, f i / m) = (s.card : ℝ) := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      change (∑ i ∈ s, f i) / m = _
      apply (div_eq_iff hm0).2
      dsimp [m]
      field_simp [ne_of_gt hc]
    have h := prod_le_one_of_sum_eq_card s (fun i => f i / m)
      (fun i hi => div_nonneg (hf i hi) hm) hnorm
    rw [Finset.prod_div_distrib, Finset.prod_const] at h
    exact (div_le_iff₀ (pow_pos hmpos _)).mp h |>.trans_eq (one_mul _)

/-- The exact pointwise comparison used when all list positions work
with probabilities t_i: a mixed list is bounded by the average of
constant-prescription lists. -/
theorem prod_le_mean_of_powers {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (hs : s.Nonempty) (ht : ∀ i ∈ s, 0 ≤ t i) :
    (∏ i ∈ s, t i) ≤ (∑ i ∈ s, t i^s.card) / (s.card : ℝ) := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have h := weighted_power_jensen s (fun _ => 1 / (s.card : ℝ)) t s.card
    (fun _ _ => by positivity) (by simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hc]) ht
  have he (f : ι → ℝ) : ∑ i ∈ s, (1 / (s.card : ℝ)) * f i =
      (∑ i ∈ s, f i) / (s.card : ℝ) := by
    rw [← Finset.mul_sum]
    ring
  rw [he, he] at h
  exact (prod_le_average_pow s t hs ht).trans h

end BoringMilliken.Density
