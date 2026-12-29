import BoringMilliken.DensityForestWalk
import BoringMilliken.DensityIndependent

/-! # Conditional cone laws for finite-level parent walks

The law of a random continuation is normalized and decomposes as the
uniform mixture of the conditional laws at the immediate successors. -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {A : ℕ → Type*} [∀ n, Fintype (A n)]

/-- Point weight of a continuation, zero outside the ancestor fibre. -/
noncomputable def coneWeight (p : ∀ n, A (n+1) → A n) (ν : A 0 → ℝ)
    {j n : ℕ} (h : j ≤ n) (x : A j) (y : A n) : ℝ :=
  if ancestor p j h y = x then walkWeight p ν n y / walkWeight p ν j x else 0

theorem coneWeight_nonneg (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    (hν : ∀ x, 0 < ν x) {j n : ℕ} (h : j ≤ n) (x : A j) (y : A n) :
    0 ≤ coneWeight p ν h x y := by
  unfold coneWeight
  split
  · exact div_nonneg (walkWeight_pos p hp ν hν n y).le (walkWeight_pos p hp ν hν j x).le
  · exact le_rfl

theorem coneWeight_total (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    (hν : ∀ x, 0 < ν x) {j n : ℕ} (h : j ≤ n) (x : A j) :
    ∑ y, coneWeight p ν h x y = 1 := by
  classical
  unfold coneWeight
  rw [← Finset.sum_filter]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, walkWeight_ancestor_fiber p hp ν h x]
  rw [← div_eq_mul_inv]
  exact div_self (walkWeight_pos p hp ν hν j x).ne'

/-- The measure of an event is exactly the sum of its conditional weights. -/
theorem coneProbability_eq_weight_sum (p : ∀ n, A (n+1) → A n)
    (ν : A 0 → ℝ) {j n : ℕ} (h : j ≤ n) (x : A j) (D : Finset (A n)) :
    coneProbability p ν h x D = ∑ y ∈ D, coneWeight p ν h x y := by
  classical
  unfold coneProbability coneWeight
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases he : ancestor p j h y = x <;> simp [he]

/-- At the ending level a cone law is a point mass. -/
theorem coneWeight_self (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    (hν : ∀ x, 0 < ν x) (j : ℕ) (x y : A j) :
    coneWeight p ν (Nat.le_refl j) x y = if y = x then 1 else 0 := by
  unfold coneWeight
  simp only [ancestor_self]
  by_cases he : y = x
  · simp [he, (walkWeight_pos p hp ν hν j x).ne']
  · simp [he]

/-- The one-step uniform mixture identity, over the finite set of children. -/
theorem coneWeight_child_mixture (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    (hν : ∀ x, 0 < ν x) {j n : ℕ} (h : j+1 ≤ n) (x : A j) (y : A n) :
    coneWeight p ν (Nat.le_of_succ_le h) x y =
      ∑ a ∈ children p j x, (1 / ((children p j x).card : ℝ)) * coneWeight p ν h a y := by
  classical
  let a := ancestor p (j+1) h y
  have ha : p j a = ancestor p j (Nat.le_of_succ_le h) y := by
    have hh := ancestor_trans p (Nat.le_succ j) h y
    rw [ancestor_step p (Nat.le_refl j), ancestor_self] at hh
    exact hh
  have hc : ((children p j x).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (children_card_pos p hp j x)).ne'
  unfold coneWeight
  change (if ancestor p j (Nat.le_of_succ_le h) y = x then _ else _) =
    ∑ z ∈ children p j x, (1 / ((children p j x).card : ℝ)) *
      (if a = z then walkWeight p ν n y / walkWeight p ν (j+1) z else 0)
  rw [← ha]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
  by_cases he : p j a = x
  · have hm : a ∈ children p j x := by simp [children, he]
    simp only [he, ite_true, hm]
    rw [show walkWeight p ν (j+1) a = walkWeight p ν j x / (children p j x).card by
      simp [walkWeight, he]]
    field_simp [(walkWeight_pos p hp ν hν j x).ne', hc]
  · have hm : a ∉ children p j x := by simp [children, he]
    simp [he, hm]

/-- The independent product of the coordinate cone weights is exactly
the synchronized cone probability of an event. -/
theorem forest_coneProbability_eq_independent {d : ℕ} (T : Forest d)
    {j n : ℕ} (h : j ≤ n) (x : T.ProductLevel j) (D : Finset (T.ProductLevel n)) :
    coneProbability (productParent T) (fun _ => 1) h x D =
      independentProbability (fun i => coneWeight (treeParent (T i)) (fun _ => 1) h (x i))
        (fun y => y ∈ D) := by
  classical
  rw [forest_coneProbability_eq_sum T h]
  unfold independentProbability independentExpectation independentWeight
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  rw [Finset.sum_filter]
  apply Finset.sum_congr (by ext y; simp)
  intro y hy
  by_cases he : ∀ i, (x i).val ≤ (y i).val
  · simp only [ite_eq_left he]
    apply Finset.prod_congr rfl
    intro i hi
    have hh := (tree_ancestor_iff (T i) h (x i) (y i)).2 (he i)
    simp [coneWeight, hh, treeWeight]
  · simp only [ite_eq_right he]
    push Not at he
    obtain ⟨i, hi⟩ := he
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hh : ancestor (treeParent (T i)) j h (y i) ≠ x i :=
      fun ha => hi ((tree_ancestor_iff (T i) h (x i) (y i)).1 ha)
    simp [coneWeight, hh]

end BoringMilliken.Density
