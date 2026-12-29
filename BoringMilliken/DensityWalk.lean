import BoringMilliken.DensityPathPairs

/-! # Finite random walks on parent-indexed levels

Every nonempty finite fibre of the predecessor map receives equal
conditional weight. The same terminal measure represents every earlier
level and every ordered pair of hit levels. The construction permits
nonconstant branching and an arbitrary positive initial probability law.
-/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {A : ℕ → Type*} [∀ n, Fintype (A n)]

/-- Children of a node in a finite graded system. -/
noncomputable def children (p : ∀ n, A (n+1) → A n) (n : ℕ) (x : A n) :
    Finset (A (n+1)) := by
  classical
  exact Finset.univ.filter (fun y => p n y = x)

theorem children_card_pos (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (n : ℕ) (x : A n) :
    0 < (children p n x).card := by
  classical
  obtain ⟨y, hy⟩ := hp n x
  exact Finset.card_pos.mpr ⟨y, by simp [children, hy]⟩

/-- Uniform-successor walk weights from an initial law. -/
noncomputable def walkWeight (p : ∀ n, A (n+1) → A n) (ν : A 0 → ℝ) :
    ∀ n, A n → ℝ
  | 0 => ν
  | n+1 => fun y => walkWeight p ν n (p n y) / (children p n (p n y)).card

theorem walkWeight_pos (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    (hν : ∀ x, 0 < ν x) (n : ℕ) (x : A n) :
    0 < walkWeight p ν n x := by
  induction n with
  | zero => exact hν x
  | succ n ih =>
    exact div_pos (ih (p n x)) (Nat.cast_pos.mpr (children_card_pos p hp n (p n x)))

/-- The immediate successors of each node carry exactly its weight. -/
theorem walkWeight_children (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    (n : ℕ) (x : A n) :
    ∑ y ∈ children p n x, walkWeight p ν (n+1) y = walkWeight p ν n x := by
  classical
  have hc : ((children p n x).card : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (children_card_pos p hp n x))
  calc
    _ = ∑ _y ∈ children p n x, walkWeight p ν n x / (children p n x).card := by
      apply Finset.sum_congr rfl
      intro y hy
      have h : p n y = x := by simpa [children] using hy
      simp only [walkWeight, h]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp

/-- One step preserves the expectation of any function of the parent. -/
theorem walkWeight_step (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    (n : ℕ) (f : A n → ℝ) :
    ∑ y, walkWeight p ν (n+1) y * f (p n y) =
      ∑ x, walkWeight p ν n x * f x := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (p n)]
  apply Finset.sum_congr rfl
  intro x hx
  change (∑ y ∈ children p n x, walkWeight p ν (n+1) y * f (p n y)) = _
  calc
    _ = ∑ y ∈ children p n x, walkWeight p ν (n+1) y * f x := by
      apply Finset.sum_congr rfl
      intro y hy
      have h : p n y = x := by simpa [children] using hy
      rw [h]
    _ = _ := by rw [← Finset.sum_mul, walkWeight_children p hp ν]

/-- Restrict a node to any earlier level, by iterating the actual parent. -/
def ancestor (p : ∀ n, A (n+1) → A n) (j : ℕ) {n : ℕ} (h : j ≤ n) :
    A n → A j :=
  Nat.leRec (motive := fun k _ => A k → A j) id
    (fun {_k} _ r y => r (p _ y)) h

@[simp] theorem ancestor_self (p : ∀ n, A (n+1) → A n) (j : ℕ) (x : A j) :
    ancestor p j (Nat.le_refl j) x = x := by
  simp [ancestor, Nat.leRec_self]

theorem ancestor_step (p : ∀ n, A (n+1) → A n)
    {j n : ℕ} (h : j ≤ n) (y : A (n+1)) :
    ancestor p j (Nat.le.step h) y = ancestor p j h (p n y) := by
  unfold ancestor
  rw [Nat.leRec_succ _ _ h]

theorem ancestor_trans (p : ∀ n, A (n+1) → A n)
    {j k n : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) (x : A n) :
    ancestor p j hjk (ancestor p k hkn x) = ancestor p j (hjk.trans hkn) x := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [ancestor_step p h, ancestor_step p (hjk.trans h)]
    exact ih (p n x)

/-- Every earlier level has the required random-walk marginal. -/
theorem walkWeight_marginal (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    {j n : ℕ} (h : j ≤ n) (f : A j → ℝ) :
    ∑ y, walkWeight p ν n y * f (ancestor p j h y) =
      ∑ x, walkWeight p ν j x * f x := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    simp only [ancestor_step p h]
    exact (walkWeight_step p hp ν n (fun x => f (ancestor p j h x))).trans ih

theorem walkWeight_total (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    (hν : ∑ x, ν x = 1) (n : ℕ) :
    ∑ x, walkWeight p ν n x = 1 := by
  simpa only [mul_one, walkWeight] using
    (walkWeight_marginal p hp ν (Nat.zero_le n) (fun _ => 1)).trans
      (by simpa only [mul_one, walkWeight] using hν)

/-- A finite event at a later level, conditional on the earlier node. -/
noncomputable def coneProbability (p : ∀ n, A (n+1) → A n)
    (ν : A 0 → ℝ) {j n : ℕ} (h : j ≤ n) (x : A j) (D : Finset (A n)) : ℝ := by
  classical
  exact (∑ z ∈ D.filter (fun z => ancestor p j h z = x), walkWeight p ν n z) /
    walkWeight p ν j x

/-- The total weight of an ancestor fibre is exactly the weight of the ancestor. -/
theorem walkWeight_ancestor_fiber (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    {j n : ℕ} (h : j ≤ n) (x : A j) :
    ∑ z ∈ Finset.univ.filter (fun z => ancestor p j h z = x),
      walkWeight p ν n z = walkWeight p ν j x := by
  classical
  have he := walkWeight_marginal p hp ν h (fun y => if y = x then 1 else 0)
  rw [Finset.sum_filter]
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using he

/-- Conditional continuations are probabilities, not merely nonnegative weights. -/
theorem coneProbability_bounds (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    (hν : ∀ x, 0 < ν x) {j n : ℕ} (h : j ≤ n) (x : A j) (D : Finset (A n)) :
    0 ≤ coneProbability p ν h x D ∧ coneProbability p ν h x D ≤ 1 := by
  classical
  have hw := walkWeight_pos p hp ν hν j x
  unfold coneProbability
  refine ⟨div_nonneg (Finset.sum_nonneg (fun z _ => (walkWeight_pos p hp ν hν n z).le)) hw.le, ?_⟩
  apply (div_le_iff₀ hw).2
  rw [one_mul, ← walkWeight_ancestor_fiber p hp ν h x]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ⊢
    exact (Finset.mem_filter.mp hz).2
  · intro z hz _
    exact (walkWeight_pos p hp ν hν n z).le

/-- Conditional weighting and joint mass agree exactly. -/
theorem coneProbability_joint (p : ∀ n, A (n+1) → A n)
    (hp : ∀ n, Function.Surjective (p n)) (ν : A 0 → ℝ)
    (hν : ∀ x, 0 < ν x) {j n : ℕ} (h : j ≤ n) (C : Finset (A j)) (D : Finset (A n)) :
    ∑ x ∈ C, walkWeight p ν j x * coneProbability p ν h x D =
      ∑ z ∈ D.filter (fun z => ancestor p j h z ∈ C), walkWeight p ν n z := by
  classical
  rw [← Finset.sum_fiberwise_eq_sum_filter D C (ancestor p j h)]
  apply Finset.sum_congr rfl
  intro x hx
  unfold coneProbability
  have hw := ne_of_gt (walkWeight_pos p hp ν hν j x)
  field_simp

end BoringMilliken.Density
