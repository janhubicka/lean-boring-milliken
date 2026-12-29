import BoringMilliken.DensityIndependent

/-! # Pushforwards of finite independent probability laws

Independently mapping the slots pushes the product law to the product
of their marginal laws. In particular, injective restrictions of
rows and distinguished entries have the corresponding product laws.
-/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- Expectation after applying a separate map to every independent slot. -/
theorem independentExpectation_map {Y : ι → Type*} [∀ i, Fintype (Y i)]
    (w : ∀ i, X i → ℝ) (g : ∀ i, X i → Y i)
    (f : (∀ i, Y i) → ℝ) :
    independentExpectation w (fun x => f (fun i => g i (x i))) =
      independentExpectation (fun i y => ∑ x, w i x * (if g i x = y then 1 else 0)) f := by
  classical
  let G (x : ∀ i, X i) (i : ι) := g i (x i)
  unfold independentExpectation
  change (∑ x, independentWeight w x * f (G x)) = _
  rw [← Finset.sum_fiberwise Finset.univ G]
  refine Finset.sum_congr (by ext y; simp) ?_
  intro y hy
  calc
    _ = (∑ x ∈ Finset.univ.filter (fun x => G x = y), independentWeight w x) * f y := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = _ := by
      congr 1
      have hh := independentProbability_slotwise w (fun i x => g i x = y i)
      unfold independentProbability independentExpectation at hh
      unfold independentWeight
      rw [← hh]
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases he : G x = y
      · have hall : ∀ i, g i (x i) = y i := fun i => congrFun he i
        simp [he, hall, independentWeight]
      · have hn : ¬ ∀ i, g i (x i) = y i := fun h => he (funext h)
        simp [he, hn, independentWeight]

/-- Reading a particular slot from a normalized independent row returns
that slot's original law. -/
theorem independent_readout_probability [DecidableEq ι] (k : ι)
    (w : ∀ i, X i → ℝ) (hn : ∀ i, ∑ x, w i x = 1) (E : X k → Prop) :
    independentProbability w (fun x => E (x k)) =
      ∑ x, w k x * (if E x then 1 else 0) := by
  unfold independentProbability
  rw [independentExpectation_splitAt k]
  have he (y : X k) (z : ∀ i : {i // i ≠ k}, X i) :
      ((Equiv.piSplitAt k X).symm (y,z)) k = y := by simp [Equiv.piSplitAt]
  simp only [he]
  unfold independentExpectation
  rw [← Finset.sum_mul]
  have hw := independentWeight_total (fun i : {i // i ≠ k} => w i) (fun i => hn i)
  rw [hw, one_mul]

/-- Exact point mass of an individual readout. -/
theorem independent_readout_mass [DecidableEq ι] (k : ι)
    (w : ∀ i, X i → ℝ) (hn : ∀ i, ∑ x, w i x = 1) (a : X k) :
    ∑ r, independentWeight w r * (if r k = a then 1 else 0) = w k a := by
  have h := independent_readout_probability k w hn (fun x => x = a)
  unfold independentProbability independentExpectation at h
  classical
  have hh : (∑ x, w k x * (if x = a then 1 else 0)) = w k a := by simp
  convert h.trans hh using 1
  apply Finset.sum_congr (by ext x; simp)
  intro x hx
  by_cases he : x k = a <;> simp [he]

/-- Independent readout from a rectangular array has the product law of
the chosen entries. -/
theorem independent_row_readout {J : ι → Type*} [∀ i, Fintype (J i)]
    (w : ∀ i, J i → X i → ℝ) (hn : ∀ i j, ∑ x, w i j x = 1)
    (l : ∀ i, J i) (f : (∀ i, X i) → ℝ) :
    independentExpectation (fun i => independentWeight (w i))
      (fun r : ∀ i, J i → X i => f (fun i => r i (l i))) =
      independentExpectation (fun i => w i (l i)) f := by
  classical
  rw [independentExpectation_map (fun i => independentWeight (w i)) (fun i (r : J i → X i) => r (l i))]
  have he : (fun i a => ∑ r : J i → X i, independentWeight (w i) r *
      (if r (l i) = a then 1 else 0)) = (fun i => w i (l i)) := by
    funext i a
    exact independent_readout_mass (l i) (w i) (hn i) a
  rw [he]

/-- An injective choice of slots has the exact independent marginal point
mass, even if the laws of the original slots differ. -/
theorem independent_injective_readout_mass {A B V : Type*}
    [Fintype A] [Fintype B] [Fintype V] (e : B ↪ A)
    (w : A → V → ℝ) (hn : ∀ a, ∑ x, w a x = 1) (y : B → V) :
    (∑ r : A → V, independentWeight w r * (if (fun b => r (e b)) = y then 1 else 0)) =
      independentWeight (fun b => w (e b)) y := by
  classical
  let E (a : A) (v : V) : Prop := ∀ b, e b = a → v = y b
  have he (r : A → V) : (fun b => r (e b)) = y ↔ ∀ a, E a (r a) := by
    constructor
    · intro h a b hb
      rw [← hb]
      exact congrFun h b
    · intro h
      funext b
      exact h (e b) b rfl
  calc
    _ = independentProbability w (fun r => ∀ a, E a (r a)) := by
      unfold independentProbability independentExpectation
      apply Finset.sum_congr (by ext x; simp)
      intro r hr
      by_cases h : ∀ a, E a (r a)
      · simp [(he r).2 h, h]
      · simp [show ¬ (fun b => r (e b)) = y from fun h' => h ((he r).1 h'), h]
    _ = ∏ a, ∑ x, w a x * (if E a x then 1 else 0) := by
      convert independentProbability_slotwise w E using 1
      apply Finset.prod_congr (by ext a; simp)
      intro a ha
      apply Finset.sum_congr (by ext x; simp)
      intro x hx
      by_cases h : E a x <;> simp [h]
    _ = ∏ a ∈ Finset.univ.image e, ∑ x, w a x * (if E a x then 1 else 0) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro a ha hna
      have hh : ∀ x, E a x := by
        intro x b hb
        exact False.elim (hna (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩))
      simp [hh, hn a]
    _ = ∏ b, ∑ x, w (e b) x * (if E (e b) x then 1 else 0) := by
      rw [Finset.prod_image]
      intro b _ c _ h
      exact e.injective h
    _ = _ := by
      unfold independentWeight
      apply Finset.prod_congr (by ext b; simp)
      intro b hb
      have hh (x : V) : E (e b) x ↔ x = y b := by
        constructor
        · intro h
          exact h b rfl
        · intro h c hc
          rw [e.injective hc]
          exact h
      simp [hh]

/-- Independently restrict every row to an injectively selected subfamily. -/
theorem independent_row_restrict {J K : ι → Type*}
    [∀ i, Fintype (J i)] [∀ i, Fintype (K i)]
    (e : ∀ i, K i ↪ J i) (w : ∀ i, J i → X i → ℝ)
    (hn : ∀ i j, ∑ x, w i j x = 1)
    (f : (∀ i, K i → X i) → ℝ) :
    independentExpectation (fun i => independentWeight (w i))
      (fun r : ∀ i, J i → X i => f (fun i k => r i (e i k))) =
        independentExpectation (fun i => independentWeight (fun k => w i (e i k))) f := by
  classical
  rw [independentExpectation_map (fun i => independentWeight (w i))
    (fun i (r : J i → X i) k => r (e i k))]
  have hh : (fun i y => ∑ r : J i → X i, independentWeight (w i) r *
      (if (fun k => r (e i k)) = y then 1 else 0)) =
      (fun i => independentWeight (fun k => w i (e i k))) := by
    funext i y
    exact independent_injective_readout_mass (e i) (w i) (hn i) y
  congr 1
  funext i y
  convert congrFun (congrFun hh i) y using 1
  apply Finset.sum_congr (by ext r; simp)
  intro r hr
  by_cases h : (fun k => r (e i k)) = y <;> simp [h]

end BoringMilliken.Density
