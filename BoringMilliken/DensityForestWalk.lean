import BoringMilliken.DensityWalkPairs
import BoringMilliken.ForestTuples
import Mathlib.Data.Fintype.BigOperators

/-! # The uniform-successor walk on actual ambient trees

The levels, parents and children are those of Milliken.AmbientTree
(Mathlib rooted trees), without any regular branching hypothesis.
The synchronized product predecessor has the cartesian product of the
actual child sets as its fibre. -/

open scoped BigOperators
namespace BoringMilliken.Density

attribute [local instance] Classical.propDecidable

abbrev NodeLevel (U : Milliken.AmbientTree) (n : ℕ) := {x : U // U.level x = n}

/-- The zero level is the singleton actual root. -/
noncomputable instance rootUnique (U : Milliken.AmbientTree) : Unique (NodeLevel U 0) where
  default := ⟨⊥, U.level_root⟩
  uniq x := by
    apply Subtype.ext
    apply (U.eq_of_le_of_level_eq bot_le ?_).symm
    rw [U.level_root, x.property]

/-- Every positive-level node has the order-theoretic predecessor as parent. -/
noncomputable def treeParent (U : Milliken.AmbientTree) (n : ℕ)
    (y : NodeLevel U (n+1)) : NodeLevel U n := by
  have hn : y.val ≠ ⊥ := by
    intro he
    have hy := y.property
    rw [he, U.level_root] at hy
    omega
  have hcov := Order.pred_covBy_of_not_isMin ((not_isMin_iff_ne_bot).mpr hn)
  have he := U.level_covBy hcov
  exact ⟨Order.pred y.val, by have hy := y.property; omega⟩

theorem treeParent_covBy (U : Milliken.AmbientTree) (n : ℕ) (y : NodeLevel U (n+1)) :
    (treeParent U n y).val ⋖ y.val := by
  have hn : y.val ≠ ⊥ := by
    intro he
    have hy := y.property
    rw [he, U.level_root] at hy
    omega
  exact Order.pred_covBy_of_not_isMin ((not_isMin_iff_ne_bot).mpr hn)

/-- The parent fibre is exactly the actual immediate-successor set. -/
noncomputable def treeChildEquiv (U : Milliken.AmbientTree) (n : ℕ) (x : NodeLevel U n) :
    {y : NodeLevel U (n+1) // treeParent U n y = x} ≃ {y : U // x.val ⋖ y} where
  toFun y := ⟨y.val.val, by
    have he := congrArg Subtype.val y.property
    simpa only [he] using treeParent_covBy U n y.val⟩
  invFun y := ⟨⟨y.val, (U.level_covBy y.property).trans (congrArg (· + 1) x.property)⟩, by
    apply Subtype.ext
    exact Order.pred_eq_of_covBy y.property⟩
  left_inv y := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv y := by apply Subtype.ext; rfl

theorem treeParent_surjective (U : Milliken.AmbientTree) (n : ℕ) :
    Function.Surjective (treeParent U n) := by
  intro x
  obtain ⟨y, hy⟩ := U.has_child x.val
  let z := (treeChildEquiv U n x).symm ⟨y, hy⟩
  exact ⟨z.val, z.property⟩

/-- Finite levels, recursively obtained from the finite branching hypothesis. -/
noncomputable instance nodeLevelFintype (U : Milliken.AmbientTree) :
    ∀ n, Fintype (NodeLevel U n)
  | 0 => Fintype.ofEquiv Unit (Equiv.ofUnique _ _)
  | n+1 => by
    letI : Fintype (NodeLevel U n) := nodeLevelFintype U n
    letI (x : NodeLevel U n) : Fintype {y : U // x.val ⋖ y} :=
      (U.finite_children x.val).fintype
    letI (x : NodeLevel U n) : Fintype {y : NodeLevel U (n+1) // treeParent U n y = x} :=
      Fintype.ofEquiv _ (treeChildEquiv U n x).symm
    exact Fintype.ofEquiv _ (Equiv.sigmaFiberEquiv (treeParent U n))

/-- The synchronized product level uses the existing forest product type. -/
noncomputable instance productLevelFintype {d : ℕ} (T : Forest d) (n : ℕ) :
    Fintype (T.ProductLevel n) :=
  Fintype.ofFinite _ -- finite dependent product

/-- The root tuple is the unique point of level zero (also in dimension zero). -/
noncomputable instance productRootUnique {d : ℕ} (T : Forest d) :
    Unique (T.ProductLevel 0) where
  default := fun i => default
  uniq x := by
    funext i
    exact Unique.uniq (rootUnique (T i)) (x i)

/-- Product predecessor, acting in each coordinate separately. -/
noncomputable def productParent {d : ℕ} (T : Forest d) (n : ℕ) :
    T.ProductLevel (n+1) → T.ProductLevel n :=
  fun y i => treeParent (T i) n (y i)

theorem productParent_surjective {d : ℕ} (T : Forest d) (n : ℕ) :
    Function.Surjective (productParent T n) :=
  Function.Surjective.piMap (fun i => treeParent_surjective (T i) n)

/-- Product children are precisely all choices of one child per coordinate. -/
noncomputable def productChildEquiv {d : ℕ} (T : Forest d) (n : ℕ)
    (x : T.ProductLevel n) :
    {y : T.ProductLevel (n+1) // productParent T n y = x} ≃
      (∀ i : Fin d, {y : NodeLevel (T i) (n+1) // treeParent (T i) n y = x i}) where
  toFun y i := ⟨y.val i, congrFun y.property i⟩
  invFun y := ⟨fun i => (y i).val, funext (fun i => (y i).property)⟩
  left_inv y := by apply Subtype.ext; rfl
  right_inv y := by funext i; apply Subtype.ext; rfl

theorem product_children_card {d : ℕ} (T : Forest d) (n : ℕ)
    (x : T.ProductLevel n) :
    (children (productParent T) n x).card =
      ∏ i : Fin d, (children (treeParent (T i)) n (x i)).card := by
  classical
  calc
    _ = Fintype.card {y : T.ProductLevel (n+1) // productParent T n y = x} :=
      (Fintype.card_of_subtype _ (by intro y; simp [children])).symm
    _ = Fintype.card (∀ i : Fin d, {y : NodeLevel (T i) (n+1) //
        treeParent (T i) n y = x i}) :=
      Fintype.card_congr (productChildEquiv T n x)
    _ = _ := by
      rw [Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro i hi
      exact Fintype.card_of_subtype _ (by intro y; simp [children])


/-- The single-tree initial mass is one on the unique root. -/
noncomputable def treeWeight (U : Milliken.AmbientTree) (n : ℕ) (x : NodeLevel U n) : ℝ :=
  walkWeight (treeParent U) (fun _ => 1) n x

/-- The synchronized product law is exactly independent coordinate walks. -/
theorem product_walkWeight_eq_prod {d : ℕ} (T : Forest d) (n : ℕ)
    (x : T.ProductLevel n) :
    walkWeight (productParent T) (fun _ => 1) n x = ∏ i : Fin d, treeWeight (T i) n (x i) := by
  induction n with
  | zero => simp [walkWeight, treeWeight]
  | succ n ih =>
    simp only [walkWeight]
    rw [ih, product_children_card]
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rfl

/-- Product level law is normalized without a branching bound. -/
theorem product_walkWeight_total {d : ℕ} (T : Forest d) (n : ℕ) :
    ∑ x, walkWeight (productParent T) (fun _ => 1) n x = 1 :=
  walkWeight_total (productParent T) (productParent_surjective T) _ (by simp) n

/-- The order-theoretic ancestor is the iterated parent. -/
theorem tree_ancestor_le (U : Milliken.AmbientTree) {j n : ℕ} (h : j ≤ n)
    (y : NodeLevel U n) : (ancestor (treeParent U) j h y).val ≤ y.val := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [ancestor_step (treeParent U) h]
    exact (ih (treeParent U n y)).trans (treeParent_covBy U n y).le

theorem tree_ancestor_iff (U : Milliken.AmbientTree) {j n : ℕ} (h : j ≤ n)
    (x : NodeLevel U j) (y : NodeLevel U n) :
    ancestor (treeParent U) j h y = x ↔ x.val ≤ y.val := by
  constructor
  · intro he
    rw [← he]
    exact tree_ancestor_le U h y
  · intro hxy
    apply Subtype.ext
    have ha := tree_ancestor_le U h y
    rcases le_total_of_directed ha hxy with hax | hxa
    · exact (U.eq_of_le_of_level_eq hax (x.property.trans (ancestor (treeParent U) j h y).property.symm)).symm
    · exact U.eq_of_le_of_level_eq hxa ((ancestor (treeParent U) j h y).property.trans x.property.symm)

/-- Synchronized ancestors agree with coordinate ancestors. -/
theorem product_ancestor_apply {d : ℕ} (T : Forest d) {j n : ℕ} (h : j ≤ n)
    (y : T.ProductLevel n) (i : Fin d) :
    ancestor (productParent T) j h y i = ancestor (treeParent (T i)) j h (y i) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [ancestor_step (productParent T) h, ancestor_step (treeParent (T i)) h]
    exact ih (productParent T n y)

/-- The finite probability fibre is exactly the product of ambient cones. -/
theorem product_ancestor_iff {d : ℕ} (T : Forest d) {j n : ℕ} (h : j ≤ n)
    (x : T.ProductLevel j) (y : T.ProductLevel n) :
    ancestor (productParent T) j h y = x ↔ ∀ i, (x i).val ≤ (y i).val := by
  constructor
  · intro he i
    apply (tree_ancestor_iff (T i) h (x i) (y i)).1
    rw [← product_ancestor_apply T h, he]
  · intro he
    funext i
    rw [product_ancestor_apply]
    exact (tree_ancestor_iff (T i) h (x i) (y i)).2 (he i)

/-- Conditional product weights are exactly products of the coordinate
weight ratios. Thus a product cone event uses the manuscript's measure. -/
theorem forest_coneProbability_eq_sum {d : ℕ} (T : Forest d) {j n : ℕ} (h : j ≤ n)
    (x : T.ProductLevel j) (D : Finset (T.ProductLevel n)) :
    coneProbability (productParent T) (fun _ => 1) h x D =
      ∑ y ∈ D.filter (fun y => ∀ i, (x i).val ≤ (y i).val),
        ∏ i : Fin d, treeWeight (T i) n (y i) / treeWeight (T i) j (x i) := by
  classical
  unfold coneProbability
  rw [product_walkWeight_eq_prod T j x, div_eq_mul_inv, Finset.sum_mul]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases he : ancestor (productParent T) j h y = x
  · have hh := (product_ancestor_iff T h x y).1 he
    simp only [if_pos he, if_pos hh, product_walkWeight_eq_prod T n y]
    rw [← div_eq_mul_inv, ← Finset.prod_div_distrib]
  · have hh : ¬ ∀ i, (x i).val ≤ (y i).val := fun hle => he ((product_ancestor_iff T h x y).2 hle)
    simp only [if_neg he, if_neg hh]


/-- The actual product walk has the required pair moment. -/
theorem forest_walk_pair_moment {d : ℕ} (T : Forest d)
    (L : Finset ℕ) (N : ℕ) (hL : ∀ j ∈ L, j ≤ N)
    (D : ∀ n, Finset (T.ProductLevel n)) :
    let p := productParent T
    let ν : T.ProductLevel 0 → ℝ := fun _ => 1
    let s := ∑ j ∈ L, walkDensity p ν j (D j)
    s * (s-1) / 2 ≤ ∑ j ∈ L, ∑ n ∈ L,
      if h : j < n then ∑ x ∈ D j, walkWeight p ν j x *
        coneProbability p ν h.le x (D n) else 0 := by
  exact walk_pair_moment (productParent T) (productParent_surjective T)
    _ (fun _ => zero_lt_one) (by simp) L N hL D

end BoringMilliken.Density
