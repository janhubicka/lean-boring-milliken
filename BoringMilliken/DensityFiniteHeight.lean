import BoringMilliken.DensitySplitConeGluing
import BoringMilliken.DensityForestSelection

/-! # Qualitative finite density Halpern–Läuchli on bounded-branching trees

A good finite prefix is represented using an actual infinite strong forest,
with no goodness hypothesis on the levels after the prefix.
-/

open scoped BigOperators
namespace BoringMilliken.Density
open Milliken Milliken.GeneralTree

attribute [local instance] Classical.propDecidable

/-- The first `k` selected levels are in the specified dense level events. -/
def GoodPrefix {d : ℕ} {T : Forest d} (S : StrongVectorSubtree T)
    (k : ℕ) (L : Finset ℕ) (D : ∀ n, Finset (T.ProductLevel n)) : Prop :=
  ∀ q < k, S.levels q ∈ L ∧ StrongLevelGood S q (D (S.levels q))

/-- The full cone above a chosen tuple is a synchronized strong forest. -/
noncomputable def fullConeVector {d : ℕ} (T : Forest d) (hd : 0 < d)
    (j : ℕ) (x : T.ProductLevel j) : StrongVectorSubtree T where
  coordinate := T.fullConeStrong j x
  levels := fun q => j+q
  levels_strictMono := fun _ _ h => Nat.add_lt_add_left h j
  synchronized := T.fullConeStrong_levels j x
  dimension_pos := hd

theorem fullConeVector_good_zero {d : ℕ} (T : Forest d) (hd : 0 < d)
    (j : ℕ) (x : T.ProductLevel j) (D : Finset (T.ProductLevel j)) (hx : x ∈ D) :
    StrongLevelGood (fullConeVector T hd j x) 0 D := by
  intro t ht
  have he : t = x := by
    funext i
    apply Subtype.ext
    have hh := ht i
    change (t i).val ∈ (T.fullConeStrong j x i).sourceLevel 0 at hh
    rw [StrongSubtree.sourceLevel_zero_eq_singleton, Forest.fullConeStrong_root] at hh
    exact hh
  exact he.symm ▸ hx

theorem splitDimension_bound {d B : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)
    (hb : ForestBranchingBound T (fun _ => B)) :
    Fintype.card (SplitChild T j x) ≤ d * B := by
  classical
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin d, B := Finset.sum_le_sum (fun i _ => by
      rw [forestChild_card]; exact hb j x i)
    _ = _ := by simp

/-- Shift the strictly later levels with high extension probability, preserving
their cardinality and transferring their lower density bound exactly. -/
noncomputable def denseTail {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)
    (L : Finset ℕ) (D : ∀ n, Finset (T.ProductLevel n)) (η : ℝ) : Finset ℕ :=
  (L.filter (fun n => η ≤ forestLaterExtension T D ⟨j,x⟩ n)).image (fun n => n-j-1)

theorem denseTail_later {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)
    (D : ∀ n, Finset (T.ProductLevel n)) {η : ℝ} (hη : 0 < η) {n : ℕ}
    (hn : η ≤ forestLaterExtension T D ⟨j,x⟩ n) : j < n := by
  by_contra! h
  rw [forestLaterExtension_zero T D ⟨j,x⟩ h] at hn
  linarith

theorem denseTail_card {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)
    (L : Finset ℕ) (D : ∀ n, Finset (T.ProductLevel n)) {η : ℝ} (hη : 0 < η) :
    (denseTail T j x L D η).card =
      (L.filter (fun n => η ≤ forestLaterExtension T D ⟨j,x⟩ n)).card := by
  unfold denseTail
  apply Finset.card_image_iff.mpr
  intro n hn m hm he
  have hn' := denseTail_later T j x D hη (Finset.mem_filter.mp hn).2
  have hm' := denseTail_later T j x D hη (Finset.mem_filter.mp hm).2
  change n - j - 1 = m - j - 1 at he
  omega

theorem denseTail_mem {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)
    (L : Finset ℕ) (D : ∀ n, Finset (T.ProductLevel n)) {η : ℝ} (hη : 0 < η)
    {m : ℕ} (hm : m ∈ denseTail T j x L D η) :
    j+1+m ∈ L ∧ η ≤ forestLaterExtension T D ⟨j,x⟩ (j+1+m) := by
  obtain ⟨n,hn,he⟩ := Finset.mem_image.mp hm
  change n - j - 1 = m at he
  have hh := Finset.mem_filter.mp hn
  have hn' := denseTail_later T j x D hη hh.2
  have he' : j+1+m = n := by omega
  rw [he']
  exact hh

theorem denseTail_density {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)
    (L : Finset ℕ) (D : ∀ n, Finset (T.ProductLevel n)) {η : ℝ} (hη : 0 < η)
    {m : ℕ} (hm : m ∈ denseTail T j x L D η) :
    η ≤ walkDensity (productParent (splitConeForest T j x)) (fun _ => 1) m
      (splitDenseEvent T j x m (D (j+1+m))) := by
  rw [splitDenseEvent_density]
  have h := (denseTail_mem T j x L D hη hm).2
  have hlt : j < j+1+m := by omega
  simpa [forestLaterExtension, hlt] using h

/-- Prepending a dense root raises the good-prefix height by one. -/
theorem glue_goodPrefix {d : ℕ} (T : Forest d) (hd : 0 < d) (j : ℕ)
    (x : T.ProductLevel j) (L : Finset ℕ) (D : ∀ n, Finset (T.ProductLevel n))
    (hj : j ∈ L) (hx : x ∈ D j)
    {η : ℝ} (hη : 0 < η) (k : ℕ)
    (S : StrongVectorSubtree (splitConeForest T j x))
    (hS : GoodPrefix S k (denseTail T j x L D η)
      (fun m => splitDenseEvent T j x m (D (j+1+m)))) :
    GoodPrefix (glueSplitForest T j x S hd) (k+1) L D := by
  intro q hq
  cases q with
  | zero => exact ⟨hj,glueSplitForest_good_zero T j x S hd _ hx⟩
  | succ q =>
    have h := hS q (by omega)
    exact ⟨(denseTail_mem T j x L D hη h.1).1,glueSplitForest_good T j x S hd q _ h.2⟩

/-- The uniform finite-height conclusion for fixed dimension, branching cap and density. -/
def FiniteDensityHL (k d B : ℕ) (ε : ℝ) : Prop :=
  ∃ N : ℕ, ∀ (T : Forest d), 0 < d → ForestBranchingBound T (fun _ => B) →
    ∀ (L : Finset ℕ) (D : ∀ n, Finset (T.ProductLevel n)),
      N ≤ L.card →
      (∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n)) →
      ∃ S : StrongVectorSubtree T, GoodPrefix S k L D

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
/-- Uniform finite density Halpern–Läuchli for all finite heights and
arbitrary pruned trees with a common finite upper bound on branching.
This is the qualitative conclusion, with no claimed numerical bound. -/
theorem finite_densityHL (k d B : ℕ) (ε : ℝ) (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 1) :
    FiniteDensityHL k d B ε := by
  classical
  induction k generalizing d ε with
  | zero =>
    refine ⟨0,fun T hd _ L D _ _ => ?_⟩
    let x : T.ProductLevel 0 := fun i => Classical.choice (nodeLevel_nonempty (T i) 0)
    exact ⟨fullConeVector T hd 0 x,fun q hq => (Nat.not_lt_zero q hq).elim⟩
  | succ k ih =>
    let b : Fin d → ℕ := fun _ => B
    have hb : ∀ i, 0 < b i := fun _ => hB
    let η : ℝ := (ε / 2)^(∏ i, b i) / 4
    have hη : 0 < η := by dsimp [η]; positivity
    have hη' : η ≤ 1 := by
      have hp : (ε/2)^(∏ i, b i) ≤ 1 :=
        pow_le_one₀ (by positivity) (by linarith)
      dsimp [η]
      linarith
    let N (e : ℕ) := Classical.choose (ih e η hη hη')
    let U : ℕ := (Finset.range (d*B+1)).sup N
    obtain ⟨R,hR⟩ := exists_nat_ge (max 1 (max (1 / (gridGamma b * η)) ((U : ℝ) / η)))
    refine ⟨R,fun T hd hbranch L D hcard hden => ?_⟩
    have hRc : (R : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hcard
    have hL : L.Nonempty := Finset.card_pos.mp (by
      have hh := (le_max_left 1 (max (1 / (gridGamma b * η)) ((U : ℝ) / η))).trans (hR.trans hRc)
      exact_mod_cast (show (0 : ℝ) < (L.card : ℝ) by linarith))
    have hbudget : 1 / (gridGamma b * η) ≤ (L.card : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (hR.trans hRc))
    have hU : (U : ℝ) ≤ η * (L.card : ℝ) := by
      have hh : (U : ℝ) / η ≤ (L.card : ℝ) :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (hR.trans hRc))
      linarith [(div_le_iff₀ hη).mp hh]
    obtain ⟨j,hj,x,hx,hcount⟩ := forest_many_dense_extensions T b hb hbranch L hL D
      hε hε' hden hbudget
    let e := Fintype.card (SplitChild T j x)
    have he : e ≤ d*B := splitDimension_bound T j x hbranch
    let i : Fin d := ⟨0,hd⟩
    letI : Nonempty (SplitChild T j x) := ⟨⟨i,Classical.choice inferInstance⟩⟩
    have hepos : 0 < e := Fintype.card_pos
    have hN : N e ≤ U := Finset.le_sup (f := N) (Finset.mem_range.mpr (by omega))
    let L' := denseTail T j x L D η
    have hLc : (U : ℝ) ≤ (L'.card : ℝ) := by
      dsimp [L']
      rw [denseTail_card T j x L D hη]
      exact hU.trans hcount
    have hN' : N e ≤ L'.card := hN.trans (by exact_mod_cast hLc)
    have hsplit : ForestBranchingBound (splitConeForest T j x) (fun _ => B) :=
      splitConeForest_branching T j x b hbranch
    obtain ⟨S,hS⟩ := Classical.choose_spec (ih e η hη hη') (splitConeForest T j x)
      hepos hsplit L' (fun m => splitDenseEvent T j x m (D (j+1+m))) hN'
      (fun m hm => denseTail_density T j x L D hη hm)
    exact ⟨glueSplitForest T j x S hd,glue_goodPrefix T hd j x L D hj hx hη k S hS⟩

end BoringMilliken.Density
