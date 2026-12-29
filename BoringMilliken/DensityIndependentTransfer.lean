import BoringMilliken.IndependentStrongLift
import BoringMilliken.DensityInfinite
import BoringMilliken.DensityLastLevel

/-! # Density Halpern–Läuchli for independent singleton-edge systems -/

namespace BoringMilliken.Density
open Milliken Milliken.GeneralTree

variable {d : ℕ} {T : Forest d} (A : ∀ i, IndependentEdges (T i))

/-- The actual forest of boring nodes. Its levels have their original
indices, and the density law is the uniform-successor walk on it. -/
noncomputable abbrev goodForest : Forest d := fun i => (A i).kernel.ambient

/-- Independence makes boringness the conjunction of the allowed
root paths and the individually allowed child continuations. -/
def IndependentStrongProduct (S : StrongVectorSubtree T) : Prop :=
  (∀ i, (A i).Good (S.coordinate i).root) ∧
  ∀ i q {x y z : T i}, x ∈ (S.coordinate i).sourceLevel q →
    x ⋖ y → z ∈ (S.coordinate i).sourceLevel (q+1) → y ≤ z →
    (A i).Segment y z

/-- A dense-level assertion on the completed ambient vector only
tests its boring tuples, identified as tuples in the good forest. -/
def IndependentLevelGood (S : StrongVectorSubtree T) (q : ℕ)
    (D : Finset ((goodForest A).ProductLevel (S.levels q))) : Prop :=
  ∀ z : (goodForest A).ProductLevel (S.levels q),
    (∀ i, (z i).val.val ∈ (S.coordinate i).sourceLevel q) → z ∈ D

noncomputable def liftGoodForest (S : StrongVectorSubtree (goodForest A)) :
    StrongVectorSubtree T where
  coordinate i := (A i).liftStrong (S.coordinate i)
  levels := S.levels
  levels_strictMono := S.levels_strictMono
  synchronized := S.synchronized
  dimension_pos := S.dimension_pos

theorem liftGoodForest_boring (S : StrongVectorSubtree (goodForest A)) :
    IndependentStrongProduct A (liftGoodForest A S) := by
  refine ⟨fun i => (S.coordinate i).root.property,?_⟩
  intro i q x y z hx hxy hz hyz
  exact (A i).liftStrong_segment (S.coordinate i) q hx hxy hz hyz

theorem liftGoodForest_good (S : StrongVectorSubtree (goodForest A)) (q : ℕ)
    (D : Finset ((goodForest A).ProductLevel (S.levels q))) (h : StrongLevelGood S q D) :
    IndependentLevelGood A (liftGoodForest A S) q D := by
  intro z hz
  apply h z
  intro i
  obtain ⟨w,hw,he⟩ := (A i).liftStrong_good (S.coordinate i) q (hz i) (z i).val.property
  have hwz : w = (z i).val := Subtype.ext he
  exact hwz ▸ hw

/-- Finite independent boring density HL at exactly the manuscript bound. -/
theorem finite_independent_densityHL (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound (goodForest A) b)
    (k : ℕ) (hk : 0 < k) (L : Finset ℕ) (D : ∀ n, Finset ((goodForest A).ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent (goodForest A)) (fun _ => 1) n (D n))
    (hR : densityHLBound b k ε ≤ L.card) :
    ∃ S : StrongVectorSubtree T, IndependentStrongProduct A S ∧
      ∀ q < k, S.levels q ∈ L ∧ IndependentLevelGood A S q (D (S.levels q)) := by
  obtain ⟨S,hS⟩ := finite_densityHL_explicit (goodForest A) hd b hb hbranch k hk L D hε hε' hden hR
  exact ⟨liftGoodForest A S,liftGoodForest_boring A S,
    fun q hq => ⟨(hS q hq).1,liftGoodForest_good A S q _ (hS q hq).2⟩⟩

/-- Infinite independent boring density HL, with no bound on the
branching of the surrounding ambient trees. -/
theorem infinite_independent_densityHL (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound (goodForest A) b)
    (L : Set ℕ) (hL : L.Infinite) (D : ∀ n, Finset ((goodForest A).ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent (goodForest A)) (fun _ => 1) n (D n)) :
    ∃ S : StrongVectorSubtree T, IndependentStrongProduct A S ∧
      ∀ q, S.levels q ∈ L ∧ IndependentLevelGood A S q (D (S.levels q)) := by
  obtain ⟨S,hS⟩ := infinite_densityHL (goodForest A) hd b hb hbranch L hL D hε hε' hden
  exact ⟨liftGoodForest A S,liftGoodForest_boring A S,
    fun q => ⟨(hS q).1,liftGoodForest_good A S q _ (hS q).2⟩⟩

/-- Finite height on an infinite set of dense levels. -/
theorem finite_independent_densityHL_infinite_levels (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound (goodForest A) b)
    (k : ℕ) (hk : 0 < k) (L : Set ℕ) (hL : L.Infinite)
    (D : ∀ n, Finset ((goodForest A).ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent (goodForest A)) (fun _ => 1) n (D n)) :
    ∃ S : StrongVectorSubtree T, IndependentStrongProduct A S ∧
      ∀ q < k, S.levels q ∈ L ∧ IndependentLevelGood A S q (D (S.levels q)) := by
  obtain ⟨S,hS⟩ := finite_densityHL_explicit_infinite_levels (goodForest A) hd b hb hbranch k hk L hL D hε hε' hden
  exact ⟨liftGoodForest A S,liftGoodForest_boring A S,
    fun q hq => ⟨(hS q hq).1,liftGoodForest_good A S q _ (hS q hq).2⟩⟩

/-- Independent density transfer for the prescribed terminal level. -/
theorem finite_independent_densityHL_last_level (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound (goodForest A) b)
    (k : ℕ) (hk : 0 < k) (L : Finset ℕ) (n : ℕ) (hn : n ∈ L)
    (hmax : ∀ j ∈ L, j ≤ n) (D : Finset ((goodForest A).ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ε ≤ walkDensity (productParent (goodForest A)) (fun _ => 1) n D)
    (hR : densityHLBound b k ε ≤ L.card) :
    ∃ S : StrongVectorSubtree T, IndependentStrongProduct A S ∧
      (∀ q < k, S.levels q ∈ L) ∧ S.levels (k-1) = n ∧
      ∀ z : (goodForest A).ProductLevel n,
      (∀ i, (z i).val.val ∈ (S.coordinate i).sourceLevel (k-1)) → z ∈ D := by
  obtain ⟨S,hL,hn',hS⟩ := finite_densityHL_last_level (goodForest A) hd b hb hbranch k hk L n hn hmax D hε hε' hden hR
  refine ⟨liftGoodForest A S,liftGoodForest_boring A S,hL,hn',?_⟩
  intro z hz
  apply hS z
  intro i
  obtain ⟨w,hw,he⟩ := (A i).liftStrong_good (S.coordinate i) (k-1) (hz i) (z i).val.property
  have hwz : w = (z i).val := Subtype.ext he
  exact hwz ▸ hw

end BoringMilliken.Density
