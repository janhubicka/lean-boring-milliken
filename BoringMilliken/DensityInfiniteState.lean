import BoringMilliken.DensityQuantitative
import BoringMilliken.StrongFrontierLimit

/-! # The next dense split-cone state

Each step changes the dimension, forest, bounds, level set, and density.
Packaging these dependent data allows iteration without changing the
meaning of the ambient geometry or the random-walk law.
-/

open scoped BigOperators
namespace BoringMilliken.Density
open Milliken Milliken.GeneralTree

/-- The good levels in the shifted split forest, with the original level
obtained by adding j+1. The tail excludes all levels at or before j. -/
def infiniteDenseTail {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)
    (L : Set ℕ) (D : ∀ n, Finset (T.ProductLevel n)) (η : ℝ) : Set ℕ :=
  {m | j+1+m ∈ L ∧ η ≤ forestLaterExtension T D ⟨j,x⟩ (j+1+m)}

theorem infiniteDenseTail_infinite {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)
    (L : Set ℕ) (D : ∀ n, Finset (T.ProductLevel n)) {η : ℝ} (hη : 0 < η)
    (h : {n | n ∈ L ∧ η ≤ forestLaterExtension T D ⟨j,x⟩ n}.Infinite) :
    (infiniteDenseTail T j x L D η).Infinite := by
  intro hf
  apply h
  apply (hf.image (fun m => j+1+m)).subset
  intro n hn
  have hn' := denseTail_later T j x D hη hn.2
  have he : j+1+(n-j-1) = n := by omega
  refine ⟨n-j-1,?_ ,he⟩
  change j+1+(n-j-1) ∈ L ∧ η ≤ forestLaterExtension T D ⟨j,x⟩ (j+1+(n-j-1))
  rwa [he]

theorem infiniteDenseTail_density {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)
    (L : Set ℕ) (D : ∀ n, Finset (T.ProductLevel n)) {η : ℝ}
    {m : ℕ} (hm : m ∈ infiniteDenseTail T j x L D η) :
    η ≤ walkDensity (productParent (splitConeForest T j x)) (fun _ => 1) m
      (splitDenseEvent T j x m (D (j+1+m))) := by
  rw [splitDenseEvent_density]
  have hlt : j < j+1+m := by omega
  exact (by simpa [forestLaterExtension,hlt] using hm.2)

/-- The data needed to repeat infinite dense-root selection. -/
structure InfiniteDensityState where
  d : ℕ
  hd : 0 < d
  T : Forest d
  b : Fin d → ℕ
  hb : ∀ i, 0 < b i
  hbranch : ForestBranchingBound T b
  L : Set ℕ
  hL : L.Infinite
  D : ∀ n, Finset (T.ProductLevel n)
  ε : ℝ
  hε : 0 < ε
  hε' : ε ≤ 1
  hden : ∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n)

namespace InfiniteDensityState

variable (P : InfiniteDensityState)

/-- The new density lower bound in the manuscript. -/
noncomputable def nextDensity : ℝ := (P.ε/2)^(∏ i, P.b i)/4

theorem nextDensity_pos : 0 < P.nextDensity := by unfold nextDensity; positivity [P.hε]

theorem nextDensity_le_one : P.nextDensity ≤ 1 := by
  have h : (P.ε/2)^(∏ i, P.b i) ≤ 1 :=
    pow_le_one₀ (by positivity [P.hε]) (by linarith [P.hε'])
  unfold nextDensity
  linarith

/-- A root with infinitely many dense extension levels. -/
structure DenseRoot where
  j : ℕ
  x : P.T.ProductLevel j
  hj : j ∈ P.L
  hx : x ∈ P.D j
  hlater : {n | n ∈ P.L ∧ P.nextDensity ≤ forestLaterExtension P.T P.D ⟨j,x⟩ n}.Infinite

theorem denseRoot_nonempty : Nonempty P.DenseRoot := by
  obtain ⟨j,hj,x,hx,h⟩ := forest_infinite_dense_extensions P.T P.b P.hb P.hbranch
    P.L P.hL P.D P.hε P.hε' P.hden
  exact ⟨⟨j,x,hj,hx,h⟩⟩

noncomputable def selectedRoot : P.DenseRoot := Classical.choice P.denseRoot_nonempty

/-- The split-cone state at the chosen root, still satisfying every
hypothesis of the dense-root selection lemma. -/
noncomputable def splitState (r : P.DenseRoot) : InfiniteDensityState where
  d := Fintype.card (SplitChild P.T r.j r.x)
  hd := splitDimension_pos P.T P.hd r.j r.x
  T := splitConeForest P.T r.j r.x
  b := splitBounds P.T r.j r.x P.b
  hb := splitBounds_pos P.T r.j r.x P.b P.hb
  hbranch := splitConeForest_branching P.T r.j r.x P.b P.hbranch
  L := infiniteDenseTail P.T r.j r.x P.L P.D P.nextDensity
  hL := infiniteDenseTail_infinite P.T r.j r.x P.L P.D P.nextDensity_pos r.hlater
  D := fun m => splitDenseEvent P.T r.j r.x m (P.D (r.j+1+m))
  ε := P.nextDensity
  hε := P.nextDensity_pos
  hε' := P.nextDensity_le_one
  hden := fun _ hm => infiniteDenseTail_density P.T r.j r.x P.L P.D hm

noncomputable def next : InfiniteDensityState := P.splitState P.selectedRoot

/-- A selected frontier is contained in the dense event on an allowed level. -/
def GoodAt (S : StrongVectorSubtree P.T) (q : ℕ) : Prop :=
  S.levels q ∈ P.L ∧ StrongLevelGood S q (P.D (S.levels q))

/-- The first step may be represented by any full-cone extension of its root. -/
noncomputable def rootForest : StrongVectorSubtree P.T :=
  fullConeVector P.T P.hd P.selectedRoot.j P.selectedRoot.x

theorem rootForest_good : P.GoodAt P.rootForest 0 :=
  ⟨P.selectedRoot.hj,fullConeVector_good_zero P.T P.hd _ _ _ P.selectedRoot.hx⟩

/-- Glue a strong forest from the next state onto the selected root. -/
noncomputable def prepend (S : StrongVectorSubtree P.next.T) : StrongVectorSubtree P.T :=
  glueSplitForest P.T P.selectedRoot.j P.selectedRoot.x S P.hd

theorem prepend_good_zero (S : StrongVectorSubtree P.next.T) : P.GoodAt (P.prepend S) 0 :=
  ⟨P.selectedRoot.hj,glueSplitForest_good_zero P.T _ _ S P.hd _ P.selectedRoot.hx⟩

theorem prepend_good_succ (S : StrongVectorSubtree P.next.T) (q : ℕ)
    (h : P.next.GoodAt S q) : P.GoodAt (P.prepend S) (q+1) :=
  ⟨h.1.1,glueSplitForest_good P.T _ _ S P.hd q _ h.2⟩

/-- No choices made in the tail change the selected root. -/
theorem rootForest_prepend_agrees (S : StrongVectorSubtree P.next.T) :
    VectorPrefixAgrees P.rootForest (P.prepend S) 0 := by
  intro q hq
  have he : q = 0 := by omega
  subst q
  refine ⟨rfl,?_⟩
  intro i
  change (P.T.fullConeStrong P.selectedRoot.j P.selectedRoot.x i).sourceLevel 0 = _
  rw [StrongSubtree.sourceLevel_zero_eq_singleton,Forest.fullConeStrong_root]
  exact (glueSplitForest_root P.T _ _ S P.hd i).symm

end InfiniteDensityState
end BoringMilliken.Density
