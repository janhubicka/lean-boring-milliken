import BoringMilliken.DensityInfiniteState

/-! # Infinite density Halpern–Läuchli

The finite approximations are obtained by repeatedly choosing a dense
root in the next split forest and gluing backwards. A prefix is
independent of all choices made after it. The coherent strong-forest
limit realizes all the selected good levels simultaneously.
-/

namespace BoringMilliken.Density
open Milliken Milliken.GeneralTree

variable {d : ℕ} (T : Forest d) (j : ℕ) (x : T.ProductLevel j)
    (S R : StrongVectorSubtree (splitConeForest T j x))

/-- Reindexing the split forest preserves agreements of the selected frontiers. -/
theorem splitSubtrees_frontier_agrees (q : ℕ)
    (h : ∀ i, (S.coordinate i).sourceLevel q = (R.coordinate i).sourceLevel q)
    (a : SplitChild T j x) :
    (splitSubtrees T j x S a).sourceLevel q = (splitSubtrees T j x R a).sourceLevel q := by
  obtain ⟨i,rfl⟩ := (splitEnum T j x).surjective a
  exact (congrArg (fun V => V.sourceLevel q) (splitSubtrees_enum T j x S i)).trans
    ((h i).trans (congrArg (fun V => V.sourceLevel q) (splitSubtrees_enum T j x R i)).symm)

/-- Gluing increases the height of a common prefix by exactly one. -/
theorem glueSplitForest_prefix_agrees (hd : 0 < d) (n : ℕ)
    (h : VectorPrefixAgrees S R n) :
    VectorPrefixAgrees (glueSplitForest T j x S hd) (glueSplitForest T j x R hd) (n+1) := by
  intro q hq
  cases q with
  | zero =>
    exact ⟨rfl,fun i => (glueSplitForest_root T j x S hd i).trans
      (glueSplitForest_root T j x R hd i).symm⟩
  | succ q =>
    have hh := h q (by omega)
    refine ⟨congrArg (fun v => j+1+v) hh.1,?_⟩
    intro i
    change (gluedStrongTree (T i) (x i)
      (fun a => splitSubtrees T j x S ⟨i,a⟩) S.levels
      (fun a => splitSubtrees_sync T j x S ⟨i,a⟩) S.levels_strictMono).sourceLevel (q+1) =
      (gluedStrongTree (T i) (x i)
      (fun a => splitSubtrees T j x R ⟨i,a⟩) R.levels
      (fun a => splitSubtrees_sync T j x R ⟨i,a⟩) R.levels_strictMono).sourceLevel (q+1)
    simp only [gluedStrongTree_sourceLevel,gluedFrontier]
    ext z
    constructor
    · rintro ⟨a,w,hw,hz⟩
      exact ⟨a,w,(splitSubtrees_frontier_agrees T j x S R q hh.2 ⟨i,a⟩) ▸ hw,hz⟩
    · rintro ⟨a,w,hw,hz⟩
      exact ⟨a,w,(splitSubtrees_frontier_agrees T j x S R q hh.2 ⟨i,a⟩).symm ▸ hw,hz⟩

namespace InfiniteDensityState

variable (P : InfiniteDensityState)

theorem prepend_prefix_agrees (S R : StrongVectorSubtree P.next.T)
    (n : ℕ) (h : VectorPrefixAgrees S R n) :
    VectorPrefixAgrees (P.prepend S) (P.prepend R) (n+1) :=
  glueSplitForest_prefix_agrees P.T _ _ S R P.hd n h

/-- After n split steps, glue the n+1 chosen dense roots backwards into
an actual strong forest; extend it arbitrarily past its chosen prefix. -/
noncomputable def denseApprox : (n : ℕ) → (P : InfiniteDensityState) → StrongVectorSubtree P.T
  | 0, P => P.rootForest
  | n+1, P => P.prepend (denseApprox n P.next)

theorem denseApprox_coherent (n : ℕ) (P : InfiniteDensityState) :
    VectorPrefixAgrees (denseApprox n P) (denseApprox (n+1) P) n := by
  induction n generalizing P with
  | zero => exact P.rootForest_prepend_agrees (denseApprox 0 P.next)
  | succ n ih =>
    exact P.prepend_prefix_agrees _ _ n (ih P.next)

theorem denseApprox_good (n : ℕ) (P : InfiniteDensityState) (q : ℕ) (hq : q ≤ n) :
    P.GoodAt (denseApprox n P) q := by
  induction n generalizing P q with
  | zero =>
    have he : q = 0 := by omega
    subst q
    exact P.rootForest_good
  | succ n ih =>
    cases q with
    | zero => exact P.prepend_good_zero _
    | succ q => exact P.prepend_good_succ _ q (ih P.next q (by omega))

/-- All the chosen frontiers form a single genuine infinite strong forest. -/
noncomputable def denseLimit : StrongVectorSubtree P.T :=
  diagonalStrongForest (fun n => denseApprox n P) (fun n => denseApprox_coherent n P)

theorem denseLimit_good (q : ℕ) : P.GoodAt P.denseLimit q := by
  have hh := denseApprox_good q P q le_rfl
  refine ⟨hh.1,?_⟩
  intro z hz
  apply hh.2 z
  intro i
  have he := diagonalStrongForest_sourceLevel (fun n => denseApprox n P)
    (fun n => denseApprox_coherent n P) q i
  exact he ▸ hz i

end InfiniteDensityState

/-- Infinite density Halpern–Läuchli for any positive-dimensional forest
of pruned ambient trees with bounded, possibly heterogeneous branching.
Every selected level belongs to the original dense level set, and every
tuple on that level lies in the prescribed event. -/
theorem infinite_densityHL {d : ℕ} (T : Forest d) (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound T b)
    (L : Set ℕ) (hL : L.Infinite) (D : ∀ n, Finset (T.ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n)) :
    ∃ S : StrongVectorSubtree T, ∀ q, S.levels q ∈ L ∧ StrongLevelGood S q (D (S.levels q)) := by
  let P : InfiniteDensityState := ⟨d,hd,T,b,hb,hbranch,L,hL,D,ε,hε,hε',hden⟩
  exact ⟨P.denseLimit,fun q => P.denseLimit_good q⟩

end BoringMilliken.Density
