import BoringMilliken.RootSetDensityGraft

/-! # Density refinement on an arbitrary family of cones with a protected prefix -/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (s : ℕ) (X : Finset (Fin (O.width s)))
set_option quotPrecheck false
local notation "M" => O.rootSetConeModel B s X
local notation "A" => ((M).ordered.singletonEdges (M).boringSystem)

/-- Density conclusion for the actual cone readout after a protected
ambient refinement. The finite prefix and every measured tail level
are retained in the original forest. -/
def ProtectedDensityAt (U : StrongVectorSubtree T) (n : ℕ)
    (C : Finset ((goodForest A).ProductLevel n)) : Prop :=
  ∀ w : (goodForest A).ProductLevel n,
    (∀ i, let y := O.rootSetGoodValue B s X n w i
      y.2.1 ∈ (U.coordinate y.1).carrier) → w ∈ C

/-- Finite-height one-level density on an arbitrary selected set of cones,
at exactly the quantitative density-HL bound. -/
theorem protectedDensity_finite (hd : 0 < d) (hX : 0 < X.card)
    (hI : ∀ j, (B j).Independent)
    (b : Fin X.card → ℕ) (hb : ∀ i, 0 < b i)
    (hbranch : ForestBranchingBound (goodForest A) b)
    (k : ℕ) (hk : 0 < k) (J : Finset ℕ)
    (C : ∀ n, Finset ((goodForest A).ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ J, ε ≤ walkDensity (productParent (goodForest A)) (fun _ => 1) n (C n))
    (hR : densityHLBound b k ε ≤ J.card) :
    ∃ (U : StrongVectorSubtree T) (K : ℕ → ℕ), StrictMono K ∧
      U.levels = ProtectedInitialLevels.levels s K ∧
      O.BoringStrongProduct B U.coordinate U.levels U.synchronized U.levels_strictMono ∧
      (∀ i, r s (U.coordinate i) = r s (identityStrongSubtree (T i))) ∧
      ∀ q < k, K q ∈ J ∧ O.ProtectedDensityAt B s X U (K q) (C (K q)) := by
  obtain ⟨Q,hQ,hgood⟩ := (M).ordered.finite_ordered_independent_densityHL (M).boringSystem
    (O.rootSetConeModel_independent B s X hI) hX b hb hbranch k hk J C hε hε' hden hR
  refine ⟨O.rootSetGraft B s X Q hQ hd,Q.levels,Q.levels_strictMono,rfl,
    O.rootSetGraft_boring B s X Q hQ hd,O.rootSetGraft_prefix B s X Q hQ hd,?_⟩
  intro q hq
  exact ⟨(hgood q hq).1,O.rootSetGraft_good B s X Q hQ hd q _ (hgood q hq).2⟩

/-- Infinite protected density refinement, with all selected tail levels
in the prescribed set. -/
theorem protectedDensity_infinite (hd : 0 < d) (hX : 0 < X.card)
    (hI : ∀ j, (B j).Independent)
    (b : Fin X.card → ℕ) (hb : ∀ i, 0 < b i)
    (hbranch : ForestBranchingBound (goodForest A) b)
    (J : Set ℕ) (hJ : J.Infinite)
    (C : ∀ n, Finset ((goodForest A).ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ J, ε ≤ walkDensity (productParent (goodForest A)) (fun _ => 1) n (C n)) :
    ∃ (U : StrongVectorSubtree T) (K : ℕ → ℕ), StrictMono K ∧
      U.levels = ProtectedInitialLevels.levels s K ∧
      O.BoringStrongProduct B U.coordinate U.levels U.synchronized U.levels_strictMono ∧
      (∀ i, r s (U.coordinate i) = r s (identityStrongSubtree (T i))) ∧
      ∀ q, K q ∈ J ∧ O.ProtectedDensityAt B s X U (K q) (C (K q)) := by
  obtain ⟨Q,hQ,hgood⟩ := (M).ordered.infinite_ordered_independent_densityHL (M).boringSystem
    (O.rootSetConeModel_independent B s X hI) hX b hb hbranch J hJ C hε hε' hden
  refine ⟨O.rootSetGraft B s X Q hQ hd,Q.levels,Q.levels_strictMono,rfl,
    O.rootSetGraft_boring B s X Q hQ hd,O.rootSetGraft_prefix B s X Q hQ hd,?_⟩
  intro q
  exact ⟨(hgood q).1,O.rootSetGraft_good B s X Q hQ hd q _ (hgood q).2⟩

/-- Finite height on an infinite collection of dense levels. -/
theorem protectedDensity_finite_infinite_levels (hd : 0 < d) (hX : 0 < X.card)
    (hI : ∀ j, (B j).Independent)
    (b : Fin X.card → ℕ) (hb : ∀ i, 0 < b i)
    (hbranch : ForestBranchingBound (goodForest A) b)
    (k : ℕ) (hk : 0 < k) (J : Set ℕ) (hJ : J.Infinite)
    (C : ∀ n, Finset ((goodForest A).ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ J, ε ≤ walkDensity (productParent (goodForest A)) (fun _ => 1) n (C n)) :
    ∃ (U : StrongVectorSubtree T) (K : ℕ → ℕ), StrictMono K ∧
      U.levels = ProtectedInitialLevels.levels s K ∧
      O.BoringStrongProduct B U.coordinate U.levels U.synchronized U.levels_strictMono ∧
      (∀ i, r s (U.coordinate i) = r s (identityStrongSubtree (T i))) ∧
      ∀ q < k, K q ∈ J ∧ O.ProtectedDensityAt B s X U (K q) (C (K q)) := by
  obtain ⟨Q,hQ,hgood⟩ := (M).ordered.finite_ordered_independent_densityHL_infinite_levels (M).boringSystem
    (O.rootSetConeModel_independent B s X hI) hX b hb hbranch k hk J hJ C hε hε' hden
  refine ⟨O.rootSetGraft B s X Q hQ hd,Q.levels,Q.levels_strictMono,rfl,
    O.rootSetGraft_boring B s X Q hQ hd,O.rootSetGraft_prefix B s X Q hQ hd,?_⟩
  intro q hq
  exact ⟨(hgood q hq).1,O.rootSetGraft_good B s X Q hQ hd q _ (hgood q hq).2⟩

end OrderedForest
end BoringMilliken
