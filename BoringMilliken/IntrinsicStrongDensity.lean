import BoringMilliken.StrongOneStepDensity

/-! # Density for intrinsic finite and infinite strong one-step extensions

A finite approximation is represented by its actual synchronized strong
prefix. Every candidate one-step extension whose new level lies in the
finite refinement is covered at one of the retained dense tail levels.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
set_option quotPrecheck false

/-- A nonempty strong prefix in positive dimension has a nonempty
immediate-child boundary. -/
theorem boundaryRootSet_positive (S : StrongVectorSubtree T) (n : ℕ) :
    0 < (O.boundaryRootSet B (S.levels n) (fun i => (S.coordinate i).sourceLevel n)).card := by
  let i : Fin d := ⟨0,S.dimension_pos⟩
  obtain ⟨x,hx⟩ := (S.coordinate i).sourceLevel_nonempty n
  let p := S.levels n
  let xp : T.Level p := ⟨i,⟨x,hx.2.trans (congrFun (S.synchronized i) n)⟩⟩
  let a := (O.enum p).symm xp
  obtain ⟨y,hy⟩ := (T i).has_child x
  have he : O.enum p a = xp := (O.enum p).apply_symm_apply xp
  let v : O.Child p a := by
    change T.ChildAt (O.enum p a)
    rw [he]
    exact ⟨y,hy⟩
  let z := (O.toLevelEvolution B).target p a v
  apply Finset.card_pos.mpr
  refine ⟨z,(O.mem_boundaryRootSet B p _ z).2 ?_⟩
  refine ⟨a,?_,v,rfl⟩
  rw [he]
  exact hx

/-- A candidate's new level in a finite protected refinement is one of
the retained tail levels, not one of the frozen prefix levels. -/
theorem protectedStep_finite_level (U S : StrongVectorSubtree T) (s n k : ℕ)
    (K : ℕ → ℕ) (hU : U.levels = ProtectedInitialLevels.levels s K)
    (hprev : s ≤ S.levels (n+1))
    (hsub : ∀ i, (S.coordinate i).sourceLevel (n+1) ⊆ (U.coordinate i).initialPart (s+k)) :
    ∃ q < k, S.levels (n+1) = s + K q := by
  let i : Fin d := ⟨0,S.dimension_pos⟩
  obtain ⟨x,hx⟩ := (S.coordinate i).sourceLevel_nonempty (n+1)
  obtain ⟨_,j,hj,hlev⟩ := hsub i hx
  have he : S.levels (n+1) = U.levels j :=
    ((congrFun (S.synchronized i) (n+1)).symm.trans hx.2.symm).trans
      (hlev.trans (congrFun (U.synchronized i) j))
  have hj' : s ≤ j := by
    by_contra hn
    have h := ProtectedInitialLevels.levels_before s K (show j < s by omega)
    rw [hU,h] at he
    omega
  let q := j-s
  have hq : q < k := by dsimp [q]; omega
  have hjq : j = s+q := by dsimp [q]; omega
  refine ⟨q,hq,?_⟩
  rw [he,hU,hjq,ProtectedInitialLevels.levels_tail]

/-- The same level identification for an infinite protected refinement. -/
theorem protectedStep_infinite_level (U S : StrongVectorSubtree T) (s n : ℕ)
    (K : ℕ → ℕ) (hU : U.levels = ProtectedInitialLevels.levels s K)
    (hprev : s ≤ S.levels (n+1))
    (hsub : ∀ i, (S.coordinate i).sourceLevel (n+1) ⊆ (U.coordinate i).carrier) :
    ∃ q, S.levels (n+1) = s + K q := by
  let i : Fin d := ⟨0,S.dimension_pos⟩
  obtain ⟨x,hx⟩ := (S.coordinate i).sourceLevel_nonempty (n+1)
  obtain ⟨j,hlev⟩ := (U.coordinate i).carrier_levels x (hsub i hx)
  have he : S.levels (n+1) = U.levels j :=
    ((congrFun (S.synchronized i) (n+1)).symm.trans hx.2.symm).trans
      (hlev.trans (congrFun (U.synchronized i) j))
  have hj' : s ≤ j := by
    by_contra hn
    have h := ProtectedInitialLevels.levels_before s K (show j < s by omega)
    rw [hU,h] at he
    omega
  let q := j-s
  have hjq : j = s+q := by dsimp [q]; omega
  refine ⟨q,?_⟩
  rw [he,hU,hjq,ProtectedInitialLevels.levels_tail]

variable (p : ℕ) (Z : ∀ i, Set (T i))
local notation "X" => O.boundaryRootSet B p Z
local notation "M" => O.rootSetConeModel B (p+1) X
local notation "A" => (M).ordered.singletonEdges (M).boringSystem

/-- A good cone tuple encodes the whole actual next source level of
an intrinsic extension. -/
def StrongStepIn (S : StrongVectorSubtree T) (n k : ℕ)
    (C : Finset ((goodForest A).ProductLevel k)) : Prop :=
  ∃ w ∈ C, ∀ z : Fin (O.width (p+1+k)),
    (O.enum (p+1+k) z).2.1 ∈ (S.coordinate (O.enum (p+1+k) z).1).sourceLevel (n+1) ↔
      ∃ i : Fin (X).card, O.rootSetGoodValue B (p+1) X k w i = O.enum (p+1+k) z

/-- Finite-height conclusion in terms of actual one-step approximations.
Only the next source level must lie in the finite restriction of U. -/
theorem protectedDensity_finite_readout (hI : ∀ j, (B j).Independent)
    (U : StrongVectorSubtree T) (K : ℕ → ℕ) (k : ℕ)
    (hU : U.levels = ProtectedInitialLevels.levels (p+1) K)
    (C : ∀ l, Finset ((goodForest A).ProductLevel l))
    (hgood : ∀ q < k, O.ProtectedDensityAt B (p+1) X U (K q) (C (K q))) :
    ∀ (S : StrongVectorSubtree T) (n : ℕ),
      O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono →
      S.levels n = p → (∀ i, (S.coordinate i).sourceLevel n = Z i) →
      (∀ i, (S.coordinate i).sourceLevel (n+1) ⊆ (U.coordinate i).initialPart (p+1+k)) →
      ∃ q < k, S.levels (n+1) = p+1+K q ∧ O.StrongStepIn B p Z S n (K q) (C (K q)) := by
  intro S n hS hp hZ hsub
  have hprev : p+1 ≤ S.levels (n+1) := by
    have hh : S.levels n < S.levels (n+1) := S.levels_strictMono (Nat.lt_succ_self n)
    omega
  obtain ⟨q,hq,he⟩ := protectedStep_finite_level U S (p+1) n k K hU hprev hsub
  refine ⟨q,hq,he,?_⟩
  exact O.protectedDensityAt_strongStep B hI p Z U S n (K q) hS hp hZ he.symm
    (C (K q)) (hgood q hq) (fun i _ hx => (hsub i hx).1)

/-- Infinite-height counterpart: every actual one-step approximation
inside U has the whole new level read by a dense cone tuple. -/
theorem protectedDensity_infinite_readout (hI : ∀ j, (B j).Independent)
    (U : StrongVectorSubtree T) (K : ℕ → ℕ)
    (hU : U.levels = ProtectedInitialLevels.levels (p+1) K)
    (C : ∀ l, Finset ((goodForest A).ProductLevel l))
    (hgood : ∀ q, O.ProtectedDensityAt B (p+1) X U (K q) (C (K q))) :
    ∀ (S : StrongVectorSubtree T) (n : ℕ),
      O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono →
      S.levels n = p → (∀ i, (S.coordinate i).sourceLevel n = Z i) →
      (∀ i, (S.coordinate i).sourceLevel (n+1) ⊆ (U.coordinate i).carrier) →
      ∃ q, S.levels (n+1) = p+1+K q ∧ O.StrongStepIn B p Z S n (K q) (C (K q)) := by
  intro S n hS hp hZ hsub
  have hprev : p+1 ≤ S.levels (n+1) := by
    have hh : S.levels n < S.levels (n+1) := S.levels_strictMono (Nat.lt_succ_self n)
    omega
  obtain ⟨q,he⟩ := protectedStep_infinite_level U S (p+1) n K hU hprev hsub
  refine ⟨q,he,?_⟩
  exact O.protectedDensityAt_strongStep B hI p Z U S n (K q) hS hp hZ he.symm
    (C (K q)) (hgood q) hsub

/-- At the original quantitative bound, all intrinsic strong one-step
extensions of the fixed nonempty prefix in the finite refinement are
in the desired dense family (encoded by their full new source levels). -/
theorem protectedDensity_finite_intrinsic (hd : 0 < d) (hX : 0 < (X).card)
    (hI : ∀ j, (B j).Independent)
    (b : Fin (X).card → ℕ) (hb : ∀ i, 0 < b i)
    (hbranch : ForestBranchingBound (goodForest A) b)
    (k : ℕ) (hk : 0 < k) (J : Finset ℕ)
    (C : ∀ l, Finset ((goodForest A).ProductLevel l))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ l ∈ J, ε ≤ walkDensity (productParent (goodForest A)) (fun _ => 1) l (C l))
    (hR : densityHLBound b k ε ≤ J.card) :
    ∃ (U : StrongVectorSubtree T) (K : ℕ → ℕ), StrictMono K ∧
      U.levels = ProtectedInitialLevels.levels (p+1) K ∧
      O.BoringStrongProduct B U.coordinate U.levels U.synchronized U.levels_strictMono ∧
      (∀ i, r (p+1) (U.coordinate i) = r (p+1) (identityStrongSubtree (T i))) ∧
      (∀ q < k, K q ∈ J) ∧
      ∀ (S : StrongVectorSubtree T) (n : ℕ),
        O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono →
        S.levels n = p → (∀ i, (S.coordinate i).sourceLevel n = Z i) →
        (∀ i, (S.coordinate i).sourceLevel (n+1) ⊆ (U.coordinate i).initialPart (p+1+k)) →
        ∃ q < k, S.levels (n+1) = p+1+K q ∧ O.StrongStepIn B p Z S n (K q) (C (K q)) := by
  obtain ⟨U,K,hK,hU,hbor,hpre,hgood⟩ := O.protectedDensity_finite B (p+1) X hd hX hI b hb hbranch k hk J C hε hε' hden hR
  exact ⟨U,K,hK,hU,hbor,hpre,fun q hq => (hgood q hq).1,
    O.protectedDensity_finite_readout B p Z hI U K k hU C (fun q hq => (hgood q hq).2)⟩

/-- Infinite protected density for actual intrinsic one-step extensions. -/
theorem protectedDensity_infinite_intrinsic (hd : 0 < d) (hX : 0 < (X).card)
    (hI : ∀ j, (B j).Independent)
    (b : Fin (X).card → ℕ) (hb : ∀ i, 0 < b i)
    (hbranch : ForestBranchingBound (goodForest A) b)
    (J : Set ℕ) (hJ : J.Infinite)
    (C : ∀ l, Finset ((goodForest A).ProductLevel l))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ l ∈ J, ε ≤ walkDensity (productParent (goodForest A)) (fun _ => 1) l (C l)) :
    ∃ (U : StrongVectorSubtree T) (K : ℕ → ℕ), StrictMono K ∧
      U.levels = ProtectedInitialLevels.levels (p+1) K ∧
      O.BoringStrongProduct B U.coordinate U.levels U.synchronized U.levels_strictMono ∧
      (∀ i, r (p+1) (U.coordinate i) = r (p+1) (identityStrongSubtree (T i))) ∧
      (∀ q, K q ∈ J) ∧
      ∀ (S : StrongVectorSubtree T) (n : ℕ),
        O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono →
        S.levels n = p → (∀ i, (S.coordinate i).sourceLevel n = Z i) →
        (∀ i, (S.coordinate i).sourceLevel (n+1) ⊆ (U.coordinate i).carrier) →
        ∃ q, S.levels (n+1) = p+1+K q ∧ O.StrongStepIn B p Z S n (K q) (C (K q)) := by
  obtain ⟨U,K,hK,hU,hbor,hpre,hgood⟩ := O.protectedDensity_infinite B (p+1) X hd hX hI b hb hbranch J hJ C hε hε' hden
  exact ⟨U,K,hK,hU,hbor,hpre,fun q => (hgood q).1,
    O.protectedDensity_infinite_readout B p Z hI U K hU C (fun q => (hgood q).2)⟩

/-- Finite-height intrinsic refinement on infinitely many dense levels. -/
theorem protectedDensity_finite_intrinsic_infinite_levels (hd : 0 < d) (hX : 0 < (X).card)
    (hI : ∀ j, (B j).Independent)
    (b : Fin (X).card → ℕ) (hb : ∀ i, 0 < b i)
    (hbranch : ForestBranchingBound (goodForest A) b)
    (k : ℕ) (hk : 0 < k) (J : Set ℕ) (hJ : J.Infinite)
    (C : ∀ l, Finset ((goodForest A).ProductLevel l))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ l ∈ J, ε ≤ walkDensity (productParent (goodForest A)) (fun _ => 1) l (C l))
    :
    ∃ (U : StrongVectorSubtree T) (K : ℕ → ℕ), StrictMono K ∧
      U.levels = ProtectedInitialLevels.levels (p+1) K ∧
      O.BoringStrongProduct B U.coordinate U.levels U.synchronized U.levels_strictMono ∧
      (∀ i, r (p+1) (U.coordinate i) = r (p+1) (identityStrongSubtree (T i))) ∧
      (∀ q < k, K q ∈ J) ∧
      ∀ (S : StrongVectorSubtree T) (n : ℕ),
        O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono →
        S.levels n = p → (∀ i, (S.coordinate i).sourceLevel n = Z i) →
        (∀ i, (S.coordinate i).sourceLevel (n+1) ⊆ (U.coordinate i).initialPart (p+1+k)) →
        ∃ q < k, S.levels (n+1) = p+1+K q ∧ O.StrongStepIn B p Z S n (K q) (C (K q)) := by
  obtain ⟨U,K,hK,hU,hbor,hpre,hgood⟩ := O.protectedDensity_finite_infinite_levels B (p+1) X hd hX hI b hb hbranch k hk J hJ C hε hε' hden
  exact ⟨U,K,hK,hU,hbor,hpre,fun q hq => (hgood q hq).1,
    O.protectedDensity_finite_readout B p Z hI U K k hU C (fun q hq => (hgood q hq).2)⟩


end OrderedForest
end BoringMilliken
