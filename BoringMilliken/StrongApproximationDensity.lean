import BoringMilliken.StrongStepEquiv

/-! # Density on the actual finite approximations

The density of a family of finite one-step strong approximations is
defined via the explicit bijection with good cone tuples; the conclusion
is containment of the approximations themselves, not merely a readout.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (hI : ∀ j, (B j).Independent) (S : O.BoringStrongPoint B) (n : ℕ)
set_option quotPrecheck false
local notation "p" => S.val.levels n
local notation "Z" => (fun i => (S.val.coordinate i).sourceLevel n)
local notation "X" => O.boundaryRootSet B p Z
local notation "M" => O.rootSetConeModel B (p+1) X
local notation "A" => (M).ordered.singletonEdges (M).boringSystem

/-- Transport a finite family of actual one-step approximations to
its good tuple family. -/
noncomputable def strongStepTupleFamily (l : ℕ)
    (D : Finset (O.StrongStepApproxAt B S n l)) : Finset (O.StrongStepTuple B S n l) :=
  D.map (O.strongStepEquiv B hI S n l).symm.toEmbedding

/-- Density of a family of actual one-step approximations at the
specified relative tail level, using the manuscript's walk density. -/
noncomputable def strongStepDensity (l : ℕ)
    (D : Finset (O.StrongStepApproxAt B S n l)) : ℝ :=
  walkDensity (productParent (goodForest A)) (fun _ => 1) l
    (O.strongStepTupleFamily B hI S n l D)

/-- The exact next-level readout entails membership of the finite one-step
approximation in the original family. -/
theorem strongStepApprox_mem_of_readout (U : O.BoringStrongPoint B) (l : ℕ)
    (hp : U.approx (n+1) = S.approx (n+1)) (hl : U.val.levels (n+1) = p+1+l)
    (D : Finset (O.StrongStepApproxAt B S n l))
    (hread : O.StrongStepIn B p Z U.val n l (O.strongStepTupleFamily B hI S n l D)) :
    ∃ a ∈ D, a.val = U.approx (n+2) := by
  obtain ⟨w,hw,himage⟩ := hread
  obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hw
  change (O.strongStepEquiv B hI S n l).symm a = w at he
  let u : O.StrongStepApproxAt B S n l := ⟨U.approx (n+2),U,hp,hl,rfl⟩
  have hU : O.StrongStepReads B S n l u w := by
    intro z
    constructor
    · intro hz
      have hm : (O.enum (p+1+l) z).2.1 ∈
          (U.val.coordinate (O.enum (p+1+l) z).1).initialPart (n+2) := hz
      apply (himage z).1
      exact ⟨hm.1,((O.enum (p+1+l) z).2.2.trans hl.symm).trans
        (congrFun (U.val.synchronized _) (n+1)).symm⟩
    · intro hz
      exact (U.val.coordinate _).sourceLevel_subset_initialPart
        (n:=n+1) (m:=n+2) (by omega) ((himage z).2 hz)
  have he' : (O.strongStepEquiv B hI S n l) w = a := by
    rw [← he,Equiv.apply_symm_apply]
  have hA := O.strongStepEquiv_reads B hI S n l w
  rw [he'] at hA
  have hua := O.strongStepReads_approx_unique B S n l u a w hU hA
  exact ⟨a,ha,(congrArg Subtype.val hua).symm⟩

/-- The finite-height density theorem for families of actual finite
strong one-step approximations, at the original quantitative bound. -/
theorem strongApproximationDensity_finite
    (b : Fin (X).card → ℕ) (hb : ∀ i, 0 < b i)
    (hbranch : ForestBranchingBound (goodForest A) b)
    (k : ℕ) (hk : 0 < k) (J : Finset ℕ)
    (D : ∀ l, Finset (O.StrongStepApproxAt B S n l))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ l ∈ J, ε ≤ O.strongStepDensity B hI S n l (D l))
    (hR : densityHLBound b k ε ≤ J.card) :
    ∃ (U : StrongVectorSubtree T) (K : ℕ → ℕ), StrictMono K ∧
      U.levels = ProtectedInitialLevels.levels (p+1) K ∧
      O.BoringStrongProduct B U.coordinate U.levels U.synchronized U.levels_strictMono ∧
      (∀ i, r (p+1) (U.coordinate i) = r (p+1) (identityStrongSubtree (T i))) ∧
      (∀ q < k, K q ∈ J) ∧
      ∀ V : O.BoringStrongPoint B,
        V.approx (n+1) = S.approx (n+1) →
        (∀ i, (V.val.coordinate i).initialPart (n+2) ⊆ (U.coordinate i).initialPart (p+1+k)) →
        ∃ q < k, ∃ a ∈ D (K q), a.val = V.approx (n+2) := by
  let C := fun l => O.strongStepTupleFamily B hI S n l (D l)
  obtain ⟨U,K,hK,hU,hbor,hpre,hJ,hgood⟩ := O.protectedDensity_finite_intrinsic B p Z
    S.val.dimension_pos (O.boundaryRootSet_positive B S.val n) hI b hb hbranch k hk J C hε hε' hden hR
  refine ⟨U,K,hK,hU,hbor,hpre,hJ,?_⟩
  intro V hV hsub
  obtain ⟨q,hq,hl,hr⟩ := hgood V.val n V.property
    (O.boringApprox_level_eq B V S (n+1) n hV (by omega))
    (fun i => O.boringApprox_sourceLevel_eq B V S (n+1) n hV (by omega) i)
    (fun i x hx => hsub i ((V.val.coordinate i).sourceLevel_subset_initialPart
      (n:=n+1) (m:=n+2) (by omega) hx))
  exact ⟨q,hq,O.strongStepApprox_mem_of_readout B hI S n V (K q) hV hl (D (K q)) hr⟩

/-- Infinite-height density for actual finite one-step approximations. -/
theorem strongApproximationDensity_infinite
    (b : Fin (X).card → ℕ) (hb : ∀ i, 0 < b i)
    (hbranch : ForestBranchingBound (goodForest A) b)
    (J : Set ℕ) (hJ : J.Infinite)
    (D : ∀ l, Finset (O.StrongStepApproxAt B S n l))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ l ∈ J, ε ≤ O.strongStepDensity B hI S n l (D l)) :
    ∃ (U : StrongVectorSubtree T) (K : ℕ → ℕ), StrictMono K ∧
      U.levels = ProtectedInitialLevels.levels (p+1) K ∧
      O.BoringStrongProduct B U.coordinate U.levels U.synchronized U.levels_strictMono ∧
      (∀ i, r (p+1) (U.coordinate i) = r (p+1) (identityStrongSubtree (T i))) ∧
      (∀ q, K q ∈ J) ∧
      ∀ V : O.BoringStrongPoint B,
        V.approx (n+1) = S.approx (n+1) →
        (∀ i, (V.val.coordinate i).initialPart (n+2) ⊆ (U.coordinate i).carrier) →
        ∃ q, ∃ a ∈ D (K q), a.val = V.approx (n+2) := by
  let C := fun l => O.strongStepTupleFamily B hI S n l (D l)
  obtain ⟨U,K,hK,hU,hbor,hpre,hJ',hgood⟩ := O.protectedDensity_infinite_intrinsic B p Z
    S.val.dimension_pos (O.boundaryRootSet_positive B S.val n) hI b hb hbranch J hJ C hε hε' hden
  refine ⟨U,K,hK,hU,hbor,hpre,hJ',?_⟩
  intro V hV hsub
  obtain ⟨q,hl,hr⟩ := hgood V.val n V.property
    (O.boringApprox_level_eq B V S (n+1) n hV (by omega))
    (fun i => O.boringApprox_sourceLevel_eq B V S (n+1) n hV (by omega) i)
    (fun i x hx => hsub i ((V.val.coordinate i).sourceLevel_subset_initialPart
      (n:=n+1) (m:=n+2) (by omega) hx))
  exact ⟨q,O.strongStepApprox_mem_of_readout B hI S n V (K q) hV hl (D (K q)) hr⟩

/-- A finite-height selection on an infinite set of dense levels. -/
theorem strongApproximationDensity_finite_infinite_levels
    (b : Fin (X).card → ℕ) (hb : ∀ i, 0 < b i)
    (hbranch : ForestBranchingBound (goodForest A) b)
    (k : ℕ) (hk : 0 < k) (J : Set ℕ) (hJ : J.Infinite)
    (D : ∀ l, Finset (O.StrongStepApproxAt B S n l))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ l ∈ J, ε ≤ O.strongStepDensity B hI S n l (D l)) :
    ∃ (U : StrongVectorSubtree T) (K : ℕ → ℕ), StrictMono K ∧
      U.levels = ProtectedInitialLevels.levels (p+1) K ∧
      O.BoringStrongProduct B U.coordinate U.levels U.synchronized U.levels_strictMono ∧
      (∀ i, r (p+1) (U.coordinate i) = r (p+1) (identityStrongSubtree (T i))) ∧
      (∀ q < k, K q ∈ J) ∧
      ∀ V : O.BoringStrongPoint B,
        V.approx (n+1) = S.approx (n+1) →
        (∀ i, (V.val.coordinate i).initialPart (n+2) ⊆ (U.coordinate i).initialPart (p+1+k)) →
        ∃ q < k, ∃ a ∈ D (K q), a.val = V.approx (n+2) := by
  let C := fun l => O.strongStepTupleFamily B hI S n l (D l)
  obtain ⟨U,K,hK,hU,hbor,hpre,hJ',hgood⟩ := O.protectedDensity_finite_intrinsic_infinite_levels B p Z
    S.val.dimension_pos (O.boundaryRootSet_positive B S.val n) hI b hb hbranch k hk J hJ C hε hε' hden
  refine ⟨U,K,hK,hU,hbor,hpre,hJ',?_⟩
  intro V hV hsub
  obtain ⟨q,hq,hl,hr⟩ := hgood V.val n V.property
    (O.boringApprox_level_eq B V S (n+1) n hV (by omega))
    (fun i => O.boringApprox_sourceLevel_eq B V S (n+1) n hV (by omega) i)
    (fun i x hx => hsub i ((V.val.coordinate i).sourceLevel_subset_initialPart
      (n:=n+1) (m:=n+2) (by omega) hx))
  exact ⟨q,hq,O.strongStepApprox_mem_of_readout B hI S n V (K q) hV hl (D (K q)) hr⟩

end OrderedForest
end BoringMilliken
