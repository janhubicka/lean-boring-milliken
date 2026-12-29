import BoringMilliken.EmptyStrongStepEquiv

/-! # Density on the one-level approximations of the empty prefix -/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (hd : 0<d) (hI : ∀ j, (B j).Independent)
local notation "A" => O.singletonEdges B

noncomputable def strongRootTupleFamily (l : ℕ)
    (D : Finset (O.StrongRootApproxAt B l)) : Finset ((goodForest A).ProductLevel l) :=
  D.map (O.strongRootEquiv B hd hI l).symm.toEmbedding

noncomputable def strongRootDensity (l : ℕ)
    (D : Finset (O.StrongRootApproxAt B l)) : ℝ :=
  walkDensity (productParent (goodForest A)) (fun _ => 1) l
    (O.strongRootTupleFamily B hd hI l D)

theorem strongRootApprox_mem_of_readout (S : O.BoringStrongPoint B) (l : ℕ)
    (hl : S.val.levels 0 = l) (D : Finset (O.StrongRootApproxAt B l))
    (hread : O.StrongRootIn B S.val l (O.strongRootTupleFamily B hd hI l D)) :
    ∃ a ∈ D, a.val = S.approx 1 := by
  obtain ⟨w,hw,himage⟩ := hread
  obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hw
  change (O.strongRootEquiv B hd hI l).symm a = w at he
  let u : O.StrongRootApproxAt B l := ⟨S.approx 1,S,hl,rfl⟩
  have hU : O.StrongRootReads B l u w := by
    intro i
    change (w i).val.val ∈ (S.val.coordinate i).initialPart 1
    rw [himage i]
    apply (S.val.coordinate i).sourceLevel_subset_initialPart (n:=0) (m:=1) (by omega)
    rw [(S.val.coordinate i).sourceLevel_zero_eq_singleton]
    rfl
  have he' : (O.strongRootEquiv B hd hI l) w = a := by
    rw [← he,Equiv.apply_symm_apply]
  have hA : O.StrongRootReads B l (O.strongRootEquiv B hd hI l w) w :=
    Classical.choose_spec (O.strongRootReads_exists_approx B hd hI l w)
  rw [he'] at hA
  have hua := O.strongRootReads_approx_unique B l u a w hU hA
  exact ⟨a,ha,(congrArg Subtype.val hua).symm⟩

/-- Exact finite density conclusion for actual one-level
strong approximations of the empty prefix. -/
theorem strongRootApproximationDensity_finite
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound (goodForest A) b)
    (k : ℕ) (hk : 0 < k) (L : Finset ℕ)
    (D : ∀ l, Finset (O.StrongRootApproxAt B l))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ l ∈ L, ε ≤ O.strongRootDensity B hd hI l (D l))
    (hR : densityHLBound b k ε ≤ L.card) :
    ∃ Q : StrongVectorSubtree T, O.BoringStrongProduct B Q.coordinate Q.levels Q.synchronized Q.levels_strictMono ∧
      (∀ q < k, Q.levels q ∈ L) ∧
      ∀ S : O.BoringStrongPoint B,
        (∀ i, (S.val.coordinate i).initialPart 1 ⊆ (Q.coordinate i).initialPart k) →
        ∃ q < k, ∃ a ∈ D (Q.levels q), a.val = S.approx 1 := by
  let C := fun l => O.strongRootTupleFamily B hd hI l (D l)
  obtain ⟨Q,hQ,hL',hgood⟩ := O.finite_ordered_independent_densityHL_empty_prefix B hI hd b hb hbranch k hk L C hε hε' hden hR
  refine ⟨Q,hQ,hL',?_⟩
  intro S hsub
  obtain ⟨q,hq,hl,hr⟩ := hgood S.val S.property (fun i => hsub i
    ((S.val.coordinate i).sourceLevel_subset_initialPart (n:=0) (m:=1) (by omega)
      (by rw [(S.val.coordinate i).sourceLevel_zero_eq_singleton]; rfl)))
  exact ⟨q,hq,O.strongRootApprox_mem_of_readout B hd hI S (Q.levels q) hl (D (Q.levels q)) hr⟩

/-- Exact infinite density conclusion for actual one-level
strong approximations of the empty prefix. -/
theorem strongRootApproximationDensity_infinite
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound (goodForest A) b)
    (L : Set ℕ) (hL : L.Infinite)
    (D : ∀ l, Finset (O.StrongRootApproxAt B l))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ l ∈ L, ε ≤ O.strongRootDensity B hd hI l (D l)) :
    ∃ Q : StrongVectorSubtree T, O.BoringStrongProduct B Q.coordinate Q.levels Q.synchronized Q.levels_strictMono ∧
      (∀ q, Q.levels q ∈ L) ∧
      ∀ S : O.BoringStrongPoint B,
        (∀ i, (S.val.coordinate i).initialPart 1 ⊆ (Q.coordinate i).carrier) →
        ∃ q, ∃ a ∈ D (Q.levels q), a.val = S.approx 1 := by
  let C := fun l => O.strongRootTupleFamily B hd hI l (D l)
  obtain ⟨Q,hQ,hL',hgood⟩ := O.infinite_ordered_independent_densityHL_empty_prefix B hI hd b hb hbranch L hL C hε hε' hden
  refine ⟨Q,hQ,hL',?_⟩
  intro S hsub
  obtain ⟨q,hl,hr⟩ := hgood S.val S.property (fun i => hsub i
    ((S.val.coordinate i).sourceLevel_subset_initialPart (n:=0) (m:=1) (by omega)
      (by rw [(S.val.coordinate i).sourceLevel_zero_eq_singleton]; rfl)))
  exact ⟨q,O.strongRootApprox_mem_of_readout B hd hI S (Q.levels q) hl (D (Q.levels q)) hr⟩

/-- Exact finite infinite levels density conclusion for actual one-level
strong approximations of the empty prefix. -/
theorem strongRootApproximationDensity_finite_infinite_levels
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound (goodForest A) b)
    (k : ℕ) (hk : 0 < k) (L : Set ℕ) (hL : L.Infinite)
    (D : ∀ l, Finset (O.StrongRootApproxAt B l))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ l ∈ L, ε ≤ O.strongRootDensity B hd hI l (D l)) :
    ∃ Q : StrongVectorSubtree T, O.BoringStrongProduct B Q.coordinate Q.levels Q.synchronized Q.levels_strictMono ∧
      (∀ q < k, Q.levels q ∈ L) ∧
      ∀ S : O.BoringStrongPoint B,
        (∀ i, (S.val.coordinate i).initialPart 1 ⊆ (Q.coordinate i).initialPart k) →
        ∃ q < k, ∃ a ∈ D (Q.levels q), a.val = S.approx 1 := by
  let C := fun l => O.strongRootTupleFamily B hd hI l (D l)
  obtain ⟨Q,hQ,hL',hgood⟩ := O.finite_ordered_independent_densityHL_infinite_levels_empty_prefix B hI hd b hb hbranch k hk L hL C hε hε' hden
  refine ⟨Q,hQ,hL',?_⟩
  intro S hsub
  obtain ⟨q,hq,hl,hr⟩ := hgood S.val S.property (fun i => hsub i
    ((S.val.coordinate i).sourceLevel_subset_initialPart (n:=0) (m:=1) (by omega)
      (by rw [(S.val.coordinate i).sourceLevel_zero_eq_singleton]; rfl)))
  exact ⟨q,hq,O.strongRootApprox_mem_of_readout B hd hI S (Q.levels q) hl (D (Q.levels q)) hr⟩

end OrderedForest
end BoringMilliken
