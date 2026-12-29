import BoringMilliken.SchemeDensityFinite

/-! # Density on scheme approximation families

The context fixes a prefix and a tail of an ambient scheme. The selected
good forest and its map to actual one-step approximations are internal to
the density construction. Clients specify an event in the approximation
space, rather than a family of tuple events and a separate readout proof.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree Density

variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Data for a protected one-level extension of a finite scheme in an
ambient full scheme. The two cuts must agree. -/
structure SchemeDensityContext (n m : ℕ) where
  initial : (O.schemeApproximationSystem B).Approx n
  ambient : (O.schemeApproximationSystem B).Point
  cut_eq : initial.cut = (ambient.block m).source
  compatible : initial.RangeSubscheme (ambient.approx m)
  independent : ∀ j, (B j).Independent
  dimension_pos : 0 < d

namespace SchemeDensityContext
variable {O B} {n m : ℕ} (C : O.SchemeDensityContext B n m)
set_option quotPrecheck false
local notation "a" => C.initial
local notation "f" => C.ambient
local notation "s" => (a).cut
local notation "A" => O.allLevelConeModel B s
local notation "p" => (f).rebaseTail m s C.cut_eq
local notation "R" => selectedStrongOrdered ((A).ordered) (A).boringSystem (p).projection (p).levels (p).projection_levels (p).levels_strict
local notation "E" => selectedStrongBoringSystem ((A).ordered) (A).boringSystem (p).projection (p).levels (p).projection_levels (p).levels_strict

/-- The good forest of the rebased, selected tail. Its coordinates are
the nodes at the cut, not the coordinates of the original forest. -/
noncomputable abbrev forest : Forest (O.width s) :=
  goodForest ((R).singletonEdges E)

/-- Uniform coordinate-wise branching bounds for the good tail. -/
abbrev BranchingBound (b : Fin (O.width s) → ℕ) : Prop :=
  ForestBranchingBound C.forest b

/-- The relative level of the j-th block of the selected tail. -/
noncomputable abbrev tailLevel (j : ℕ) : ℕ := (p).levels j

/-- The good tuple equivalence within the selected tail. -/
noncomputable abbrev tupleEquiv (j : ℕ) :
    C.forest.ProductLevel j ≃ (R).BoringProductTuple E j :=
  (R).goodProductEquiv E ((A).ordered.selectedStrongBoringSystem_independent (A).boringSystem
    (O.allLevelConeModel_independent B C.independent s) (p).projection (p).levels
    (p).projection_levels (p).levels_strict) j

/-- View the selected good tuple in the original cone forest. -/
noncomputable abbrev ambientTuple (j : ℕ) (w : C.forest.ProductLevel j) :
    (A).ordered.BoringProductTuple (A).boringSystem (C.tailLevel j) :=
  (A).ordered.selectedProductLift (A).boringSystem (p).projection (p).levels
    (p).projection_levels (p).levels_strict (p).projection_boring j (C.tupleEquiv j w)

/-- Read a good tuple as an actual one-step scheme approximation. -/
noncomputable def readout (j : ℕ) (w : C.forest.ProductLevel j) :
    (O.schemeApproximationSystem B).Approx (n+1) :=
  (a).tupleOneStep s rfl (C.tailLevel j) (C.ambientTuple j w)

/-- Every good tuple is a genuine one-step approximation below the ambient scheme. -/
theorem readout_mem (j : ℕ) (w : C.forest.ProductLevel j) :
    C.readout j w ∈ (O.schemeApproximationSystem B).oneStepApproximations a f := by
  let v := C.ambientTuple j w
  have hv (i : Fin (O.width s)) : (v.1 i).1 ∈ ((p).projection i).carrier := by
    change ((C.ambientTuple j w).1 i).1 ∈ _
    rw [show ((C.ambientTuple j w).1 i).1 =
      StrongComposition.value ((p).projection i) (((C.tupleEquiv j) w).1 i).1 from
      (A).ordered.selectedProductLift_value (A).boringSystem (p).projection (p).levels
        (p).projection_levels (p).levels_strict (p).projection_boring j (C.tupleEquiv j w) i]
    exact StrongComposition.value_mem _ _
  obtain ⟨g,hg,hg0⟩ := (p).exists_relative_rootBlock (C.tailLevel j) j rfl v hv
  apply ((a).oneStep_iff_tail f C.compatible rfl C.cut_eq _).2
  refine ⟨g,hg,?_⟩
  apply (a).graft_oneStep_eq rfl
  change g.block 0 = ((FiniteScheme.singleRoot (FullExtensionMap.ofRootProduct v)).extend).block 0
  rw [hg0]
  rfl

/-- Every genuine one-step approximation below the ambient scheme is
read from a good tuple on some selected tail level. -/
theorem readout_surjective (b : (O.schemeApproximationSystem B).Approx (n+1))
    (hb : b ∈ (O.schemeApproximationSystem B).oneStepApproximations a f) :
    ∃ j w, C.readout j w = b := by
  obtain ⟨q,hq,hbq⟩ := ((a).oneStep_iff_tail f C.compatible rfl C.cut_eq b).1 hb
  have ht := ((a).tupleOneStep_eq_graft s rfl q).trans hbq
  let v := q.rootMap.rootProduct
  obtain ⟨j,hj⟩ := hq.levels 0
  have hj' : q.levels 0 = C.tailLevel j := hj
  let v' : (A).ordered.BoringProductTuple (A).boringSystem (C.tailLevel j) := hj' ▸ v
  have hv' (i : Fin (O.width s)) : (v'.1 i).1 ∈ ((p).projection i).carrier := by
    have hcst : (v'.1 i).1 = (v.1 i).1 := by
      have aux {h k : Nat} (e : h = k)
          (t : (A).ordered.BoringProductTuple (A).boringSystem h) :
          (((e ▸ t : (A).ordered.BoringProductTuple (A).boringSystem k).1 i).1) = (t.1 i).1 := by
        cases e
        rfl
      exact aux hj' v
    rw [hcst]
    apply FullScheme.projection_mono hq i
    change (q.rootMap.rootProduct.1 i).1 ∈ _
    rw [← q.projection_root i]
    exact (q.projection i).root_mem
  obtain ⟨u,hu⟩ := (A).ordered.selectedProductLift_surjective (A).boringSystem
    (p).projection (p).levels (p).projection_levels (p).levels_strict
    (p).projection_boring j v' hv'
  refine ⟨j,(C.tupleEquiv j).symm u,?_⟩
  unfold readout
  have htu : C.ambientTuple j ((C.tupleEquiv j).symm u) = v' := by
    unfold ambientTuple
    rw [Equiv.apply_symm_apply]
    exact hu
  rw [htu]
  trans (a).tupleOneStep s rfl (q.levels 0) v
  · have aux {h k : Nat} (e : h = k)
        (t : (A).ordered.BoringProductTuple (A).boringSystem h) :
        (a).tupleOneStep s rfl k (e ▸ t) = (a).tupleOneStep s rfl h t := by
      cases e
      rfl
    exact aux hj' v
  · exact ht

/-- The last block of a readout is the full endpoint map of its
ambient cone tuple. -/
theorem readout_block (j : ℕ) (w : C.forest.ProductLevel j) :
    (C.readout j w).block ⟨n,Nat.lt_succ_self n⟩ =
      O.blockFromCones B s
        ⟨0,C.tailLevel j,FullExtensionMap.ofRootProduct (C.ambientTuple j w)⟩ := by
  unfold readout FiniteScheme.tupleOneStep
  change ((a).graftCones s rfl
    (FiniteScheme.singleRoot (FullExtensionMap.ofRootProduct (C.ambientTuple j w))).extend).block n = _
  let g := (FiniteScheme.singleRoot (FullExtensionMap.ofRootProduct (C.ambientTuple j w))).extend
  have he : (g.block 0) = (⟨0,C.tailLevel j,FullExtensionMap.ofRootProduct (C.ambientTuple j w)⟩ :
      (A).ordered.ExtensionBlock (A).boringSystem) := by
    exact (FiniteScheme.singleRoot (FullExtensionMap.ofRootProduct (C.ambientTuple j w))).extensionBlock_of_lt 0 (by omega)
  calc
    _ = O.blockFromCones B s (g.block 0) := by
      simpa only [Nat.add_zero] using ((a).graftCones_block_tail s rfl g 0)
    _ = _ := congrArg (O.blockFromCones B s) he


/-- At each level the readout identifies distinct good tuples with
distinct finite approximations. -/
theorem readout_injective (j : ℕ) : Function.Injective (C.readout j) := by
  intro w z h
  have he := congrArg (fun b : O.FiniteScheme B (n+1) => b.block ⟨n,Nat.lt_succ_self n⟩) h
  rw [C.readout_block,C.readout_block] at he
  have he' := O.blockFromCones_injective B s he
  have hm : FullExtensionMap.ofRootProduct (C.ambientTuple j w) =
      FullExtensionMap.ofRootProduct (C.ambientTuple j z) := by
    injection he'
  have hv : C.ambientTuple j w = C.ambientTuple j z := by
    have hh := congrArg FullExtensionMap.rootProduct hm
    simpa only [FullExtensionMap.rootProduct_ofRootProduct] using hh
  apply (C.tupleEquiv j).injective
  apply Subtype.ext
  funext i
  apply Subtype.ext
  apply StrongComposition.value_injective ((p).projection i)
  have hw := (A).ordered.selectedProductLift_value (A).boringSystem (p).projection (p).levels
    (p).projection_levels (p).levels_strict (p).projection_boring j (C.tupleEquiv j w) i
  have hz := (A).ordered.selectedProductLift_value (A).boringSystem (p).projection (p).levels
    (p).projection_levels (p).levels_strict (p).projection_boring j (C.tupleEquiv j z) i
  exact hw.symm.trans ((congrArg (fun t => (t.1 i).1) hv).trans hz)

/-- Different selected tail levels give different last levels. -/
theorem readout_level (j : ℕ) (w : C.forest.ProductLevel j) :
    ((C.readout j w).block ⟨n,Nat.lt_succ_self n⟩).finish = s + C.tailLevel j := by
  rw [C.readout_block,O.blockFromCones_finish]
  simp [ExtensionBlock.finish]

/-- The disjoint union of good level products is exactly the space of
one-step scheme extensions below the ambient scheme. -/
noncomputable def readoutEquiv :
    (Σ j, C.forest.ProductLevel j) ≃
      {b : (O.schemeApproximationSystem B).Approx (n+1) //
        b ∈ (O.schemeApproximationSystem B).oneStepApproximations a f} :=
  Equiv.ofBijective (fun z => ⟨C.readout z.1 z.2,C.readout_mem z.1 z.2⟩) (by
    constructor
    · rintro ⟨j,w⟩ ⟨k,z⟩ h
      have he := congrArg Subtype.val h
      have hl := congrArg (fun b : O.FiniteScheme B (n+1) =>
        (b.block ⟨n,Nat.lt_succ_self n⟩).finish) he
      rw [C.readout_level,C.readout_level] at hl
      have hjk : j = k := (p).levels_strict.injective (Nat.add_left_cancel hl)
      subst k
      exact congrArg (Sigma.mk j) (C.readout_injective j he)
    · intro b
      obtain ⟨j,w,hw⟩ := C.readout_surjective b.val b.property
      exact ⟨⟨j,w⟩,Subtype.ext hw⟩)

/-- The complete pullback of a scheme event to a good level product. -/
noncomputable def pullback (V : Set ((O.schemeApproximationSystem B).Approx (n+1)))
    (j : ℕ) : Finset (C.forest.ProductLevel j) := by
  classical
  exact Finset.univ.filter (fun w => C.readout j w ∈ V)

@[simp] theorem mem_pullback (V : Set ((O.schemeApproximationSystem B).Approx (n+1)))
    (j : ℕ) (w : C.forest.ProductLevel j) :
    w ∈ C.pullback V j ↔ C.readout j w ∈ V := by
  classical
  simp [pullback]

/-- Density of an event of actual one-step scheme approximations in the
uniform-successor walk on the selected good forest. -/
noncomputable def eventDensity (V : Set ((O.schemeApproximationSystem B).Approx (n+1)))
    (j : ℕ) : ℝ :=
  walkDensity (productParent C.forest) (fun _ => 1) j (C.pullback V j)

/-- The finite-height scheme density theorem, stated directly for an
event of one-step approximations. -/
theorem finite (V : Set ((O.schemeApproximationSystem B).Approx (n+1)))
    (b : Fin (O.width s) → ℕ) (hb : ∀ i, 0 < b i) (hbranch : C.BranchingBound b)
    (k : ℕ) (hk : 0 < k) (J : Finset ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ j ∈ J, ε ≤ C.eventDensity V j)
    (hR : densityHLBound b k ε ≤ J.card) :
    ∃ c, c ∈ (O.schemeApproximationSystem B).levelNeighborhood m f ∧
      (∀ a' : O.FiniteScheme B (n+1), a'.truncate n (Nat.le_succ n) = a →
        a'.RangeSubscheme (c.approx (m+k)) → a' ∈ V) ∧
      ∃ (hcCut : s = (c.block m).source) (K : ℕ → ℕ),
        StrictMono K ∧ (∀ j < k, K j ∈ J) ∧
        (c.rebaseTail m s hcCut).levels = C.tailLevel ∘ K :=
  O.schemeDensity_finite B a f C.cut_eq C.dimension_pos C.independent V b hb hbranch
    k hk J (C.pullback V) hε hε' hden hR (fun j w hw => (C.mem_pullback V j w).mp hw)

/-- The finite-height conclusion on infinitely many dense levels. -/
theorem finite_infinite_levels (V : Set ((O.schemeApproximationSystem B).Approx (n+1)))
    (b : Fin (O.width s) → ℕ) (hb : ∀ i, 0 < b i) (hbranch : C.BranchingBound b)
    (k : ℕ) (hk : 0 < k) (J : Set ℕ) (hJ : J.Infinite)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ j ∈ J, ε ≤ C.eventDensity V j) :
    ∃ c, c ∈ (O.schemeApproximationSystem B).levelNeighborhood m f ∧
      (∀ a' : O.FiniteScheme B (n+1), a'.truncate n (Nat.le_succ n) = a →
        a'.RangeSubscheme (c.approx (m+k)) → a' ∈ V) ∧
      ∃ (hcCut : s = (c.block m).source) (K : ℕ → ℕ),
        StrictMono K ∧ (∀ j < k, K j ∈ J) ∧
        (c.rebaseTail m s hcCut).levels = C.tailLevel ∘ K :=
  O.schemeDensity_finite_infinite_levels B a f C.cut_eq C.dimension_pos C.independent
    V b hb hbranch k hk J hJ (C.pullback V) hε hε' hden
    (fun j w hw => (C.mem_pullback V j w).mp hw)

/-- The infinite-height conclusion on infinitely many dense levels. -/
theorem infinite (V : Set ((O.schemeApproximationSystem B).Approx (n+1)))
    (b : Fin (O.width s) → ℕ) (hb : ∀ i, 0 < b i) (hbranch : C.BranchingBound b)
    (J : Set ℕ) (hJ : J.Infinite)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ j ∈ J, ε ≤ C.eventDensity V j) :
    ∃ c, c ∈ (O.schemeApproximationSystem B).levelNeighborhood m f ∧
      (O.schemeApproximationSystem B).oneStepApproximations a c ⊆ V ∧
      ∃ (hcCut : s = (c.block m).source) (K : ℕ → ℕ),
        StrictMono K ∧ (∀ j, K j ∈ J) ∧
        (c.rebaseTail m s hcCut).levels = C.tailLevel ∘ K :=
  O.schemeDensity_infinite B a f C.cut_eq C.dimension_pos C.independent V b hb hbranch
    J hJ (C.pullback V) hε hε' hden (fun j w hw => (C.mem_pullback V j w).mp hw)

end SchemeDensityContext
end OrderedForest
end BoringMilliken
