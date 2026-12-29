import BoringMilliken.OrderedIndependentDensity

/-! # Intrinsic one-step density from the empty strong prefix -/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree Density
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
set_option quotPrecheck false
local notation "A" => O.singletonEdges B

/-- A good product tuple literally consists of the roots of the
one-level strong approximation. -/
def StrongRootIn (S : StrongVectorSubtree T) (n : ℕ)
    (C : Finset ((goodForest A).ProductLevel n)) : Prop :=
  ∃ w ∈ C, ∀ i, (w i).1.1 = (S.coordinate i).root

private theorem cast_root_value {k l : ℕ} (he : k=l)
    (v : O.BoringProductTuple B k) (i : Fin d) :
    (((he ▸ v : O.BoringProductTuple B l).1 i).1) = (v.1 i).1 := by
  cases he
  rfl

/-- The good tuple associated to a boring one-level approximation,
at the actual common ambient level. -/
theorem independentLevelGood_root (hI : ∀ j, (B j).Independent)
    (Q S : StrongVectorSubtree T) (q : ℕ)
    (hS : O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono)
    (he : S.levels 0 = Q.levels q) (hsub : ∀ i, (S.coordinate i).root ∈ (Q.coordinate i).carrier)
    (C : Finset ((goodForest A).ProductLevel (Q.levels q)))
    (hgood : IndependentLevelGood A Q q C) :
    O.StrongRootIn B S (Q.levels q) C := by
  let v0 : O.BoringProductTuple B (S.levels 0) :=
    ⟨strongRootProduct S.coordinate S.levels S.synchronized,
      (O.product_boring_iff_endpoint B _).2 hS.root_boring⟩
  let v : O.BoringProductTuple B (Q.levels q) := he ▸ v0
  let e := O.goodProductEquiv B hI (Q.levels q)
  let w := e.symm v
  have hw : e w = v := e.apply_symm_apply v
  have hroot (i : Fin d) : (w i).1.1 = (S.coordinate i).root := by
    exact (congrArg (fun z : O.BoringProductTuple B (Q.levels q) => (z.1 i).1) hw).trans
      (O.cast_root_value B he v0 i)
  refine ⟨w,hgood w ?_,hroot⟩
  intro i
  rw [hroot i]
  exact ⟨hsub i,((S.coordinate i).root_level.trans (congrFun (S.synchronized i) 0)).trans
    (he.trans (congrFun (Q.synchronized i) q).symm)⟩

/-- Every retained one-level approximation has its common level among
the finite first k levels, and its root tuple belongs to the event there. -/
theorem independentDensity_finite_root_readout (hI : ∀ j, (B j).Independent)
    (Q : StrongVectorSubtree T) (k : ℕ)
    (C : ∀ l, Finset ((goodForest A).ProductLevel l))
    (hgood : ∀ q < k, IndependentLevelGood A Q q (C (Q.levels q))) :
    ∀ S : StrongVectorSubtree T,
      O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono →
      (∀ i, (S.coordinate i).root ∈ (Q.coordinate i).initialPart k) →
      ∃ q < k, S.levels 0 = Q.levels q ∧ O.StrongRootIn B S (Q.levels q) (C (Q.levels q)) := by
  intro S hS hsub
  let i : Fin d := ⟨0,S.dimension_pos⟩
  obtain ⟨_,q,hq,hl⟩ := hsub i
  have he : S.levels 0 = Q.levels q :=
    ((congrFun (S.synchronized i) 0).symm.trans (S.coordinate i).root_level.symm).trans
      (hl.trans (congrFun (Q.synchronized i) q))
  exact ⟨q,hq,he,O.independentLevelGood_root B hI Q S q hS he
    (fun j => (hsub j).1) (C (Q.levels q)) (hgood q hq)⟩

theorem independentDensity_infinite_root_readout (hI : ∀ j, (B j).Independent)
    (Q : StrongVectorSubtree T)
    (C : ∀ l, Finset ((goodForest A).ProductLevel l))
    (hgood : ∀ q, IndependentLevelGood A Q q (C (Q.levels q))) :
    ∀ S : StrongVectorSubtree T,
      O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono →
      (∀ i, (S.coordinate i).root ∈ (Q.coordinate i).carrier) →
      ∃ q, S.levels 0 = Q.levels q ∧ O.StrongRootIn B S (Q.levels q) (C (Q.levels q)) := by
  intro S hS hsub
  let i : Fin d := ⟨0,S.dimension_pos⟩
  obtain ⟨q,hl⟩ := (Q.coordinate i).carrier_levels _ (hsub i)
  have he : S.levels 0 = Q.levels q :=
    ((congrFun (S.synchronized i) 0).symm.trans (S.coordinate i).root_level.symm).trans
      (hl.trans (congrFun (Q.synchronized i) q))
  exact ⟨q,he,O.independentLevelGood_root B hI Q S q hS he hsub (C (Q.levels q)) (hgood q)⟩

/-- Intrinsic density one-step theorem for the empty prefix. -/
theorem finite_ordered_independent_densityHL_empty_prefix (hI : ∀ j, (B j).Independent) (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound (goodForest (O.singletonEdges B)) b)
    (k : ℕ) (hk : 0 < k) (L : Finset ℕ) (D : ∀ n, Finset ((goodForest (O.singletonEdges B)).ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent (goodForest (O.singletonEdges B))) (fun _ => 1) n (D n))
    (hR : densityHLBound b k ε ≤ L.card) :
    ∃ Q : StrongVectorSubtree T, O.BoringStrongProduct B Q.coordinate Q.levels Q.synchronized Q.levels_strictMono ∧
      (∀ q < k, Q.levels q ∈ L) ∧
      ∀ S : StrongVectorSubtree T,
        O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono →
        (∀ i, (S.coordinate i).root ∈ (Q.coordinate i).initialPart k) →
        ∃ q < k, S.levels 0 = Q.levels q ∧ O.StrongRootIn B S (Q.levels q) (D (Q.levels q)) := by
  obtain ⟨Q,hQ,hgood⟩ := O.finite_ordered_independent_densityHL B hI hd b hb hbranch k hk L D hε hε' hden hR
  exact ⟨Q,hQ,(fun q hq => (hgood q hq).1),
    O.independentDensity_finite_root_readout B hI Q k D (fun q hq => (hgood q hq).2)⟩

/-- Intrinsic density one-step theorem for the empty prefix. -/
theorem infinite_ordered_independent_densityHL_empty_prefix (hI : ∀ j, (B j).Independent) (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound (goodForest (O.singletonEdges B)) b)
    (L : Set ℕ) (hL : L.Infinite) (D : ∀ n, Finset ((goodForest (O.singletonEdges B)).ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent (goodForest (O.singletonEdges B))) (fun _ => 1) n (D n)) :
    ∃ Q : StrongVectorSubtree T, O.BoringStrongProduct B Q.coordinate Q.levels Q.synchronized Q.levels_strictMono ∧
      (∀ q, Q.levels q ∈ L) ∧
      ∀ S : StrongVectorSubtree T,
        O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono →
        (∀ i, (S.coordinate i).root ∈ (Q.coordinate i).carrier) →
        ∃ q, S.levels 0 = Q.levels q ∧ O.StrongRootIn B S (Q.levels q) (D (Q.levels q)) := by
  obtain ⟨Q,hQ,hgood⟩ := O.infinite_ordered_independent_densityHL B hI hd b hb hbranch L hL D hε hε' hden
  exact ⟨Q,hQ,(fun q => (hgood q).1),
    O.independentDensity_infinite_root_readout B hI Q D (fun q => (hgood q).2)⟩

/-- Intrinsic density one-step theorem for the empty prefix. -/
theorem finite_ordered_independent_densityHL_infinite_levels_empty_prefix (hI : ∀ j, (B j).Independent) (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound (goodForest (O.singletonEdges B)) b)
    (k : ℕ) (hk : 0 < k) (L : Set ℕ) (hL : L.Infinite)
    (D : ∀ n, Finset ((goodForest (O.singletonEdges B)).ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent (goodForest (O.singletonEdges B))) (fun _ => 1) n (D n)) :
    ∃ Q : StrongVectorSubtree T, O.BoringStrongProduct B Q.coordinate Q.levels Q.synchronized Q.levels_strictMono ∧
      (∀ q < k, Q.levels q ∈ L) ∧
      ∀ S : StrongVectorSubtree T,
        O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono →
        (∀ i, (S.coordinate i).root ∈ (Q.coordinate i).initialPart k) →
        ∃ q < k, S.levels 0 = Q.levels q ∧ O.StrongRootIn B S (Q.levels q) (D (Q.levels q)) := by
  obtain ⟨Q,hQ,hgood⟩ := O.finite_ordered_independent_densityHL_infinite_levels B hI hd b hb hbranch k hk L hL D hε hε' hden
  exact ⟨Q,hQ,(fun q hq => (hgood q hq).1),
    O.independentDensity_finite_root_readout B hI Q k D (fun q hq => (hgood q hq).2)⟩

end OrderedForest
end BoringMilliken
