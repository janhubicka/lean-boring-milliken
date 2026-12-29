import BoringMilliken.OrderedIndependentPaths
import BoringMilliken.FrozenBoundary

/-! # Independent density HL in the original ordered forest model -/

namespace BoringMilliken
open Milliken Milliken.GeneralTree LevelEvolution Density
namespace OrderedForest
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Ordered boring tuples are exactly the products of good nodes. -/
theorem product_boring_iff_good (hI : ∀ k, (B k).Independent)
    (n : ℕ) (v : T.ProductLevel (0+n)) :
    (O.productToRoot B (h := n) v).Boring ↔
      ∀ i, (O.singletonEdges B i).Good (v i).val := by
  let F := O.rootTupleEndpoint B (O.productToRoot B (h := n) v) (O.productToRoot_follows B v)
  refine (O.product_boring_iff_endpoint B v).trans ((O.endpoint_boring_iff_segments B hI F).trans ?_)
  have ha (i : Fin d) (x : T i) (hx : (T i).level x = 0) :
      O.rootIndexEquiv ((O.enum 0).symm ⟨i,⟨x,hx⟩⟩) = i := by
    rw [O.rootIndexEquiv_apply,Equiv.apply_symm_apply]
  constructor
  · intro h i
    apply h i ⊥ (T i).level_root (v i).val (v i).property
    change some ((O.enum (0+n)).symm ⟨O.rootIndexEquiv ((O.enum 0).symm ⟨i,⟨⊥,(T i).level_root⟩⟩),v _⟩) = some _
    rw [ha]
  · intro h i x hx z hz he
    have hroot : x = (⊥ : T i) :=
      ((T i).eq_of_le_of_level_eq bot_le ((T i).level_root.trans hx.symm)).symm
    have he' : (O.enum (0+n)).symm ⟨i,v i⟩ = (O.enum (0+n)).symm ⟨i,⟨z,hz⟩⟩ := by
      change some ((O.enum (0+n)).symm ⟨O.rootIndexEquiv ((O.enum 0).symm ⟨i,⟨x,hx⟩⟩),v _⟩) = some _ at he
      rw [ha] at he
      exact Option.some.inj he
    have hez : (v i).val = z :=
      congrArg Subtype.val (eq_of_heq (Sigma.mk.inj ((O.enum (0+n)).symm.injective he')).2)
    rw [hroot,← hez]
    exact h i

/-- The good forest product and the original boring product are
equivalent by retaining the very same actual nodes. -/
noncomputable def goodProductEquiv (hI : ∀ k, (B k).Independent) (n : ℕ) :
    (goodForest (O.singletonEdges B)).ProductLevel n ≃ O.BoringProductTuple B n where
  toFun z := ⟨fun i => ⟨(z i).val.val,
      ((O.singletonEdges B i).kernel.ambient_level (z i).val).symm.trans ((z i).property.trans (Nat.zero_add n).symm)⟩,
    (O.product_boring_iff_good B hI n _).2 (fun i => (z i).val.property)⟩
  invFun v := fun i =>
    ⟨⟨(v.val i).val,(O.product_boring_iff_good B hI n v.val).1 v.property i⟩,
      ((O.singletonEdges B i).kernel.ambient_level _).trans ((v.val i).property.trans (Nat.zero_add n))⟩
  left_inv z := by funext i; apply Subtype.ext; apply Subtype.ext; rfl
  right_inv v := by apply Subtype.ext; funext i; apply Subtype.ext; rfl


private theorem nextNode_covBy_of_eq {k : ℕ} {p : T.Level k} (v : T.ChildAt p)
    {i : Fin d} {x y : T i} {hx : (T i).level x = k} {hy : (T i).level y = k+1}
    (hp : p = ⟨i,⟨x,hx⟩⟩) (hn : T.nextNode p v = ⟨i,⟨y,hy⟩⟩) : x ⋖ y := by
  subst p
  have he : v.val = y := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hn).2)
  exact he ▸ v.property

/-- The original root and boundary boringness follows from the
coordinatewise independent-segment formulation. -/
theorem independentStrongProduct_to_ordered (hI : ∀ k, (B k).Independent)
    (S : StrongVectorSubtree T) (hS : IndependentStrongProduct (O.singletonEdges B) S) :
    O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono := by
  constructor
  · apply (O.product_boring_iff_endpoint B _).1
    exact (O.product_boring_iff_good B hI (S.levels 0) _).2 hS.1
  · intro q
    let l := S.levels
    let h := strongGap l q
    let hh := strongGap_eq l S.levels_strictMono q
    let F := O.strongBoundaryMap B S.coordinate l S.synchronized q h hh
    change F.Boring B
    apply (O.endpoint_boring_iff_segments B hI F).2
    intro i y hy z hz he
    let a := (O.enum (l q+1)).symm ⟨i,⟨y,hy⟩⟩
    let b := (O.enum ((l q+1)+h)).symm ⟨i,⟨z,hz⟩⟩
    have hg := (O.strongBoundaryMap_graph B S.coordinate l S.synchronized q h hh a b).1 he
    have ha := (O.enum (l q+1)).apply_symm_apply (⟨i,⟨y,hy⟩⟩ : T.Level (l q+1))
    have hb := (O.enum ((l q+1)+h)).apply_symm_apply (⟨i,⟨z,hz⟩⟩ : T.Level ((l q+1)+h))
    change O.enum (l q+1) a = _ at ha
    change O.enum ((l q+1)+h) b = _ at hb
    obtain ⟨⟨p,hp,v,hv⟩,hanc,hm⟩ := hg
    have hnode := (O.target_node B (l q) p v).symm
    rw [hv,ha] at hnode
    have hanc' : y ≤ z := by rw [ha,hb] at hanc; exact hanc.2
    rw [hb] at hm
    rcases ep : O.enum (l q) p with ⟨j,⟨x,hxl⟩⟩
    have hj : j = i := by
      have h := congrArg Sigma.fst hnode
      simpa [Forest.nextNode,ep] using h
    subst j
    have hcov : x ⋖ y := nextNode_covBy_of_eq v ep hnode
    rw [ep] at hp
    exact hS.2 i q hp hcov hm hanc'

/-- Density transfer to the actual ordered boring forest. -/
theorem finite_ordered_independent_densityHL (hI : ∀ j, (B j).Independent) (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound (goodForest (O.singletonEdges B)) b)
    (k : ℕ) (hk : 0 < k) (L : Finset ℕ) (D : ∀ n, Finset ((goodForest (O.singletonEdges B)).ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent (goodForest (O.singletonEdges B))) (fun _ => 1) n (D n))
    (hR : densityHLBound b k ε ≤ L.card) :
    ∃ S : StrongVectorSubtree T, O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono ∧
      ∀ q < k, S.levels q ∈ L ∧ IndependentLevelGood (O.singletonEdges B) S q (D (S.levels q)) := by
  obtain ⟨S,hS,hD⟩ := finite_independent_densityHL (O.singletonEdges B) hd b hb hbranch k hk L D hε hε' hden hR
  exact ⟨S,O.independentStrongProduct_to_ordered B hI S hS,hD⟩

/-- Density transfer to the actual ordered boring forest. -/
theorem infinite_ordered_independent_densityHL (hI : ∀ j, (B j).Independent) (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound (goodForest (O.singletonEdges B)) b)
    (L : Set ℕ) (hL : L.Infinite) (D : ∀ n, Finset ((goodForest (O.singletonEdges B)).ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent (goodForest (O.singletonEdges B))) (fun _ => 1) n (D n)) :
    ∃ S : StrongVectorSubtree T, O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono ∧
      ∀ q, S.levels q ∈ L ∧ IndependentLevelGood (O.singletonEdges B) S q (D (S.levels q)) := by
  obtain ⟨S,hS,hD⟩ := infinite_independent_densityHL (O.singletonEdges B) hd b hb hbranch L hL D hε hε' hden
  exact ⟨S,O.independentStrongProduct_to_ordered B hI S hS,hD⟩

/-- Density transfer to the actual ordered boring forest. -/
theorem finite_ordered_independent_densityHL_infinite_levels (hI : ∀ j, (B j).Independent) (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound (goodForest (O.singletonEdges B)) b)
    (k : ℕ) (hk : 0 < k) (L : Set ℕ) (hL : L.Infinite)
    (D : ∀ n, Finset ((goodForest (O.singletonEdges B)).ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent (goodForest (O.singletonEdges B))) (fun _ => 1) n (D n)) :
    ∃ S : StrongVectorSubtree T, O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono ∧
      ∀ q < k, S.levels q ∈ L ∧ IndependentLevelGood (O.singletonEdges B) S q (D (S.levels q)) := by
  obtain ⟨S,hS,hD⟩ := finite_independent_densityHL_infinite_levels (O.singletonEdges B) hd b hb hbranch k hk L hL D hε hε' hden
  exact ⟨S,O.independentStrongProduct_to_ordered B hI S hS,hD⟩

/-- Density transfer to the actual ordered boring forest. -/
theorem finite_ordered_independent_densityHL_last_level (hI : ∀ j, (B j).Independent) (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound (goodForest (O.singletonEdges B)) b)
    (k : ℕ) (hk : 0 < k) (L : Finset ℕ) (n : ℕ) (hn : n ∈ L)
    (hmax : ∀ j ∈ L, j ≤ n) (D : Finset ((goodForest (O.singletonEdges B)).ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ε ≤ walkDensity (productParent (goodForest (O.singletonEdges B))) (fun _ => 1) n D)
    (hR : densityHLBound b k ε ≤ L.card) :
    ∃ S : StrongVectorSubtree T, O.BoringStrongProduct B S.coordinate S.levels S.synchronized S.levels_strictMono ∧
      (∀ q < k, S.levels q ∈ L) ∧ S.levels (k-1) = n ∧
      ∀ z : (goodForest (O.singletonEdges B)).ProductLevel n,
      (∀ i, (z i).val.val ∈ (S.coordinate i).sourceLevel (k-1)) → z ∈ D := by
  obtain ⟨S,hS,hD⟩ := finite_independent_densityHL_last_level (O.singletonEdges B) hd b hb hbranch k hk L n hn hmax D hε hε' hden hR
  exact ⟨S,O.independentStrongProduct_to_ordered B hI S hS,hD⟩

end OrderedForest
end BoringMilliken
