import BoringMilliken.DensityBoundArithmetic
import BoringMilliken.DensityThreshold
import BoringMilliken.IntrinsicFiniteStrong
import Milliken.GeneralTree.ThinningStrong

/-! # The uniform finite density HL theorem with the explicit bound -/

open scoped BigOperators
namespace BoringMilliken.Density
open Milliken Milliken.GeneralTree

attribute [local instance] Classical.propDecidable

theorem positive_density_nonempty {d : ℕ} (T : Forest d) (n : ℕ)
    (D : Finset (T.ProductLevel n)) {ε : ℝ} (hε : 0 < ε)
    (hD : ε ≤ walkDensity (productParent T) (fun _ => 1) n D) : D.Nonempty := by
  by_contra! h
  have he : D = ∅ := h
  rw [he,walkDensity,Finset.sum_empty] at hD
  linarith

theorem density_height_one {d : ℕ} (T : Forest d) (hd : 0 < d)
    (L : Finset ℕ) (D : ∀ n, Finset (T.ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hL : L.Nonempty)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n)) :
    ∃ S : StrongVectorSubtree T, GoodPrefix S 1 L D := by
  obtain ⟨j,hj⟩ := hL
  obtain ⟨x,hx⟩ := positive_density_nonempty T j (D j) hε (hden j hj)
  refine ⟨fullConeVector T hd j x,?_⟩
  intro q hq
  have he : q = 0 := by omega
  subst q
  exact ⟨hj,fullConeVector_good_zero T hd j x _ hx⟩

theorem splitDimension_pos {d : ℕ} (T : Forest d) (hd : 0 < d) (j : ℕ)
    (x : T.ProductLevel j) : 0 < Fintype.card (SplitChild T j x) := by
  let i : Fin d := ⟨0,hd⟩
  let _ : Nonempty (SplitChild T j x) := ⟨⟨i,Classical.choice inferInstance⟩⟩
  exact Fintype.card_pos

theorem density_height_two {d : ℕ} (T : Forest d) (hd : 0 < d) (b : Fin d → ℕ)
    (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound T b)
    (L : Finset ℕ) (D : ∀ n, Finset (T.ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hL : L.Nonempty)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n))
    (hbudget : (3/2 : ℝ) < gridGamma b * (L.card : ℝ) * (ε/2)^(∏ i, b i)) :
    ∃ S : StrongVectorSubtree T, GoodPrefix S 2 L D := by
  classical
  have hcard : 0 < (L.card : ℝ) := Nat.cast_pos.mpr hL.card_pos
  obtain ⟨j,hj,x,hx,havg⟩ := forest_dense_extension_average T b hb hbranch L (L.sup id)
    (fun n hn => Finset.le_sup (f := id) hn) hL D hε hε' hden
  have hbudget' : 3 / (2 * gridGamma b * (L.card : ℝ)) < (ε/2)^(∏ i, b i) := by
    apply (div_lt_iff₀ (by positivity [gridGamma_pos b hb])).2
    nlinarith
  have hsum : 0 < ∑ n ∈ L, forestLaterExtension T D ⟨j,x⟩ n :=
    (mul_pos (sub_pos.mpr hbudget') hcard).trans_le ((le_div_iff₀ hcard).mp havg)
  have he : ∃ n ∈ L, 0 < forestLaterExtension T D ⟨j,x⟩ n := by
    by_contra! h
    exact (not_le_of_gt hsum) (Finset.sum_nonpos h)
  obtain ⟨n,hn,hp⟩ := he
  let η := forestLaterExtension T D ⟨j,x⟩ n
  let L' := denseTail T j x L D η
  have hL' : L'.Nonempty := ⟨n-j-1,Finset.mem_image.mpr
    ⟨n,Finset.mem_filter.mpr ⟨hn,le_rfl⟩,rfl⟩⟩
  obtain ⟨S,hS⟩ := density_height_one (splitConeForest T j x) (splitDimension_pos T hd j x)
    L' (fun m => splitDenseEvent T j x m (D (j+1+m))) hp hL'
    (fun m hm => denseTail_density T j x L D hp hm)
  exact ⟨glueSplitForest T j x S hd,glue_goodPrefix T hd j x L D hj hx hp 1 S hS⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- All positive finite heights with the manuscript's quantitative bound,
whenever at least one branching bound is nontrivial. The level budget
is stated directly as a real inequality, before taking its ceiling. -/
theorem finite_densityHL_quantitative {d : ℕ} (T : Forest d) (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hntr : ∃ i, 2 ≤ b i)
    (hbranch : ForestBranchingBound T b)
    (k : ℕ) (hk : 0 < k) (L : Finset ℕ) (D : ∀ n, Finset (T.ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n))
    (hR : (8/ε)^(densityExponent b k) ≤ (L.card : ℝ)) :
    ∃ S : StrongVectorSubtree T, GoodPrefix S k L D := by
  classical
  induction k using Nat.strong_induction_on generalizing d ε L with
  | h k ih =>
    have hL : L.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
      ((by positivity : 0 < (8/ε)^densityExponent b k).trans_le hR))
    rcases k with _ | _ | _ | r
    · omega
    · exact density_height_one T hd L D hε hL hden
    · rw [densityExponent_two] at hR
      exact density_height_two T hd b hb hbranch L D hε hε' hL hden
        (finite_density_budget b hb (branching_product_ge_two b hb hntr) hε hε' hR)
    · let M := ∏ i, b i
      let E := densityTailExponent b r
      let α := (ε/2)^M
      have hM : 2 ≤ M := branching_product_ge_two b hb hntr
      have hE : 4 ≤ E := densityTailExponent_ge_four b hb hntr r
      have hR' : (8/ε)^(M*E) ≤ (L.card : ℝ) := by
        simpa [M,E,densityExponent_step] using hR
      have hbudget := finite_density_budget_large b hb hM hε hε' hE hR'
      have hcard : 0 < (L.card : ℝ) := Nat.cast_pos.mpr hL.card_pos
      obtain ⟨j,hj,x,hx,havg⟩ := forest_dense_extension_average T b hb hbranch L (L.sup id)
        (fun n hn => Finset.le_sup (f := id) hn) hL D hε hε' hden
      have herror : 3 / (2 * gridGamma b * (L.card : ℝ)) < α / 8 := by
        apply (div_lt_iff₀ (by positivity [gridGamma_pos b hb])).2
        change 12 < gridGamma b * (L.card : ℝ) * α at hbudget
        nlinarith
      have hsum : (7/8 : ℝ)*α*(L.card : ℝ) < ∑ n ∈ L, forestLaterExtension T D ⟨j,x⟩ n := by
        have h₁ : (7/8 : ℝ)*α < α - 3/(2*gridGamma b*(L.card : ℝ)) := by linarith
        exact (mul_lt_mul_of_pos_right h₁ hcard).trans_le ((le_div_iff₀ hcard).mp havg)
      obtain ⟨z,hz⟩ := finite_height_threshold L (forestLaterExtension T D ⟨j,x⟩)
        M E hM hE hε hL
        (fun n _ => (forestLaterExtension_bounds T D ⟨j,x⟩ n).2) hR' hsum
      let θ := (α/2)*(3/2 : ℝ)^z
      have hθ : 0 < θ := by dsimp [θ,α]; positivity
      have hθ' : θ ≤ 1 := by
        have hf : (L.filter (fun n => θ ≤ forestLaterExtension T D ⟨j,x⟩ n)).Nonempty :=
          Finset.card_pos.mp (Nat.cast_pos.mp ((by positivity : 0 < (8/θ)^E).trans_le hz))
        obtain ⟨n,hn⟩ := hf
        exact (Finset.mem_filter.mp hn).2.trans (forestLaterExtension_bounds T D ⟨j,x⟩ n).2
      let L' := denseTail T j x L D θ
      have hRtail : (8/θ)^(densityExponent (splitBounds T j x b) (r+2)) ≤ (L'.card : ℝ) := by
        have hle : 1 ≤ (8/θ : ℝ) := by apply (le_div_iff₀ hθ).2; linarith
        refine (pow_le_pow_right₀ hle (split_densityExponent_le T j x b hb hbranch r)).trans ?_
        change (8/θ)^E ≤ ((denseTail T j x L D θ).card : ℝ)
        rw [denseTail_card T j x L D hθ]
        exact hz
      obtain ⟨S,hS⟩ := ih (r+2) (by omega) (splitConeForest T j x) (splitDimension_pos T hd j x)
        (splitBounds T j x b) (splitBounds_pos T j x b hb) (splitBounds_nontrivial T j x b hntr)
        (splitConeForest_branching T j x b hbranch) (by omega) L'
        (fun m => splitDenseEvent T j x m (D (j+1+m))) hθ hθ'
        (fun m hm => denseTail_density T j x L D hθ hm) hRtail
      exact ⟨glueSplitForest T j x S hd,glue_goodPrefix T hd j x L D hj hx hθ (r+2) S hS⟩

/-- Unary branching has a single node at each level. -/
theorem unary_nodeLevel_subsingleton (U : AmbientTree)
    (h : ∀ n (x : NodeLevel U n), (children (treeParent U) n x).card ≤ 1) (n : ℕ) :
    Subsingleton (NodeLevel U n) := by
  induction n with
  | zero => infer_instance
  | succ n ih =>
    refine ⟨fun x y => ?_⟩
    have he := ih.elim (treeParent U n x) (treeParent U n y)
    have hx : x ∈ children (treeParent U) n (treeParent U n x) := by simp [children]
    have hy : y ∈ children (treeParent U) n (treeParent U n x) := by simp [children,he]
    exact (Finset.card_le_one.mp (h n _)) x hx y hy

/-- An arbitrary strictly increasing sequence occurs as the levels of an
actual strong forest. Used for the unary edge case, and independent of density. -/
noncomputable def strongForest_on_levels {d : ℕ} (T : Forest d) (hd : 0 < d)
    (l : ℕ → ℕ) (hl : StrictMono l) : StrongVectorSubtree T := by
  let j := l 0
  let x : T.ProductLevel j := fun i => Classical.choice (nodeLevel_nonempty (T i) j)
  let f (n : ℕ) := l n - j
  have hf : StrictMono f := by
    intro n m hnm
    have h1 := hl hnm
    have h2 := hl.monotone (Nat.zero_le n)
    dsimp [f,j]
    omega
  have hf0 : f 0 = 0 := by simp [f,j]
  refine { coordinate := fun i => (T.fullConeStrong j x i).thinStrong f hf hf0
           levels := l
           levels_strictMono := hl
           synchronized := ?_
           dimension_pos := hd }
  intro i
  funext n
  change j + (l n - j) = l n
  have hh := hl.monotone (Nat.zero_le n)
  dsimp [j]
  omega

/-- Sharp trivial bound for a forest of unary trees. -/
theorem finite_densityHL_unary {d : ℕ} (T : Forest d) (hd : 0 < d)
    (hbranch : ForestBranchingBound T (fun _ => 1))
    (k : ℕ) (hk : 0 < k) (L : Finset ℕ) (D : ∀ n, Finset (T.ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hL : k ≤ L.card)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n)) :
    ∃ S : StrongVectorSubtree T, GoodPrefix S k L D := by
  classical
  have hc : 0 < L.card := hk.trans_le hL
  let l := extendFiniteLevels hc (L.orderEmbOfFin rfl)
  let S := strongForest_on_levels T hd l (extendFiniteLevels_strict hc _ (L.orderEmbOfFin rfl).strictMono)
  refine ⟨S,?_⟩
  intro q hq
  have hq' : q < L.card := hq.trans_le hL
  have hmem : S.levels q ∈ L := by
    change l q ∈ L
    rw [show l q = L.orderEmbOfFin rfl ⟨q,hq'⟩ from extendFiniteLevels_agrees hc _ ⟨q,hq'⟩]
    exact L.orderEmbOfFin_mem rfl _
  refine ⟨hmem,?_⟩
  intro t _
  obtain ⟨x,hx⟩ := positive_density_nonempty T _ _ hε (hden _ hmem)
  have he : t = x := by
    funext i
    exact (unary_nodeLevel_subsingleton (T i)
      (fun n y => ForestBranchingBound.coordinate T hbranch n i y) _).elim _ _
  exact he.symm ▸ hx

/-- Explicit manuscript threshold, including the unary case. -/
noncomputable def densityHLBound {d : ℕ} (b : Fin d → ℕ) (k : ℕ) (ε : ℝ) : ℕ :=
  if ∃ i, 2 ≤ b i then ⌈(8/ε)^(densityExponent b k)⌉₊ else k

theorem finite_densityHL_explicit {d : ℕ} (T : Forest d) (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound T b)
    (k : ℕ) (hk : 0 < k) (L : Finset ℕ) (D : ∀ n, Finset (T.ProductLevel n))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n))
    (hR : densityHLBound b k ε ≤ L.card) :
    ∃ S : StrongVectorSubtree T, GoodPrefix S k L D := by
  classical
  by_cases hntr : ∃ i, 2 ≤ b i
  · exact finite_densityHL_quantitative T hd b hb hntr hbranch k hk L D hε hε' hden
      (Nat.le_of_ceil_le (by simpa [densityHLBound,hntr] using hR))
  · have hb1 : b = fun _ => 1 := by
      funext i
      have hh := hb i
      have hi : ¬ 2 ≤ b i := fun hi => hntr ⟨i,hi⟩
      omega
    subst b
    exact finite_densityHL_unary T hd hbranch k hk L D hε (by simpa [densityHLBound] using hR) hden

/-- The finite-height theorem also applies on an infinite set of dense levels. -/
theorem finite_densityHL_explicit_infinite_levels {d : ℕ} (T : Forest d) (hd : 0 < d)
    (b : Fin d → ℕ) (hb : ∀ i, 0 < b i) (hbranch : ForestBranchingBound T b)
    (k : ℕ) (hk : 0 < k) (L : Set ℕ) (hL : L.Infinite)
    (D : ∀ n, Finset (T.ProductLevel n)) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hden : ∀ n ∈ L, ε ≤ walkDensity (productParent T) (fun _ => 1) n (D n)) :
    ∃ S : StrongVectorSubtree T, ∀ q < k, S.levels q ∈ L ∧ StrongLevelGood S q (D (S.levels q)) := by
  obtain ⟨F,hF,hcard⟩ := hL.exists_subset_card_eq (densityHLBound b k ε)
  obtain ⟨S,hS⟩ := finite_densityHL_explicit T hd b hb hbranch k hk F D hε hε'
    (fun n hn => hden n (hF hn)) hcard.ge
  exact ⟨S,fun q hq => ⟨hF (hS q hq).1,(hS q hq).2⟩⟩

end BoringMilliken.Density
