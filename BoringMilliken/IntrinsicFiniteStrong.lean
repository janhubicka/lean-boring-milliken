import BoringMilliken.IntrinsicFiniteBoring
import Milliken.GeneralTree.Identity

/-! # Intrinsic finite synchronized strong trees

A finite rooted strong tree is specified by its selected levels and
frontiers, with the exact successor condition and no ghost nodes.
These finite data have an ordinary infinite realization in any pruned
ambient forest. No boringness or infinite extension is assumed in the
finite specification.
-/
namespace BoringMilliken
open Milliken Milliken.GeneralTree

/-- Extend a positive-length strictly increasing finite level map
by consecutive ambient levels above its final level. -/
def extendFiniteLevels {n : Nat} (hn : 0<n) (L : Fin n → Nat) (k : Nat) : Nat :=
  if h : k<n then L ⟨k,h⟩ else L ⟨n-1,by omega⟩ + (k-(n-1))

theorem extendFiniteLevels_agrees {n : Nat} (hn : 0<n) (L : Fin n → Nat) (k : Fin n) :
    extendFiniteLevels hn L k = L k := by
  exact dite_eq_left k.isLt

theorem extendFiniteLevels_strict {n : Nat} (hn : 0<n) (L : Fin n → Nat)
    (hL : StrictMono L) : StrictMono (extendFiniteLevels hn L) := by
  apply strictMono_nat_of_lt_succ
  intro k
  by_cases hk : k+1<n
  · rw [extendFiniteLevels_agrees hn L ⟨k,by omega⟩,
      extendFiniteLevels_agrees hn L ⟨k+1,hk⟩]
    exact hL (Nat.lt_succ_self k)
  · by_cases hk' : k<n
    · have he : k = n-1 := by omega
      subst k
      simp only [extendFiniteLevels,dite_eq_left (show n-1<n by omega),dite_eq_right hk]
      omega
    · simp only [extendFiniteLevels,dite_eq_right hk,dite_eq_right hk']
      omega

/-- A finite strong product in the actual finite-frontier sense.
The predecessor condition expresses that each node on the next
selected level has a parent in the finite induced subtree. -/
structure IntrinsicFiniteStrongProduct {d : Nat} (T : Fin d → AmbientTree) (n : Nat) where
  dimension_pos : 0<d
  height_pos : 0<n
  levels : Fin n → Nat
  levels_strict : StrictMono levels
  frontier : ∀ i : Fin d, Fin n → Set (T i)
  root : ∀ i : Fin d, T i
  root_frontier : ∀ i, frontier i ⟨0,height_pos⟩ = {root i}
  frontier_level : ∀ i k x, x ∈ frontier i k → (T i).level x = levels k
  predecessor : ∀ i k (hk : k+1<n) z, z ∈ frontier i ⟨k+1,hk⟩ →
    ∃ x ∈ frontier i ⟨k,by omega⟩, x≤z
  successor_unique : ∀ i k (hk : k+1<n) x, x ∈ frontier i ⟨k,by omega⟩ →
    ∀ y, x ⋖ y → ∃! z, z ∈ frontier i ⟨k+1,hk⟩ ∧ y≤z

namespace IntrinsicFiniteStrongProduct
variable {d n : Nat} {T : Fin d → AmbientTree} (A : IntrinsicFiniteStrongProduct T n)

/-- An ambient child cone always reaches any specified later
ambient level, by prunedness. -/
private theorem descendant_add (U : AmbientTree) (x : U) (k : Nat) :
    ∃ y : U, x≤y ∧ U.level y = U.level x+k := by
  induction k with
  | zero => exact ⟨x,le_rfl,by omega⟩
  | succ k ih =>
    obtain ⟨y,hxy,hy⟩ := ih
    obtain ⟨z,hyz⟩ := U.has_child y
    exact ⟨z,hxy.trans hyz.le,by rw [U.level_covBy hyz,hy]; omega⟩

private theorem descendant_at (U : AmbientTree) (x : U) {k : Nat} (hk : U.level x≤k) :
    ∃ y : U, x≤y ∧ U.level y = k := by
  obtain ⟨y,hxy,hy⟩ := descendant_add U x (k-U.level x)
  exact ⟨y,hxy,by omega⟩

/-- The extension of the finite common level function. -/
def allLevels : Nat → Nat := extendFiniteLevels A.height_pos A.levels

theorem allLevels_strict : StrictMono A.allLevels :=
  extendFiniteLevels_strict A.height_pos A.levels A.levels_strict

/-- Choose a continuation in the given finite frontier when prescribed,
and otherwise use prunedness. In both cases the endpoint has the exact
next absolute selected level. -/
private theorem next_exists (i : Fin d) (k : Nat) (x : T i)
    (hx : (T i).level x = A.allLevels k) (y : T i) (hxy : x ⋖ y) :
    ∃ z : T i, (T i).level z = A.allLevels (k+1) ∧ y≤z ∧
      ∀ h : k+1<n, x ∈ A.frontier i ⟨k,by omega⟩ → z ∈ A.frontier i ⟨k+1,h⟩ := by
  by_cases h : ∃ hk : k+1<n, x ∈ A.frontier i ⟨k,by omega⟩
  · obtain ⟨hk,hx'⟩ := h
    obtain ⟨z,hz,_⟩ := A.successor_unique i k hk x hx' y hxy
    refine ⟨z,?_,hz.2,fun _ _ => hz.1⟩
    exact (A.frontier_level i _ z hz.1).trans
      (extendFiniteLevels_agrees A.height_pos A.levels ⟨k+1,hk⟩).symm
  · have hy : (T i).level y ≤ A.allLevels (k+1) := by
      rw [(T i).level_covBy hxy,hx]
      exact A.allLevels_strict (Nat.lt_succ_self k)
    obtain ⟨z,hyz,hz⟩ := descendant_at (T i) y hy
    refine ⟨z,hz,hyz,?_⟩
    intro hk hx'
    exact False.elim (h ⟨hk,hx'⟩)

/-- Realize each coordinate using the existing selected-continuation
construction; arbitrary later choices do not affect the finite data. -/
noncomputable def selectedTree (i : Fin d) : SelectedStrongTree (T i) where
  levels := A.allLevels
  levels_strict := A.allLevels_strict
  root := A.root i
  root_level := by
    have hr : A.root i ∈ A.frontier i ⟨0,A.height_pos⟩ := by
      rw [A.root_frontier i]
      rfl
    exact (A.frontier_level i _ _ hr).trans
      (extendFiniteLevels_agrees A.height_pos A.levels ⟨0,A.height_pos⟩).symm
  next k x hx y hxy := Classical.choose (A.next_exists i k x hx y hxy)
  next_level k x hx y hxy := (Classical.choose_spec (A.next_exists i k x hx y hxy)).1
  next_above k x hx y hxy := (Classical.choose_spec (A.next_exists i k x hx y hxy)).2.1

/-- An immediate child between two comparable distinct ambient nodes,
obtained from the identity strong subtree. -/
private theorem child_between (U : AmbientTree) {x z : U}
    (hxz : x≤z) (hlt : U.level x < U.level z) : ∃ y, x ⋖ y ∧ y≤z := by
  obtain ⟨y,hy,hyz⟩ := (identityStrongSubtree U).exists_sourceLevel_ancestor
    (n:=U.level x+1) (m:=U.level z) (by omega)
    (z:=z) ⟨Set.mem_univ _,rfl⟩
  have hyl : U.level y = U.level x+1 := hy.2
  have hxy : x≤y := by
    rcases le_total_of_directed hxz hyz with h | h
    · have := U.level_mono h
      omega
    · exact h
  refine ⟨y,⟨lt_of_le_of_ne hxy (by intro h; rw [h] at hyl; omega),?_⟩,hyz⟩
  intro w hxw hwy
  have h₁ := U.level_lt hxw
  have h₂ := U.level_lt hwy
  omega

/-- The recursively generated frontiers agree exactly with the given
intrinsic finite frontiers. -/
theorem selectedTree_frontier (i : Fin d) (k : Nat) (hk : k<n) :
    (A.selectedTree i).frontier k = A.frontier i ⟨k,hk⟩ := by
  induction k with
  | zero => rw [SelectedStrongTree.frontier_zero,A.root_frontier]; rfl
  | succ k ih =>
    have he := ih (by omega)
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,y,hxy,rfl⟩ := ((A.selectedTree i).frontier_succ_iff k z).mp hz
      exact (Classical.choose_spec (A.next_exists i k x
        ((A.selectedTree i).frontier_level k hx) y hxy)).2.2 hk (he ▸ hx)
    · intro hz
      obtain ⟨x,hx,hxz⟩ := A.predecessor i k hk z hz
      obtain ⟨y,hxy,hyz⟩ := child_between (T i) hxz (by
        rw [A.frontier_level i _ x hx,A.frontier_level i _ z hz]
        exact A.levels_strict (Nat.lt_succ_self k))
      have hx' : x ∈ (A.selectedTree i).frontier k := he.symm ▸ hx
      let q := (A.selectedTree i).next k x ((A.selectedTree i).frontier_level k hx') y hxy
      have hq := Classical.choose_spec (A.next_exists i k x
        ((A.selectedTree i).frontier_level k hx') y hxy)
      obtain ⟨v,hv,huniq⟩ := A.successor_unique i k hk x hx y hxy
      have hzq : z = q := (huniq z ⟨hz,hyz⟩).trans
        (huniq q ⟨hq.2.2 hk hx,hq.2.1⟩).symm
      exact ((A.selectedTree i).frontier_succ_iff k z).mpr ⟨x,hx',y,hxy,hzq⟩

/-- The ordinary infinite synchronized vector realization. -/
noncomputable def realize : StrongVectorSubtree T where
  coordinate i := (A.selectedTree i).toStrongSubtree
  levels := A.allLevels
  levels_strictMono := A.allLevels_strict
  synchronized _ := rfl
  dimension_pos := A.dimension_pos

theorem realize_sourceLevel (i : Fin d) (k : Fin n) :
    (A.realize.coordinate i).sourceLevel k = A.frontier i k := by
  rw [realize,SelectedStrongTree.toStrongSubtree_sourceLevel]
  exact A.selectedTree_frontier i k k.isLt

/-- The ordinary realized finite-vector approximation has precisely
the union of the prescribed finite frontiers. -/
theorem realize_initialPart (i : Fin d) :
    (A.realize.coordinate i).initialPart n = ⋃ k : Fin n, A.frontier i k := by
  ext x
  constructor
  · rintro ⟨hx,k,hk,hxl⟩
    exact Set.mem_iUnion.mpr ⟨⟨k,hk⟩,(A.realize_sourceLevel i ⟨k,hk⟩) ▸
      (show x ∈ (A.realize.coordinate i).sourceLevel k from ⟨hx,hxl⟩)⟩
  · intro hx
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
    exact (A.realize.coordinate i).sourceLevel_subset_initialPart k.isLt
      ((A.realize_sourceLevel i k).symm ▸ hk)

/-- If the finite root and boundary maps are boring on the intrinsic
realization, safe completion gives a finite scheme whose projection is
exactly the intrinsic finite product. -/
theorem boring_realized {O : OrderedForest T} {B : O.BoringSystem}
    (h : O.FinitePrefixBoring B A.realize n) :
    ∃ b : O.FiniteScheme B n, ∀ i, b.projectionCarrier i = ⋃ k : Fin n, A.frontier i k := by
  obtain ⟨b,hb⟩ := OrderedForest.finitePrefixBoring_realized A.realize n h
  exact ⟨b,fun i => (hb i).trans (A.realize_initialPart i)⟩

/-- Same realization, now inside an arbitrary containing scheme,
assuming only containment of the intrinsic finite carriers. -/
theorem boring_relative_realized {O : OrderedForest T} {B : O.BoringSystem}
    (h : O.FinitePrefixBoring B A.realize n) (f : O.FullScheme B)
    (hsub : ∀ i, (⋃ k : Fin n, A.frontier i k) ⊆ (f.projection i).carrier) :
    ∃ b : O.FiniteScheme B n, (∃ m, b.RangeSubscheme (f.approx m)) ∧
      ∀ i, b.projectionCarrier i = ⋃ k : Fin n, A.frontier i k := by
  obtain ⟨a,ha⟩ := A.boring_realized h
  have hp : ∀ i, (a.extend.projection i).initialPart n ⊆ (f.projection i).carrier := by
    intro i
    change a.projectionCarrier i ⊆ (f.projection i).carrier
    rw [ha i]
    exact hsub i
  obtain ⟨b,hb,hb'⟩ := f.finiteRelativeProjection_surjective a.extend.projection
    a.extend.levels a.extend.projection_levels a.extend.levels_strict
    a.extend.projection_boring n A.dimension_pos hp
  exact ⟨b,hb,fun i => (hb' i).trans (ha i)⟩

/-- The intrinsic finite boring product maps into the finite boring
approximation type with exactly its finite carrier. -/
theorem boring_approx {O : OrderedForest T} {B : O.BoringSystem}
    (h : O.FinitePrefixBoring B A.realize n) :
    ∃ a : O.BoringStrongApprox B n, ∀ i, a.val.carriers i = ⋃ k : Fin n, A.frontier i k := by
  obtain ⟨a,ha⟩ := A.boring_realized h
  exact ⟨O.strongProjectionApprox B A.dimension_pos a,ha⟩

end IntrinsicFiniteStrongProduct
end BoringMilliken
