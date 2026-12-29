import BoringMilliken.SelectedForestLevels

/-! # Composition of actual strong trees

Compression keeps every selected node and its original ancestry. A strong
tree in the identity compression of a strong tree therefore lifts to a
strong tree in the original ambient tree, with the composed level map.
This is geometry alone; no Ramsey or boringness assumption is used.
-/
namespace BoringMilliken
open Milliken
open Milliken.GeneralTree
open Milliken.GeneralTree.CompressedSourceSelection

namespace StrongComposition
variable {U : AmbientTree} (S : StrongSubtree U)

noncomputable abbrev Compressed := compressedAmbientTree S sourceIdentity

def value (x : Compressed S) : U := nodeValue S sourceIdentity x

theorem value_injective : Function.Injective (value S) :=
  nodeValue_injective S sourceIdentity

theorem value_le_iff (x y : Compressed S) :
    value S x ≤ value S y ↔ x ≤ y :=
  (node_le_iff S sourceIdentity x y).symm

theorem value_mem (x : Compressed S) : value S x ∈ S.carrier := x.2.2.1

theorem value_level (x : Compressed S) :
    U.level (value S x) = S.levels ((Compressed S).level x) := by
  rw [compressedAmbient_level_eq_index S sourceIdentity x]
  exact x.2.2.2

/-- Each original immediate-child cone has exactly one compressed child
of the given selected node. -/
theorem child_above_unique (x : Compressed S) (y : U) (hy : value S x ⋖ y) :
    ∃! z : Compressed S, x ⋖ z ∧ y ≤ value S z := by
  obtain ⟨z, hz, hu⟩ := S.successor_unique x.1 (value S x)
    (value_mem S x) x.2.2.2 y hy
  let w : Compressed S := ⟨x.1 + 1, ⟨z, hz.1, hz.2.1⟩⟩
  refine ⟨w, ⟨(node_covBy_iff S sourceIdentity x w).2
    ⟨(value_le_iff S x w).1 (hy.le.trans hz.2.2), rfl⟩, hz.2.2⟩, ?_⟩
  intro t ht
  apply value_injective S
  apply hu
  refine ⟨value_mem S t, ?_, ht.2⟩
  have hi := (node_covBy_iff S sourceIdentity x t).1 ht.1 |>.2
  exact t.2.2.2.trans (congrArg S.levels hi)

/-- A later selected descendant above an original child passes through
the unique compressed child in that original child's cone. -/
theorem child_above_le (x t : Compressed S) (y : U)
    (hy : value S x ⋖ y) (ht : y ≤ value S t)
    (z : Compressed S) (hz : x ⋖ z) (hyz : y ≤ value S z) : z ≤ t := by
  have hxt : x ≤ t := (value_le_iff S x t).1 (hy.le.trans ht)
  have hne : x ≠ t := by
    intro he
    exact hy.lt.not_ge (he ▸ ht)
  have hi := nodeIndex_lt_of_lt S sourceIdentity (lt_of_le_of_ne hxt hne)
  let a := nodeAncestor S sourceIdentity (Nat.succ_le_of_lt hi) t rfl
  have hat : a ≤ t := nodeAncestor_le S sourceIdentity _ _ _
  have hx_a : x ≤ a :=
    node_le_ancestor_of_index_le S sourceIdentity t x hxt (Nat.succ_le_of_lt hi) (Nat.le_succ _)
  have hxa : x ⋖ a := (node_covBy_iff S sourceIdentity x a).2 ⟨hx_a, rfl⟩
  have hya : y ≤ value S a := by
    rcases le_total_of_directed ht ((value_le_iff S a t).2 hat) with h | h
    · have hlev : U.level (value S a) ≤ U.level y := U.level_mono h
      have ha : U.level (value S a) = S.levels (x.1 + 1) := a.2.2.2
      have hy' := U.level_covBy hy
      have hx' : U.level (value S x) = S.levels x.1 := x.2.2.2
      have hinc : S.levels x.1 < S.levels (x.1 + 1) := S.levels_strictMono (Nat.lt_succ_self x.1)
      have he : U.level (value S a) = U.level y := by omega
      exact le_of_eq (U.eq_of_le_of_level_eq h he).symm
    · exact h
  obtain ⟨w, _, hu⟩ := child_above_unique S x y hy
  have haz : a = z := (hu a ⟨hxa, hya⟩).trans (hu z ⟨hz, hyz⟩).symm
  exact haz ▸ hat

/-- Lift a strong tree in the selected forest to an actual strong subtree
of the original tree. Its carrier is exactly the projected carrier. -/
noncomputable def compose (Q : StrongSubtree (Compressed S)) : StrongSubtree U where
  carrier := value S '' Q.carrier
  levels := S.levels ∘ Q.levels
  levels_strictMono := S.levels_strictMono.comp Q.levels_strictMono
  root := value S Q.root
  root_mem := ⟨Q.root, Q.root_mem, rfl⟩
  root_level := (value_level S Q.root).trans (congrArg S.levels Q.root_level)
  root_below := by
    rintro _ ⟨x, hx, rfl⟩
    exact (value_le_iff S Q.root x).2 (Q.root_below x hx)
  carrier_levels := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := Q.carrier_levels x hx
    exact ⟨n, (value_level S x).trans (congrArg S.levels hn)⟩
  predecessor_exists := by
    rintro n _ ⟨z, hz, rfl⟩ hlev
    have hzlev := S.levels_strictMono.injective ((value_level S z).symm.trans hlev)
    obtain ⟨x, hx, hl, hle⟩ := Q.predecessor_exists n z hz hzlev
    exact ⟨value S x, ⟨x, hx, rfl⟩, (value_level S x).trans (congrArg S.levels hl),
      (value_le_iff S x z).2 hle⟩
  successor_unique := by
    rintro n _ ⟨x, hx, rfl⟩ hlev y hy
    have hxlev := S.levels_strictMono.injective ((value_level S x).symm.trans hlev)
    obtain ⟨z, hz, _⟩ := child_above_unique S x y hy
    obtain ⟨w, hw, hu⟩ := Q.successor_unique n x hx hxlev z hz.1
    refine ⟨value S w, ⟨⟨w, hw.1, rfl⟩,
      (value_level S w).trans (congrArg S.levels hw.2.1),
      hz.2.trans ((value_le_iff S z w).2 hw.2.2)⟩, ?_⟩
    rintro _ ⟨⟨t, ht, rfl⟩, htl, hyt⟩
    have htlev := S.levels_strictMono.injective ((value_level S t).symm.trans htl)
    exact congrArg (value S) (hu t ⟨ht, htlev, child_above_le S x t y hy hyt z hz.1 hz.2⟩)

/-- The composed carrier is actually nested in the original carrier. -/
theorem compose_subset (Q : StrongSubtree (Compressed S)) :
    (compose S Q).carrier ⊆ S.carrier := by
  rintro _ ⟨x, _, rfl⟩
  exact value_mem S x

/-- No ghost nodes or additional thinning at a composed source level. -/
theorem compose_sourceLevel (Q : StrongSubtree (Compressed S)) (n : Nat) :
    (compose S Q).sourceLevel n = value S '' Q.sourceLevel n := by
  ext u
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hl⟩
    exact ⟨x, ⟨hx, S.levels_strictMono.injective ((value_level S x).symm.trans hl)⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hl⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (value_level S x).trans (congrArg S.levels hl)⟩

end StrongComposition
end BoringMilliken
