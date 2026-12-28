import BoringMilliken.StrongTupleComparison

/-! # The root map of a synchronized strong product subtree -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)
  (hlevels : StrictMono levels)

/-- The actual product tuple of the selected subtree roots. -/
def strongRootProduct : T.ProductLevel (0 + levels 0) := fun i =>
  ⟨(S i).root, by simpa only [Nat.zero_add, hs i] using (S i).root_level⟩

private theorem enum_same_node_heq {s t : Nat} (he : s = t) (i : Fin d)
    (x : T i) (hx : (T i).level x = s) (hy : (T i).level x = t) :
    HEq ((O.enum s).symm ⟨i, ⟨x, hx⟩⟩) ((O.enum t).symm ⟨i, ⟨x, hy⟩⟩) := by
  cases he
  rfl

private theorem rootProduct_index_heq (i : Fin d) :
    HEq ((O.enum (0 + levels 0)).symm ⟨i, strongRootProduct S levels hs i⟩)
      (O.strongRootIndex S levels hs i) := by
  exact O.enum_same_node_heq (Nat.zero_add _) i (S i).root _ _

/-- The selected-root tuple really is the root-indexed form of the actual
product of strong-subtree roots. -/
theorem strongRootProduct_toRoot_heq :
    HEq (O.productToRoot B (strongRootProduct S levels hs))
      (O.strongAmbientRootTuple B S levels hs hlevels) := by
  apply Function.hfunext rfl
  intro a b hab
  cases hab
  let roots := O.strongRootToAmbient S levels hs B hlevels
  let j := roots.symm a
  have hc : O.strongRootCoord S levels j = O.rootIndexEquiv a := by
    have h := O.strongRootToAmbient_coord S levels hs B hlevels j
    rw [roots.apply_symm_apply a] at h
    exact h.symm
  have hj := O.selectedRoot_index_eq S levels hs j
  rw [hc] at hj
  change HEq ((O.enum (0 + levels 0)).symm
      ⟨O.rootIndexEquiv a, strongRootProduct S levels hs (O.rootIndexEquiv a)⟩)
    ((O.selectedSublevel S levels 0).index j)
  exact (O.rootProduct_index_heq S levels hs (O.rootIndexEquiv a)).trans (heq_of_eq hj.symm)

/-- The root-boringness hypothesis is exactly boringness of the product
of roots of the selected strong subtrees. -/
theorem strongAmbientRootTuple_boring_iff_product :
    (O.strongAmbientRootTuple B S levels hs hlevels).Boring ↔
      (O.productToRoot B (strongRootProduct S levels hs)).Boring := by
  exact (RootTuple.boring_heq (O.toLevelEvolution B).tail_zero rfl
    (O.strongRootProduct_toRoot_heq B S levels hs hlevels)).symm

/-- Equivalently, the root-boringness hypothesis is boringness of the
actual extension map from the ambient roots to the selected roots. -/
theorem strongAmbientRootTuple_boring_iff_endpoint :
    (O.strongAmbientRootTuple B S levels hs hlevels).Boring ↔
      (O.rootTupleEndpoint B (O.productToRoot B (strongRootProduct S levels hs))
        (O.productToRoot_follows B (strongRootProduct S levels hs))).Boring B :=
  (O.strongAmbientRootTuple_boring_iff_product B S levels hs hlevels).trans
    (O.product_boring_iff_endpoint B (strongRootProduct S levels hs))

end OrderedForest
end BoringMilliken
