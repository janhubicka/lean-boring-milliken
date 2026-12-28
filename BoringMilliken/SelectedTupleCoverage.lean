import BoringMilliken.StrongHomogeneousTransfer

/-! # Actual selected products and selected root tuples -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)
  (hlevels : StrictMono levels)

private theorem enum_index_heq {s t : Nat} (he : s = t)
    (a : Fin (O.width s)) (b : Fin (O.width t)) (hab : HEq a b) :
    HEq (O.enum s a) (O.enum t b) := by
  cases he
  cases hab
  rfl

private theorem selected_mem_of_level_heq {s t : Nat} (he : s = t)
    (p : T.Level s) (q : T.Level t) (hpq : HEq p q)
    (hq : q.2.1 ∈ (S q.1).carrier) : p.2.1 ∈ (S p.1).carrier := by
  cases he
  have hpq' : p = q := eq_of_heq hpq
  cases hpq'
  exact hq

/-- Every coordinate of an actual selected product has an index in the
selected sublevel, even when the forest root order is permuted. -/
theorem selectedProduct_indices (n : Nat) (v : O.BoringProductTuple B (levels n))
    (hv : ∀ i, (v.1 i).1 ∈ (S i).carrier) :
    ∀ a : Fin ((O.toLevelEvolution B).width 0),
      ∃ j, (O.selectedSublevel S levels n).index j =
        (O.boringProductRootEquiv B (levels n) v).1 a := by
  intro a
  let i := O.rootIndexEquiv a
  let z := (O.boringProductRootEquiv B (levels n) v).1 a
  have hidx : HEq z ((O.enum (0 + levels n)).symm ⟨i, v.1 i⟩) := by
    have h := O.boringProductRootEquiv_component B (levels n) v i
    change HEq ((O.boringProductRootEquiv B (levels n) v).1 (O.rootIndexEquiv.symm i))
      ((O.enum (0 + levels n)).symm ⟨i, v.1 i⟩) at h
    have hi : O.rootIndexEquiv.symm i = a := O.rootIndexEquiv.symm_apply_apply a
    rw [hi] at h
    exact h
  have hnode : HEq (O.enum (levels n) z) (⟨i, v.1 i⟩ : T.Level (0 + levels n)) :=
    (O.enum_index_heq (Nat.zero_add (levels n)).symm z _ hidx).trans
      (heq_of_eq ((O.enum (0 + levels n)).apply_symm_apply _))
  have hmem : (O.enum (levels n) z).2.1 ∈ (S (O.enum (levels n) z).1).carrier :=
    selected_mem_of_level_heq S (Nat.zero_add (levels n)).symm _ _ hnode (hv i)
  have hz : z ∈ O.selectedNodes S levels n := (O.selectedNodes_mem S levels n z).2 hmem
  exact (OrderedSublevel.mem_range_ofFinset (O.selectedNodes S levels n) z).2 hz

/-- A boring ambient root tuple using only selected nodes is represented
by a boring tuple in the selected evolution. -/
theorem selectedBoringTuple_surjective
    (hroot : (O.strongAmbientRootTuple B S levels hs hlevels).Boring)
    (hbound : ∀ n, let h := strongGap levels n
      let hh := strongGap_eq levels hlevels n
      (O.strongBoundaryMap B S levels hs n h hh).Boring B)
    (n : Nat) (y : (O.toLevelEvolution B).BoringRootTuple (levels n))
    (hy : ∀ a, ∃ j, (O.selectedSublevel S levels n).index j = y.1 a) :
    ∃ x : (O.strongEvolution B S levels hs hlevels).BoringRootTuple n,
      O.strongBoringRootTupleToAmbient B S levels hs hlevels hroot hbound n x = y := by
  let E := O.strongEvolution B S levels hs hlevels
  let roots := O.strongRootToAmbient S levels hs B hlevels
  let f : E.RootTuple n := fun a => Classical.choose (hy (roots a))
  have hf (a : Fin (E.width 0)) :
      (O.selectedSublevel S levels n).index (f a) = y.1 (roots a) :=
    Classical.choose_spec (hy (roots a))
  have hfy : O.strongRootTupleToAmbient B S levels hs hlevels n f = y.1 := by
    funext a
    let b := roots.symm a
    have hb := hf b
    rw [roots.apply_symm_apply a] at hb
    exact hb
  have hbor : f.Boring := O.strongRootTuple_boring_of_ambient B S levels hs hlevels n f (hfy.symm ▸ y.2)
  refine ⟨⟨f, hbor⟩, ?_⟩
  exact Subtype.ext hfy

end OrderedForest
end BoringMilliken
