import BoringMilliken.PartialConeStableVector
import BoringMilliken.FreeConeRestriction

/-! # Reverse coverage of the homogeneous vector

Every selected boring ambient extension of an aligned prefix that follows
the distinguished default path is one of the tuples used by the vector.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree
set_option maxHeartbeats 1500000

variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (c : Fin (d + 1)) (n : Nat) (base : (T.without c).ProductLevel n)
  (S : ∀ i, StrongSubtree ((T.without c).coneForest n base i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels)
  (hS : (O.partialConeModel B c n base).ordered.BoringStrongProduct
    (O.partialConeModel B c n base).boringSystem S levels hs hl)

private theorem enum_cast_node {e : Nat} {U : Forest e} (R : OrderedForest U)
    {s t : Nat} (h : s = t) (z : Fin (R.width s)) (w : U.Level t)
    (hw : HEq z ((R.enum t).symm w)) :
    HEq (R.enum s z) w := by
  cases h
  have he := eq_of_heq hw
  rw [he, Equiv.apply_symm_apply]

private theorem carrier_of_heq {e : Nat} {U : Forest e}
    (S : ∀ i, StrongSubtree (U i)) {s t : Nat} (h : s = t)
    (x : U.Level s) (y : U.Level t) (he : HEq x y) :
    (x.2.1 ∈ (S x.1).carrier) ↔ (y.2.1 ∈ (S y.1).carrier) := by
  cases h
  cases he
  rfl

/-- The selected ambient extensions are covered by actual boring products
in the chosen free cone subtrees. The hypotheses here are stated entirely
in ambient coordinates, independently of the selected evolution. -/
theorem partialConeRefinement_ambient_vector_coverage
    (orig : O.BoringProductTuple B n)
    (hbase : ∀ j, (orig.1 (c.succAbove j)).1 = (base j).1)
    (hfirst : ∀ t : Fin (O.width 0), t ≠ O.rootIndexEquiv.symm c → O.rootIndexEquiv.symm c < t)
    (k : Nat) (y : (O.toLevelEvolution B).BoringRootTuple (n + levels k))
    (hxy : RootTuple.Extends (O.toLevelEvolution B) (O.parentEdges B)
      (O.boringProductRootEquiv B n orig).1 y.1)
    (hdefault : y.1 (O.rootIndexEquiv.symm c) =
      ((O.toLevelEvolution B).tail n).defaultPath
        ((O.boringProductRootEquiv B n orig).1 (O.rootIndexEquiv.symm c)) (levels k))
    (hselected : let F := (O.shiftedEdges B n).rootSetFreeCones (O.partialConeRootIndices c n base)
      let M := O.partialConeModel B c n base
      let G := O.boringConeRefinement B n F M S levels hs hl hS
      ∀ a, (O.enum (n + levels k) (y.1 a)).2.1 ∈
        (G (O.enum (n + levels k) (y.1 a)).1).carrier) :
    let M := O.partialConeModel B c n base
    ∃ v : M.ordered.BoringProductTuple M.boringSystem (levels k),
      (∀ j, (v.1 j).1 ∈ (S j).carrier) ∧
      y = RootTuple.rootSetPrefixTuple (O.toLevelEvolution B) (O.shiftedEdges B n)
        (O.boringProductRootEquiv B n orig) (O.partialConeRootIndices c n base)
        ((O.boringProductRootEquiv B n orig).1 (O.rootIndexEquiv.symm c))
        (O.partialCone_lex_first_left B c n base orig hfirst) (levels k)
        (M.boringProductEquiv (levels k) v) := by
  let E := O.toLevelEvolution B
  let D := O.shiftedEdges B n
  let roots := O.partialConeRootIndices c n base
  let F := D.rootSetFreeCones roots
  let M := O.partialConeModel B c n base
  let x := O.boringProductRootEquiv B n orig
  let a := O.rootIndexEquiv.symm c
  obtain ⟨w, hw⟩ := FreeConeSelection.restrict_boring_extension
    (O.parentEdges B) F x y hxy
  let v := (M.boringProductEquiv (levels k)).symm w
  have hv : M.boringProductEquiv (levels k) v = w :=
    (M.boringProductEquiv (levels k)).apply_symm_apply w
  have hroot (j : Fin d) : x.1 (O.rootIndexEquiv.symm (c.succAbove j)) =
      (F.index 0).index (M.ordered.rootIndexEquiv.symm j) :=
    (O.partialCone_product_base_index B c n base orig j (hbase j)).trans
      (O.partialCone_root_index B c n base j).symm
  have hend (j : Fin d) :
      (F.index (levels k)).index (w.1 (M.ordered.rootIndexEquiv.symm j)) =
        y.1 (O.rootIndexEquiv.symm (c.succAbove j)) := hw _ _ (hroot j)
  refine ⟨v, ?_, ?_⟩
  · intro j
    let q := w.1 (M.ordered.rootIndexEquiv.symm j)
    have hmem := hselected (O.rootIndexEquiv.symm (c.succAbove j))
    rw [← hend j] at hmem
    have hm := (O.boringConeRefinement_selected_carrier_iff B n F M S levels hs hl hS (levels k) q).1 hmem
    have he := M.boringProductEquiv_component (levels k) v j
    change HEq ((M.boringProductEquiv (levels k) v).1 (M.ordered.rootIndexEquiv.symm j))
      ((M.enum (0 + levels k)).symm ⟨j, v.1 j⟩) at he
    rw [hv] at he
    have hen : HEq (M.enum (levels k) q) (⟨j, v.1 j⟩ : M.forest.Level (0 + levels k)) :=
      enum_cast_node M.ordered (Nat.zero_add _).symm q _ he
    exact (carrier_of_heq S (Nat.zero_add _).symm _ _ hen).1 hm
  · apply Subtype.ext
    funext b
    let z := RootTuple.rootSetPrefixTuple E D x roots (x.1 a)
      (O.partialCone_lex_first_left B c n base orig hfirst) (levels k)
      (M.boringProductEquiv (levels k) v)
    change y.1 b = z.1 b
    let i := O.rootIndexEquiv b
    have hb : O.rootIndexEquiv.symm i = b := O.rootIndexEquiv.symm_apply_apply b
    by_cases hc : i = c
    · have hba : b = a := hb.symm.trans (congrArg O.rootIndexEquiv.symm hc)
      rw [hba]
      exact hdefault.trans (RootTuple.rootSetPrefixTuple_branch E D x roots (x.1 a)
        (O.partialCone_lex_first_left B c n base orig hfirst) a rfl (levels k) _).symm
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hc
      have hb' : O.rootIndexEquiv.symm (c.succAbove j) = b := (congrArg O.rootIndexEquiv.symm hj).trans hb
      rw [← hb']
      have hz := RootTuple.rootSetPrefixTuple_free E D x roots (x.1 a)
        (O.partialCone_lex_first_left B c n base orig hfirst) _ _ (hroot j) (levels k)
        (M.boringProductEquiv (levels k) v)
      change z.1 (O.rootIndexEquiv.symm (c.succAbove j)) = _ at hz
      rw [hv] at hz
      exact (hend j).symm.trans hz.symm

end OrderedForest
end BoringMilliken
