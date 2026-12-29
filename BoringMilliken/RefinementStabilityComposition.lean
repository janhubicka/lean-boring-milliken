import BoringMilliken.RefinementTupleComposition

/-! # Individual tuple stability commutes with geometric composition -/
namespace BoringMilliken
open LevelEvolution

namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} {X : StabilizationState d κ}

namespace Refinement
variable (R : X.Refinement) (Q : R.target.Refinement)

/-- A node of the actual selected forest, projected to the original forest. -/
theorem targetAncestor_iff (m n : Nat)
    (a : Fin (R.target.ordered.width m)) (b : Fin (R.target.ordered.width n)) :
    R.target.forest.Ancestor (R.target.ordered.enum m a) (R.target.ordered.enum n b) ↔
      X.forest.Ancestor
        (X.ordered.enum (R.levels m) ((X.ordered.selectedSublevel R.trees R.levels m).index a))
        (X.ordered.enum (R.levels n) ((X.ordered.selectedSublevel R.trees R.levels n).index b)) := by
  have he := X.forest.selectedStrongLevelEquiv_ancestor_iff R.trees R.levels R.levels_eq
    (R.target.ordered.enum m a) (R.target.ordered.enum n b)
  have ha : ((X.forest.selectedStrongLevelEquiv R.trees R.levels R.levels_eq m)
      (R.target.ordered.enum m a)).1 =
      X.ordered.enum (R.levels m) ((X.ordered.selectedSublevel R.trees R.levels m).index a) :=
    X.ordered.selectedStrongEnum_ambient R.trees R.levels R.levels_eq m a
  have hb : ((X.forest.selectedStrongLevelEquiv R.trees R.levels R.levels_eq n)
      (R.target.ordered.enum n b)).1 =
      X.ordered.enum (R.levels n) ((X.ordered.selectedSublevel R.trees R.levels n).index b) :=
    X.ordered.selectedStrongEnum_ambient R.trees R.levels R.levels_eq n b
  rw [ha, hb] at he
  exact he

/-- The composite node casts preserve and reflect ancestry. -/
theorem compositeAncestor_iff (m n : Nat)
    (a : Fin ((R.compose Q).target.ordered.width m))
    (b : Fin ((R.compose Q).target.ordered.width n)) :
    (R.compose Q).target.forest.Ancestor
      ((R.compose Q).target.ordered.enum m a) ((R.compose Q).target.ordered.enum n b) ↔
      Q.target.forest.Ancestor
        (Q.target.ordered.enum m (R.compositeIndex Q m a))
        (Q.target.ordered.enum n (R.compositeIndex Q n b)) := by
  let C := R.compose Q
  have hc := C.targetAncestor_iff m n a b
  have hq := Q.targetAncestor_iff m n (R.compositeIndex Q m a) (R.compositeIndex Q n b)
  have hr := R.targetAncestor_iff (Q.levels m) (Q.levels n)
    ((R.target.ordered.selectedSublevel Q.trees Q.levels m).index (R.compositeIndex Q m a))
    ((R.target.ordered.selectedSublevel Q.trees Q.levels n).index (R.compositeIndex Q n b))
  change (_ ↔ X.forest.Ancestor
    (X.ordered.enum (C.levels m) ((R.iteratedSublevel Q m).index (R.compositeIndex Q m a)))
    (X.ordered.enum (C.levels n) ((R.iteratedSublevel Q n).index (R.compositeIndex Q n b)))) at hr
  rw [R.compositeIndex_spec Q m a, R.compositeIndex_spec Q n b] at hr
  exact hc.trans (hr.symm.trans hq.symm)

/-- Coordinatewise tuple extension is invariant under the canonical
bijection of all boring tuples. -/
theorem compositeExtends_iff (m h : Nat)
    (x : (R.compose Q).target.Tuple m) (y : (R.compose Q).target.Tuple (m + h)) :
    RootTuple.Extends (R.compose Q).target.evolution
      ((R.compose Q).target.ordered.parentEdges (R.compose Q).target.boring) x.1 y.1 ↔
    RootTuple.Extends Q.target.evolution (Q.target.ordered.parentEdges Q.target.boring)
      (R.compositeTupleEquiv Q m x).1 (R.compositeTupleEquiv Q (m + h) y).1 := by
  let C := R.compose Q
  let x' := R.compositeTupleEquiv Q m x
  let y' := R.compositeTupleEquiv Q (m + h) y
  let e := finCongr (R.compositeWidth_eq Q 0)
  constructor
  · intro hx b
    obtain ⟨a, rfl⟩ := e.surjective b
    change _ = x'.1 (R.compositeIndex Q 0 a)
    have ha := C.target.ordered.shifted_root_ancestor C.target.boring m h (y.1 a)
    have hh := hx a
    change (C.target.ordered.shiftedEdges C.target.boring m).root h (y.1 a) = x.1 a at hh
    rw [hh] at ha
    have hc := (R.compositeAncestor_iff Q m (m + h) (x.1 a) (y.1 a)).1 ha
    rw [← R.compositeTupleEquiv_val Q m x a, ← R.compositeTupleEquiv_val Q (m + h) y a] at hc
    exact Q.target.ordered.shifted_root_eq_of_ancestor Q.target.boring m h _ _ hc
  · intro hy a
    have ha := Q.target.ordered.shifted_root_ancestor Q.target.boring m h (y'.1 (R.compositeIndex Q 0 a))
    have hh := hy (R.compositeIndex Q 0 a)
    change (Q.target.ordered.shiftedEdges Q.target.boring m).root h (y'.1 (R.compositeIndex Q 0 a)) =
      x'.1 (R.compositeIndex Q 0 a) at hh
    rw [hh] at ha
    change Q.target.forest.Ancestor (Q.target.ordered.enum m ((R.compositeTupleEquiv Q m x).1
      (R.compositeIndex Q 0 a))) (Q.target.ordered.enum (m+h) ((R.compositeTupleEquiv Q (m+h) y).1
      (R.compositeIndex Q 0 a))) at ha
    rw [R.compositeTupleEquiv_val Q m x a, R.compositeTupleEquiv_val Q (m + h) y a] at ha
    have hc := (R.compositeAncestor_iff Q m (m + h) (x.1 a) (y.1 a)).2 ha
    exact C.target.ordered.shifted_root_eq_of_ancestor C.target.boring m h _ _ hc

/-- The distinguished first root is identified by the same root cast. -/
theorem compositeFirst_eq :
    R.compositeIndex Q 0 (R.compose Q).target.first = Q.target.first := by
  apply (Q.roots.trans R.roots).injective
  change R.roots (Q.roots (R.compositeIndex Q 0 (R.compose Q).target.first)) =
    R.roots (Q.roots Q.target.first)
  rw [← R.compositeRoots_eq Q]
  change (R.compose Q).roots ((R.compose Q).roots.symm X.first) =
    R.roots (Q.roots (Q.roots.symm (R.roots.symm X.first)))
  exact ((R.compose Q).roots.apply_symm_apply X.first).trans
    ((congrArg R.roots (Q.roots.apply_symm_apply (R.roots.symm X.first))).trans
      (R.roots.apply_symm_apply X.first)).symm


/-- Following the default path in the first component is the same
condition on corresponding boring tuples. -/
theorem compositeFirstDefault_iff (m h : Nat)
    (x : (R.compose Q).target.Tuple m) (y : (R.compose Q).target.Tuple (m + h)) :
    y.1 (R.compose Q).target.first =
      ((R.compose Q).target.evolution.tail m).defaultPath (x.1 (R.compose Q).target.first) h ↔
    (R.compositeTupleEquiv Q (m + h) y).1 Q.target.first =
      (Q.target.evolution.tail m).defaultPath ((R.compositeTupleEquiv Q m x).1 Q.target.first) h := by
  let a := (R.compose Q).target.first
  have hx : (R.compositeTupleEquiv Q m x).1 Q.target.first = R.compositeIndex Q m (x.1 a) :=
    (congrArg (R.compositeTupleEquiv Q m x).1 (R.compositeFirst_eq Q)).symm.trans
      (R.compositeTupleEquiv_val Q m x a)
  have hy : (R.compositeTupleEquiv Q (m + h) y).1 Q.target.first = R.compositeIndex Q (m+h) (y.1 a) :=
    (congrArg (R.compositeTupleEquiv Q (m+h) y).1 (R.compositeFirst_eq Q)).symm.trans
      (R.compositeTupleEquiv_val Q (m+h) y a)
  rw [hx, hy, ← R.compositeTargetDefaultPath_eq Q m (x.1 a) h]
  constructor
  · exact congrArg (R.compositeIndex Q (m+h))
  · intro hh
    exact (finCongr (R.compositeWidth_eq Q (m+h))).injective (show _ = _ from hh)

/-- Stability is invariant under the exact boring tuple equivalence;
this includes all extensions, not just the current tuple's colour. -/
theorem compositeStable_iff (m : Nat) (x : (R.compose Q).target.Tuple m) :
    (R.compose Q).target.Stable m x ↔ Q.target.Stable m (R.compositeTupleEquiv Q m x) := by
  let C := R.compose Q
  constructor
  · intro hx h y hy hd
    obtain ⟨z, rfl⟩ := (R.compositeTupleEquiv Q (m + h)).surjective y
    have hh := hx h z ((R.compositeExtends_iff Q m h x z).2 hy)
      ((R.compositeFirstDefault_iff Q m h x z).2 hd)
    exact (R.compositeTupleEquiv_colour Q (m+h) z).symm.trans
      (hh.trans (R.compositeTupleEquiv_colour Q m x))
  · intro hx h z hz hd
    have hh := hx h (R.compositeTupleEquiv Q (m+h) z)
      ((R.compositeExtends_iff Q m h x z).1 hz)
      ((R.compositeFirstDefault_iff Q m h x z).1 hd)
    exact (R.compositeTupleEquiv_colour Q (m+h) z).trans
      (hh.trans (R.compositeTupleEquiv_colour Q m x).symm)

/-- In particular, stability of an entire level of the iterated
forest is exactly stability of that level of the actual composite. -/
theorem compositeStableLevel_iff (m : Nat) :
    (∀ x : (R.compose Q).target.Tuple m, (R.compose Q).target.Stable m x) ↔
      (∀ y : Q.target.Tuple m, Q.target.Stable m y) := by
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := (R.compositeTupleEquiv Q m).surjective y
    exact (R.compositeStable_iff Q m x).1 (h x)
  · intro h x
    exact (R.compositeStable_iff Q m x).2 (h _)

end Refinement
end StabilizationState
end BoringMilliken
