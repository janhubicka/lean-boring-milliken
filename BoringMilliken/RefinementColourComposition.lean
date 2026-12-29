import BoringMilliken.RefinementDefaultComposition

/-! # Root and colour projection of a geometric composite

The canonical identification preserves tree coordinates and original
root indices. For corresponding boring tuples, the colour read through
the composite is literally the colour read through both refinements.
-/
namespace BoringMilliken
namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} {X : StabilizationState d κ}

namespace Refinement
variable (R : X.Refinement) (Q : R.target.Refinement)

/-- The coordinate of a composite selected node equals the coordinate
of its corresponding twice-selected node. -/
theorem compositeIndex_coord (n : Nat)
    (i : Fin ((R.compose Q).target.ordered.width n)) :
    ((R.compose Q).target.ordered.enum n i).1 =
      (Q.target.ordered.enum n (R.compositeIndex Q n i)).1 := by
  let C := R.compose Q
  let O := X.ordered
  let A := R.target.ordered
  let j := R.compositeIndex Q n i
  let a := (A.selectedSublevel Q.trees Q.levels n).index j
  have hc := O.selectedStrongEnum_ambient C.trees C.levels C.levels_eq n i
  have hq := A.selectedStrongEnum_ambient Q.trees Q.levels Q.levels_eq n j
  have hr := O.selectedStrongEnum_ambient R.trees R.levels R.levels_eq (Q.levels n) a
  have hc' : (C.target.ordered.enum n i).1 =
      (O.enum (C.levels n) ((R.compositeSublevel Q n).index i)).1 :=
    congrArg (fun z : X.forest.Level (C.levels n) => z.1) hc
  have hq' : (Q.target.ordered.enum n j).1 =
      (A.enum (Q.levels n) a).1 :=
    congrArg (fun z : R.target.forest.Level (Q.levels n) => z.1) hq
  have hr' : (A.enum (Q.levels n) a).1 =
      (O.enum (R.levels (Q.levels n)) ((R.iteratedSublevel Q n).index j)).1 :=
    congrArg (fun z : X.forest.Level (R.levels (Q.levels n)) => z.1) hr
  have he := congrArg (fun x => (O.enum (C.levels n) x).1) (R.compositeIndex_spec Q n i)
  exact hc'.trans (he.symm.trans (hr'.symm.trans hq'.symm))

/-- The composite root-to-original-root equivalence is the iterated
root equivalence under the canonical identification of selected roots. -/
theorem compositeRoots_eq (i : Fin ((R.compose Q).target.ordered.width 0)) :
    (R.compose Q).roots i = R.roots (Q.roots (R.compositeIndex Q 0 i)) := by
  let O := X.ordered
  let A := R.target.ordered
  let C := R.compose Q
  let j := R.compositeIndex Q 0 i
  have hc := O.selected_rootIndex_coord X.boring C.trees C.levels C.levels_eq C.strictMono i
  have hq := A.selected_rootIndex_coord R.target.boring Q.trees Q.levels Q.levels_eq Q.strictMono j
  have hr := O.selected_rootIndex_coord X.boring R.trees R.levels R.levels_eq R.strictMono (Q.roots j)
  have he : C.target.ordered.rootIndexEquiv i = Q.target.ordered.rootIndexEquiv j :=
    R.compositeIndex_coord Q 0 i
  apply O.rootIndexEquiv.injective
  exact hc.symm.trans (he.trans (hq.trans hr))

/-- The ambient tuple projection is exactly the ordered-sublevel index
at each corresponding root. -/
theorem ambientTuple_index (n : Nat) (x : R.target.Tuple n)
    (a : Fin (R.target.ordered.width 0)) :
    (R.ambientTuple n x).1 (R.roots a) =
      (X.ordered.selectedSublevel R.trees R.levels n).index (x.1 a) := by
  apply (X.ordered.enum (R.levels n)).injective
  exact (R.ambientTuple_node n x a).trans
    (X.ordered.selectedStrongEnum_ambient R.trees R.levels R.levels_eq n (x.1 a))

/-- For corresponding boring tuples, the composite and iterated
pullbacks are exactly the same original boring tuple. The hypothesis
is only equality of the tuple indices after their canonical casts. -/
theorem compositeAmbientTuple_eq (n : Nat) (x : (R.compose Q).target.Tuple n)
    (y : Q.target.Tuple n)
    (hxy : ∀ a, y.1 (R.compositeIndex Q 0 a) = R.compositeIndex Q n (x.1 a)) :
    (R.compose Q).ambientTuple n x = R.ambientTuple (Q.levels n) (Q.ambientTuple n y) := by
  let C := R.compose Q
  apply Subtype.ext
  funext a
  let b := C.roots.symm a
  let j := R.compositeIndex Q 0 b
  have hb : C.roots b = a := C.roots.apply_symm_apply a
  have hj : R.roots (Q.roots j) = a := (R.compositeRoots_eq Q b).symm.trans hb
  have hl := C.ambientTuple_index n x b
  rw [hb] at hl
  have hr := R.ambientTuple_index (Q.levels n) (Q.ambientTuple n y) (Q.roots j)
  rw [hj] at hr
  have hq := Q.ambientTuple_index n y j
  have he := R.compositeIndex_spec Q n (x.1 b)
  -- Apply the coordinate hypothesis at the composite root b.
  have hval := hxy b
  have hq' := congrArg (X.ordered.selectedSublevel R.trees R.levels (Q.levels n)).index hq
  change _ = (R.iteratedSublevel Q n).index (y.1 j) at hq'
  have hval' := congrArg (R.iteratedSublevel Q n).index hval
  exact hl.trans (he.symm.trans (hval'.symm.trans (hq'.symm.trans hr.symm)))

/-- The same tuple-coordinate correspondence preserves the original
colour, without any further hypothesis about the colouring. -/
theorem compositeColour_eq (n : Nat) (x : (R.compose Q).target.Tuple n)
    (y : Q.target.Tuple n)
    (hxy : ∀ a, y.1 (R.compositeIndex Q 0 a) = R.compositeIndex Q n (x.1 a)) :
    (R.compose Q).target.colour n x = Q.target.colour n y :=
  congrArg (X.colour ((R.compose Q).levels n)) (R.compositeAmbientTuple_eq Q n x y hxy)

end Refinement
end StabilizationState
end BoringMilliken
