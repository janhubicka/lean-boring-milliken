import BoringMilliken.RefinementComposition
import BoringMilliken.SublevelRange
import BoringMilliken.SublevelTransport

/-! # Exact enumeration of a composite refinement

The actual composite carrier at every level is exactly the ordered
selection obtained by selecting twice. Equality here includes the
canonical width and ordered index casts, not merely a bijection of
unordered node sets.
-/
namespace BoringMilliken
namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} {X : StabilizationState d κ}

namespace Refinement
variable (R : X.Refinement) (Q : R.target.Refinement)

/-- The selection obtained by enumerating the first selected level and
then the second selected level. -/
noncomputable abbrev iteratedSublevel (n : Nat) :=
  (X.ordered.selectedSublevel R.trees R.levels (Q.levels n)).compose
    (R.target.ordered.selectedSublevel Q.trees Q.levels n)

/-- The direct selection in the geometric composite. -/
noncomputable abbrev compositeSublevel (n : Nat) :=
  X.ordered.selectedSublevel (R.compose Q).trees (R.compose Q).levels n

/-- An iterated selected node is in the actual composite, and every
composite node occurs in the iterated selection. -/
theorem compositeSublevel_range (n : Nat) :
    Set.range (R.compositeSublevel Q n).index =
      Set.range (R.iteratedSublevel Q n).index := by
  let O := X.ordered
  let A := R.target.ordered
  let e := O.selectedSublevel R.trees R.levels (Q.levels n)
  let f := A.selectedSublevel Q.trees Q.levels n
  let c := R.compositeSublevel Q n
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    have hc := O.selectedSublevel_mem (R.compose Q).trees (R.compose Q).levels n i
    have hm : c.index i ∈ O.selectedNodes R.trees R.levels (Q.levels n) :=
      (O.selectedNodes_mem R.trees R.levels (Q.levels n) _).2
        (R.compose_carrier_subset Q (O.enum (R.levels (Q.levels n)) (c.index i)).1 hc)
    obtain ⟨a, ha⟩ := (OrderedSublevel.mem_range_ofFinset
      (O.selectedNodes R.trees R.levels (Q.levels n)) (c.index i)).2 hm
    change e.index a = c.index i at ha
    have hcomp := X.ordered.composeStrong_mem_iff X.boring R.trees R.levels R.levels_eq
      R.strictMono Q.trees (Q.levels n) a
    have ha' : (O.enum (R.levels (Q.levels n)) (e.index a)).2.1 ∈
        ((R.compose Q).trees (O.enum (R.levels (Q.levels n)) (e.index a)).1).carrier := by
      rw [ha]
      exact hc
    have hq := hcomp.1 ha'
    have hqa := (A.selectedNodes_mem Q.trees Q.levels n a).2 hq
    obtain ⟨b, hb⟩ := (OrderedSublevel.mem_range_ofFinset
      (A.selectedNodes Q.trees Q.levels n) a).2 hqa
    change f.index b = a at hb
    exact ⟨b, (congrArg e.index hb).trans ha⟩
  · rintro ⟨b, rfl⟩
    let a := f.index b
    have hq := A.selectedSublevel_mem Q.trees Q.levels n b
    have hcomp := X.ordered.composeStrong_mem_iff X.boring R.trees R.levels R.levels_eq
      R.strictMono Q.trees (Q.levels n) a
    have hm := hcomp.2 hq
    have hmc := (O.selectedNodes_mem (R.compose Q).trees (R.compose Q).levels n (e.index a)).2 hm
    exact (OrderedSublevel.mem_range_ofFinset
      (O.selectedNodes (R.compose Q).trees (R.compose Q).levels n) (e.index a)).2 hmc

/-- The composite and twice-selected actual forest have identical widths. -/
theorem compositeWidth_eq (n : Nat) :
    (R.compose Q).target.ordered.width n = Q.target.ordered.width n :=
  (R.compositeSublevel Q n).range_card_eq (R.iteratedSublevel Q n)
    (R.compositeSublevel_range Q n)

/-- Cast from the composite forest's index to the very same index in the
twice-selected forest. -/
noncomputable def compositeIndex (n : Nat) (i : Fin ((R.compose Q).target.ordered.width n)) :
    Fin (Q.target.ordered.width n) := Fin.cast (R.compositeWidth_eq Q n) i

/-- With canonical casts, the ambient index of the actual composite node
is exactly the index obtained by projecting twice. -/
theorem compositeIndex_spec (n : Nat)
    (i : Fin ((R.compose Q).target.ordered.width n)) :
    (R.iteratedSublevel Q n).index (R.compositeIndex Q n i) =
      (R.compositeSublevel Q n).index i :=
  (R.compositeSublevel Q n).range_index_eq_cast (R.iteratedSublevel Q n)
    (R.compositeSublevel_range Q n) i

/-- Equality of the actual sublevel structures across the canonical
width identification. -/
theorem compositeSublevel_heq (n : Nat) :
    HEq (R.compositeSublevel Q n) (R.iteratedSublevel Q n) :=
  (R.compositeSublevel Q n).heq_of_range_eq (R.iteratedSublevel Q n)
    (R.compositeSublevel_range Q n)

end Refinement
end StabilizationState
end BoringMilliken
