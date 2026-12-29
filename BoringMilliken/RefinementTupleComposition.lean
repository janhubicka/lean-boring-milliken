import BoringMilliken.RefinementColourComposition

/-! # Exact boring tuple equivalence of composed refinements

The canonical index identification does not require either tuple to be
known in advance to be boring. Boringness is characterized by the
common original tuple, so the equivalence preserves and reflects it.
-/
namespace BoringMilliken
open LevelEvolution

namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} {X : StabilizationState d κ}

namespace Refinement
variable (R : X.Refinement)

/-- Project an arbitrary root-indexed endpoint tuple into the preceding
forest, without requiring the tuple to be boring. -/
noncomputable def rawAmbientTuple (n : Nat) (x : R.target.evolution.RootTuple n) :
    X.evolution.RootTuple (R.levels n) :=
  X.ordered.strongRootTupleToAmbient X.boring R.trees R.levels R.levels_eq R.strictMono n x

@[simp] theorem rawAmbientTuple_index (n : Nat) (x : R.target.evolution.RootTuple n)
    (a : Fin (R.target.ordered.width 0)) :
    R.rawAmbientTuple n x (R.roots a) =
      (X.ordered.selectedSublevel R.trees R.levels n).index (x a) :=
  X.ordered.strongRootTupleToAmbient_apply X.boring R.trees R.levels R.levels_eq R.strictMono n x a

/-- Raw tuple boringness is equivalent to ambient boringness in the
actual selected forest, as well as in the unrelabeled selected evolution. -/
theorem rawAmbientTuple_boring_iff (n : Nat) (x : R.target.evolution.RootTuple n) :
    x.Boring ↔ (R.rawAmbientTuple n x).Boring := by
  let E := R.selectedEvolution
  let O := X.ordered
  let D := fun k i => R.target.ordered.Child k i
  let e := fun k i => O.selectedForestChildEquiv X.boring R.trees R.levels R.levels_eq R.strictMono k i
  have he : R.target.evolution = E.relabel D e :=
    O.selectedStrongEvolution_eq_relabel X.boring R.trees R.levels R.levels_eq R.strictMono
  exact (RootTuple.boring_heq he rfl (HEq.rfl : HEq x x)).trans
    ((RootTuple.relabel_boring_iff E D e x).trans
      (O.strongRootTuple_boring_iff_ambient X.boring R.trees R.levels R.levels_eq R.strictMono
        R.isBoring.ambient_root_boring R.isBoring.boundary_boring n x))

variable (Q : R.target.Refinement)

/-- Identify all raw endpoint tuples via the canonical root and level casts. -/
noncomputable def compositeRawTupleEquiv (n : Nat) :
    (R.compose Q).target.evolution.RootTuple n ≃ Q.target.evolution.RootTuple n :=
  Equiv.arrowCongr (finCongr (R.compositeWidth_eq Q 0)) (finCongr (R.compositeWidth_eq Q n))

theorem compositeRawTupleEquiv_val (n : Nat) (x : (R.compose Q).target.evolution.RootTuple n)
    (a : Fin ((R.compose Q).target.ordered.width 0)) :
    R.compositeRawTupleEquiv Q n x (R.compositeIndex Q 0 a) =
      R.compositeIndex Q n (x a) := by
  change (finCongr (R.compositeWidth_eq Q n))
    (x ((finCongr (R.compositeWidth_eq Q 0)).symm
      ((finCongr (R.compositeWidth_eq Q 0)) a))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The raw tuple equivalence reads exactly the same original tuple. -/
theorem compositeRawAmbientTuple_eq (n : Nat) (x : (R.compose Q).target.evolution.RootTuple n) :
    (R.compose Q).rawAmbientTuple n x =
      R.rawAmbientTuple (Q.levels n) (Q.rawAmbientTuple n (R.compositeRawTupleEquiv Q n x)) := by
  let C := R.compose Q
  let y := R.compositeRawTupleEquiv Q n x
  funext a
  let b := C.roots.symm a
  let j := R.compositeIndex Q 0 b
  have hb : C.roots b = a := C.roots.apply_symm_apply a
  have hj : R.roots (Q.roots j) = a := (R.compositeRoots_eq Q b).symm.trans hb
  have hl := C.rawAmbientTuple_index n x b
  rw [hb] at hl
  have hr := R.rawAmbientTuple_index (Q.levels n) (Q.rawAmbientTuple n y) (Q.roots j)
  rw [hj] at hr
  have hq := Q.rawAmbientTuple_index n y j
  have he := R.compositeIndex_spec Q n (x b)
  have hval := R.compositeRawTupleEquiv_val Q n x b
  have hq' := congrArg (X.ordered.selectedSublevel R.trees R.levels (Q.levels n)).index hq
  change _ = (R.iteratedSublevel Q n).index (y j) at hq'
  have hval' := congrArg (R.iteratedSublevel Q n).index hval
  exact hl.trans (he.symm.trans (hval'.symm.trans (hq'.symm.trans hr.symm)))

/-- Boringness is preserved and reflected by the raw-coordinate equivalence. -/
theorem compositeRawTuple_boring_iff (n : Nat) (x : (R.compose Q).target.evolution.RootTuple n) :
    x.Boring ↔ (R.compositeRawTupleEquiv Q n x).Boring := by
  rw [(R.compose Q).rawAmbientTuple_boring_iff, R.compositeRawAmbientTuple_eq Q n x]
  exact ((R.rawAmbientTuple_boring_iff (Q.levels n) _).symm.trans
    (Q.rawAmbientTuple_boring_iff n _).symm)

/-- All boring tuples, not just already matching pairs, correspond
bijectively in the actual composite and twice-selected forests. -/
noncomputable def compositeTupleEquiv (n : Nat) :
    (R.compose Q).target.Tuple n ≃ Q.target.Tuple n where
  toFun x := ⟨R.compositeRawTupleEquiv Q n x.1, (R.compositeRawTuple_boring_iff Q n x.1).1 x.2⟩
  invFun y := ⟨(R.compositeRawTupleEquiv Q n).symm y.1, by
    apply (R.compositeRawTuple_boring_iff Q n _).2
    rw [Equiv.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext ((R.compositeRawTupleEquiv Q n).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((R.compositeRawTupleEquiv Q n).apply_symm_apply y.1)

theorem compositeTupleEquiv_val (n : Nat) (x : (R.compose Q).target.Tuple n)
    (a : Fin ((R.compose Q).target.ordered.width 0)) :
    (R.compositeTupleEquiv Q n x).1 (R.compositeIndex Q 0 a) =
      R.compositeIndex Q n (x.1 a) :=
  R.compositeRawTupleEquiv_val Q n x.1 a

/-- Unconditional compatibility of the ambient boring tuple pullbacks. -/
theorem compositeTupleEquiv_ambient (n : Nat) (x : (R.compose Q).target.Tuple n) :
    (R.compose Q).ambientTuple n x =
      R.ambientTuple (Q.levels n) (Q.ambientTuple n (R.compositeTupleEquiv Q n x)) :=
  R.compositeAmbientTuple_eq Q n x _ (R.compositeTupleEquiv_val Q n x)

/-- Unconditional compatibility of the two inherited colourings. -/
theorem compositeTupleEquiv_colour (n : Nat) (x : (R.compose Q).target.Tuple n) :
    (R.compose Q).target.colour n x = Q.target.colour n (R.compositeTupleEquiv Q n x) :=
  R.compositeColour_eq Q n x _ (R.compositeTupleEquiv_val Q n x)

end Refinement
end StabilizationState
end BoringMilliken
