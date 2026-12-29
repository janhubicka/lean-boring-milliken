import BoringMilliken.RefinementTargetComposition

/-! # Default paths commute with geometric composition

The safety and target identifications imply that every specified
default successor, hence every finite default path starting at any
selected level, is the same in the composite and twice-selected system.
-/
namespace BoringMilliken
namespace StabilizationState
universe u
variable {d : Nat} {κ : Type u} {X : StabilizationState d κ}

namespace Refinement
open LevelEvolution
variable (R : X.Refinement) (Q : R.target.Refinement)

private theorem defaultChild_cast {n : Nat} {C : Fin n → Type u}
    (B : OrderedSafety C) (a b : Fin n) (h : a = b) :
    Equiv.cast (congrArg C h.symm) (B.defaultChild b) = B.defaultChild a := by
  cases h
  rfl

/-- The actual child equivalence sends the specified default child to
the specified default child, not merely to some boring child. -/
theorem compositeDefaultChild_eq (n : Nat)
    (i : Fin ((R.compose Q).selectedEvolution.width n)) :
    R.compositeChildEquiv Q n i (((R.compose Q).selectedEvolution.safety n).defaultChild i) =
      (Q.selectedEvolution.safety n).defaultChild (R.compositeIndex Q n i) := by
  let O := X.ordered
  let A := R.target.ordered
  let C := R.compose Q
  let m := Q.levels n
  let e := O.selectedSublevel R.trees R.levels m
  let f := A.selectedSublevel Q.trees Q.levels n
  let c := R.compositeSublevel Q n
  let j := R.compositeIndex Q n i
  let a := f.index j
  let φ := R.iteratedChildEquiv Q n j
  let B := X.boring (R.levels m)
  have he : e.index a = c.index i := R.compositeIndex_spec Q n i
  have hc := O.strongEvolution_defaultChild X.boring C.trees C.levels C.levels_eq C.strictMono n i
  have hq := A.strongEvolution_defaultChild R.target.boring Q.trees Q.levels Q.levels_eq Q.strictMono n j
  have hR := O.strongEvolution_defaultChild X.boring R.trees R.levels R.levels_eq R.strictMono m a
  change (C.selectedEvolution.safety n).defaultChild i = B.defaultChild (c.index i) at hc
  change (Q.selectedEvolution.safety n).defaultChild j = (R.target.boring m).defaultChild a at hq
  change (R.selectedEvolution.safety m).defaultChild a = B.defaultChild (e.index a) at hR
  have hφ : (R.target.boring m).defaultChild a =
      φ ((R.selectedEvolution.safety m).defaultChild a) :=
    OrderedSafety.transport_defaultChild (R.selectedEvolution.safety m)
      (O.selectedForestChildEquiv X.boring R.trees R.levels R.levels_eq R.strictMono m) a
  change φ (Equiv.cast (congrArg (O.Child (R.levels m)) he.symm)
    ((C.selectedEvolution.safety n).defaultChild i)) =
    (Q.selectedEvolution.safety n).defaultChild j
  exact (congrArg (fun x => φ (Equiv.cast (congrArg (O.Child (R.levels m)) he.symm) x)) hc).trans
    ((congrArg φ (defaultChild_cast B _ _ he)).trans
      ((congrArg φ hR.symm).trans (hφ.symm.trans hq.symm)))

/-- The default successors reach exactly the same selected next-level
nodes under geometric composition. -/
theorem compositeDefaultTarget_eq (n : Nat)
    (i : Fin ((R.compose Q).selectedEvolution.width n)) :
    R.compositeIndex Q (n + 1)
      ((R.compose Q).selectedEvolution.target n i
        (((R.compose Q).selectedEvolution.safety n).defaultChild i)) =
      Q.selectedEvolution.target n (R.compositeIndex Q n i)
        ((Q.selectedEvolution.safety n).defaultChild (R.compositeIndex Q n i)) :=
  (R.compositeTarget_eq Q n i (((R.compose Q).selectedEvolution.safety n).defaultChild i)).trans
    (congrArg (Q.selectedEvolution.target n (R.compositeIndex Q n i))
      (R.compositeDefaultChild_eq Q n i))

/-- Starting at any selected level, every default-path node of the
actual composite corresponds to the same node in the iterated
selected evolution. -/
theorem compositeDefaultPath_eq (s : Nat)
    (i : Fin ((R.compose Q).selectedEvolution.width s)) (k : Nat) :
    R.compositeIndex Q (s + k) (((R.compose Q).selectedEvolution.tail s).defaultPath i k) =
      (Q.selectedEvolution.tail s).defaultPath (R.compositeIndex Q s i) k := by
  let E := (R.compose Q).selectedEvolution
  let F := Q.selectedEvolution
  induction k with
  | zero => rfl
  | succ k ih =>
      let a := (E.tail s).defaultPath i k
      let b := (F.tail s).defaultPath (R.compositeIndex Q s i) k
      have ha := (E.tail s).defaultPath_step i k
      have hb := (F.tail s).defaultPath_step (R.compositeIndex Q s i) k
      change (E.tail s).defaultPath i (k + 1) = E.target (s + k) a ((E.safety (s + k)).defaultChild a) at ha
      change (F.tail s).defaultPath (R.compositeIndex Q s i) (k + 1) =
        F.target (s + k) b ((F.safety (s + k)).defaultChild b) at hb
      change R.compositeIndex Q (s + k + 1) ((E.tail s).defaultPath i (k + 1)) =
        (F.tail s).defaultPath (R.compositeIndex Q s i) (k + 1)
      rw [ha, hb]
      exact (R.compositeDefaultTarget_eq Q (s + k) a).trans
        (congrArg (fun x => F.target (s + k) x ((F.safety (s + k)).defaultChild x)) ih)


private theorem defaultPath_heq_of_evolution_eq {E F : LevelEvolution} (h : E = F)
    (a : Fin (E.width 0)) (b : Fin (F.width 0)) (hab : HEq a b) (k : Nat) :
    HEq (E.defaultPath a k) (F.defaultPath b k) := by
  cases h
  cases eq_of_heq hab
  rfl

/-- The selected evolution and the actual selected forest read every
default path at the same indices. Only the child labels differ. -/
theorem target_defaultPath_eq (s : Nat) (i : Fin (R.selectedEvolution.width s)) (k : Nat) :
    (R.target.evolution.tail s).defaultPath i k =
      (R.selectedEvolution.tail s).defaultPath i k := by
  let E := R.selectedEvolution
  let D := fun n i => R.target.ordered.Child n i
  let φ := fun n i => X.ordered.selectedForestChildEquiv X.boring R.trees R.levels R.levels_eq R.strictMono n i
  have he : R.target.evolution.tail s =
      (E.tail s).relabel (fun n i => D (s + n) i) (fun n i => φ (s + n) i) :=
    congrArg (fun G : LevelEvolution => G.tail s)
      (X.ordered.selectedStrongEvolution_eq_relabel X.boring R.trees R.levels R.levels_eq R.strictMono)
  have h := defaultPath_heq_of_evolution_eq he i i HEq.rfl k
  exact (eq_of_heq h).trans ((E.tail s).relabel_defaultPath
    (fun n i => D (s + n) i) (fun n i => φ (s + n) i) i k)

/-- In the actual forests, and not only their unrelabeled selected
evolutions, geometric composition preserves every default path. -/
theorem compositeTargetDefaultPath_eq (s : Nat)
    (i : Fin ((R.compose Q).target.ordered.width s)) (k : Nat) :
    R.compositeIndex Q (s + k) (((R.compose Q).target.evolution.tail s).defaultPath i k) =
      (Q.target.evolution.tail s).defaultPath (R.compositeIndex Q s i) k :=
  (congrArg (R.compositeIndex Q (s + k)) ((R.compose Q).target_defaultPath_eq s i k)).trans
    ((R.compositeDefaultPath_eq Q s i k).trans
      (Q.target_defaultPath_eq s (R.compositeIndex Q s i) k).symm)

end Refinement
end StabilizationState
end BoringMilliken
