import BoringMilliken.RootTuples
import BoringMilliken.DefaultSuccessors

/-! # Prefix decoding and default extensions

Consecutive parent decodings factor through the intermediate level. The
default paths form a jointly boring map on every selected set of nodes, so
they can be used to extend a boring tuple while retaining its prefix.
-/

namespace BoringMilliken
namespace LevelEvolution

variable {E : LevelEvolution}

/-- Decoding across two consecutive gaps is the same as decoding each gap
in turn. -/
theorem ParentEdges.root_add (D : E.ParentEdges) (m n : Nat)
    (z : Fin (E.width (m + n))) :
    D.root (m + n) z = D.root m ((D.tail m).root n z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change D.root (m + n) (D.parent (m + n) z) =
        D.root m ((D.tail m).root n (D.parent (m + n) z))
      exact ih _

/-- All default paths, simultaneously, as a path family. -/
noncomputable def defaultPathFamily (E : LevelEvolution) : E.PathFamily :=
  E.completedPaths E.emptyMaps

theorem defaultPathFamily_node (E : LevelEvolution) (a : Fin (E.width 0)) (k : Nat) :
    E.defaultPathFamily.node a k = E.defaultPath a k := rfl

/-- Any set of default paths forms a boring partial long map. -/
theorem defaultPathFamily_boring (E : LevelEvolution) (A : Fin (E.width 0) → Prop) (h : Nat) :
    E.defaultPathFamily.Boring A h := by
  intro k hk
  change (E.safety k).boring ((E.completedPaths E.emptyMaps).induced A k)
  rw [PathFamily.induced_completed]
  exact (E.safety k).hereditary _ ((E.safety k).complete_boring _ (E.emptyMaps_boring k)) _

/-- A boring tuple remains boring when all its coordinates follow their
default paths. -/
theorem RootTuple.default_image_boring (E : LevelEvolution) {m h : Nat}
    (x : E.BoringRootTuple m) :
    RootTuple.Boring E (fun a => (E.tail m).defaultPath (x.1 a) h : E.RootTuple (m + h)) := by
  exact RootTuple.boring_image E x.2 (E.tail m).defaultPathFamily
    ((E.tail m).defaultPathFamily_boring (fun _ => True) h)

/-- This default extension retains the entire original tuple as a prefix. -/
theorem RootTuple.default_image_extends (E : LevelEvolution) (D : E.ParentEdges)
    {m h : Nat} (x : E.BoringRootTuple m) :
    RootTuple.Extends E D x.1
      (fun a => (E.tail m).defaultPath (x.1 a) h : E.RootTuple (m + h)) := by
  exact RootTuple.image_extends E D x (E.tail m).defaultPathFamily
    ((E.tail m).defaultPathFamily_boring (fun _ => True) h)

end LevelEvolution
end BoringMilliken
