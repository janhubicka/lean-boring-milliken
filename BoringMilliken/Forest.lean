import BoringMilliken.Paths
import Milliken.AmbientTree

/-! # The finite-level interface for ordered forests

Reuse Mathlib's rooted trees via `Milliken.AmbientTree`; do not introduce a
second notion of strong subtree or a global bound on the branching degree.
A level enumeration is explicit data: its order must be coherent with the
ancestor order. The existence of such coherent enumerations from local child
orders and the transport to cone forests are separate obligations.
-/

namespace BoringMilliken

abbrev Forest (d : Nat) := Fin d → Milliken.AmbientTree

namespace Forest

variable {d : Nat} (T : Forest d)

/-- The disjoint union of the `k`th levels. -/
abbrev Level (k : Nat) := Σ i : Fin d, {x : T i // (T i).level x = k}

/-- An immediate child of a node in the disjoint union, using the existing
ambient-tree immediate-successor relation. -/
abbrev ChildAt {k : Nat} (x : T.Level k) := {y : T x.1 // x.2.1 ⋖ y}

def nextNode {k : Nat} (x : T.Level k) (y : T.ChildAt x) : T.Level (k + 1) :=
  ⟨x.1, y.1, ((T x.1).level_covBy y.2).trans (congrArg (· + 1) x.2.2)⟩

end Forest

/-- Enumerations of levels with lexicographic coherence: children of an
earlier node precede children of a later node. -/
structure OrderedForest {d : Nat} (T : Forest d) where
  width : Nat → Nat
  enum : ∀ k, Fin (width k) ≃ T.Level k
  coherent : ∀ k (x y : Fin (width k)), x < y →
    ∀ (a : T.ChildAt (enum k x)) (b : T.ChildAt (enum k y)),
      (enum (k + 1)).symm (T.nextNode (enum k x) a) <
      (enum (k + 1)).symm (T.nextNode (enum k y) b)

namespace OrderedForest

variable {d : Nat} {T : Forest d} (E : OrderedForest T)

abbrev Child (k : Nat) (x : Fin (E.width k)) := T.ChildAt (E.enum k x)

abbrev BasicMap (k : Nat) := Prescription (E.Child k)

/-- The manuscript's ordered safety is a family of the finite-level systems. -/
abbrev BoringSystem := ∀ k, OrderedSafety (E.Child k)

/-- A full boring completion of every admissible basic (one-edge) map, with
no interference on earlier coordinates. This is the actual forest interface
of the finite completion theorem; skipped levels require further work. -/
theorem basicCompletion (B : E.BoringSystem) (k : Nat) (f : E.BasicMap k)
    (hf : (B k).boring f) :
    ∃ g : E.BasicMap k, (B k).boring g ∧ g.Full ∧ g.Extends f ∧
      ∀ x, f x = none → g x = some ((B k).safe x (f.before x)) := by
  exact ⟨(B k).complete f, (B k).complete_boring f hf,
    (B k).complete_full f, (B k).complete_extends f,
    (B k).complete_missing f⟩

/-- The candidate bridge from actual ambient trees to the checked path
completion API. -/
def toLevelEvolution (B : E.BoringSystem) : LevelEvolution where
  width := E.width
  child := E.Child
  target := fun k x y => (E.enum (k + 1)).symm (T.nextNode (E.enum k x) y)
  target_order := E.coherent
  safety := B

/-- The selected next node is the actual ambient immediate child: the
index-level evolution introduces no extra or fictitious edges. -/
theorem target_node (B : E.BoringSystem) (k : Nat) (x : Fin (E.width k))
    (y : E.Child k x) :
    E.enum (k + 1) ((E.toLevelEvolution B).target k x y) =
      T.nextNode (E.enum k x) y := by
  simp [toLevelEvolution]

/-- The completed walk, expressed in the original forest rather than its
finite level indices. -/
noncomputable def forestWalk (B : E.BoringSystem) (f : (E.toLevelEvolution B).Maps)
    (x : Fin (E.width 0)) (k : Nat) : T.Level k :=
  E.enum k ((E.toLevelEvolution B).walk f x k)

/-- Every step of the completed walk follows the actual ambient child chosen
by ordered completion. -/
theorem forestWalk_step (B : E.BoringSystem) (f : (E.toLevelEvolution B).Maps)
    (x : Fin (E.width 0)) (k : Nat) :
    E.forestWalk B f x (k + 1) =
      T.nextNode (E.forestWalk B f x k)
        ((B k).completedChild (f k) ((E.toLevelEvolution B).walk f x k)) := by
  change E.enum (k + 1) ((E.enum (k + 1)).symm
      (T.nextNode (E.enum k ((E.toLevelEvolution B).walk f x k))
        ((B k).completedChild (f k) ((E.toLevelEvolution B).walk f x k)))) = _
  exact (E.enum (k + 1)).apply_symm_apply _

/-- Completed paths do not change their tree coordinate. -/
theorem forestWalk_component (B : E.BoringSystem) (f : (E.toLevelEvolution B).Maps)
    (x : Fin (E.width 0)) (k : Nat) :
    (E.forestWalk B f x k).1 = (E.enum 0 x).1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [E.forestWalk_step]; exact ih

/-- The abstraction includes the classical unconstrained system: all
partial basic extension maps are boring. Prunedness supplies the safe
successor at every node. -/
noncomputable def unrestricted : E.BoringSystem := fun k =>
  { boring := fun _ => True
    nonempty := ⟨Prescription.empty, trivial⟩
    hereditary := by intro f hf keep; trivial
    safe := fun x _ =>
      ⟨Classical.choose ((T (E.enum k x).1).has_child (E.enum k x).2.1),
        Classical.choose_spec ((T (E.enum k x).1).has_child (E.enum k x).2.1)⟩
    safety := by intro f hf x hx; trivial }

@[simp] theorem unrestricted_boring (k : Nat) (f : E.BasicMap k) :
    (E.unrestricted k).boring f := trivial

end OrderedForest
end BoringMilliken
