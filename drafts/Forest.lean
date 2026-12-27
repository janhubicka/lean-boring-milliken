import BoringMilliken.Paths
import Milliken.GeneralTree.FiniteLevels

/-! # The finite-level interface for ordered forests

Reuse Mathlib's rooted trees via `Milliken.AmbientTree`; do not introduce a
second notion of strong subtree or a global bound on the branching degree.
A level enumeration is explicit data: its order must be coherent with the
ancestor order.  Arbitrary choices of local child orders give such an
enumeration in the manuscript.  Constructing it from local orders and
transporting to cone forests are separate obligations.
-/

namespace BoringMilliken

abbrev Forest (d : Nat) := Fin d → Milliken.AmbientTree

namespace Forest

variable {d : Nat} (T : Forest d)

/-- The disjoint union of the `k`th levels. -/
abbrev Level (k : Nat) := Σ i : Fin d, {x : T i // (T i).level x = k}

noncomputable instance levelFintype (k : Nat) : Fintype (T.Level k) := by
  letI (i : Fin d) : Fintype {x : T i // (T i).level x = k} :=
    ((T i).levelSet_finite k).fintype
  infer_instance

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
completion API. This adapter has not yet been elaborated. -/
def toLevelEvolution (B : E.BoringSystem) : LevelEvolution where
  width := E.width
  child := E.Child
  target := fun k x y => (E.enum (k + 1)).symm (T.nextNode (E.enum k x) y)
  target_order := E.coherent
  safety := B

end OrderedForest
end BoringMilliken
