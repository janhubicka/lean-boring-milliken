import BoringMilliken.ForestEnumeration
import BoringMilliken.LongMaps

/-! # Long path completion in actual forests

The path-family results apply to the existing ambient-tree interface.
These statements identify every abstract transition with the actual
immediate-child edge and transport completion back to ambient nodes.
-/

namespace BoringMilliken
namespace OrderedForest

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Read an abstract path family as actual ambient forest nodes. -/
def pathNode (P : (O.toLevelEvolution B).PathFamily)
    (a : Fin (O.width 0)) (k : Nat) : T.Level k :=
  O.enum k (P.node a k)

/-- Every path step is an actual immediate child in the ambient forest. -/
theorem pathNode_step (P : (O.toLevelEvolution B).PathFamily)
    (a : Fin (O.width 0)) (k : Nat) :
    O.pathNode B P a (k + 1) = T.nextNode (O.pathNode B P a k) (P.child a k) := by
  change O.enum (k + 1) (P.node a (k + 1)) = _
  have h := congrArg (O.enum (k + 1)) (P.step a k)
  exact h.trans (O.target_node B k (P.node a k) (P.child a k))

/-- Completion preserves each prescribed path as a sequence of actual nodes. -/
theorem forestCompletion_agrees (P : (O.toLevelEvolution B).PathFamily)
    (active : Fin (O.width 0) → Prop) (a : Fin (O.width 0)) (ha : active a)
    (h k : Nat) (hk : k ≤ h) :
    O.forestWalk B (P.induced active) a k = O.pathNode B P a k := by
  change O.enum k ((O.toLevelEvolution B).walk (P.induced active) a k) =
    O.enum k (P.node a k)
  rw [P.completion_agrees active a ha h k hk]

/-- A missing forest path follows the safe child determined only by the
originally earlier paths at each step. -/
theorem forestCompletion_missing (P : (O.toLevelEvolution B).PathFamily)
    (active : Fin (O.width 0) → Prop) (x : Fin (O.width 0)) (hx : ¬ active x)
    (h k : Nat) (hk : k < h) :
    O.forestWalk B (P.induced active) x (k + 1) =
      T.nextNode (O.forestWalk B (P.induced active) x k)
        ((B k).safe ((O.toLevelEvolution B).walk (P.induced active) x k)
          (P.induced (fun a => active a ∧ a < x) k)) := by
  change O.enum (k + 1) ((O.toLevelEvolution B).walk (P.induced active) x (k + 1)) = _
  rw [P.completion_missing active x hx h k hk]
  exact O.target_node B k _ _

/-- Unlike the general ordered-level interface, an actual forest cannot
identify two different children of the same parent. -/
theorem target_child_injective (k : Nat) (x : Fin (O.width k))
    (a b : O.Child k x)
    (h : (O.toLevelEvolution B).target k x a = (O.toLevelEvolution B).target k x b) : a = b := by
  have hnext : T.nextNode (O.enum k x) a = T.nextNode (O.enum k x) b := by
    calc
      T.nextNode (O.enum k x) a = O.enum (k + 1) ((O.toLevelEvolution B).target k x a) :=
        (O.target_node B k x a).symm
      _ = O.enum (k + 1) ((O.toLevelEvolution B).target k x b) := congrArg (O.enum (k + 1)) h
      _ = T.nextNode (O.enum k x) b := O.target_node B k x b
  have hp : (⟨O.enum k x, a⟩ : Σ y : T.Level k, T.ChildAt y) = ⟨O.enum k x, b⟩ :=
    (T.childEquiv k).injective hnext
  exact eq_of_heq (Sigma.mk.inj hp).2

end OrderedForest
end BoringMilliken
