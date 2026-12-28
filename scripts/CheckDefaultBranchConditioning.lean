import BoringMilliken.DefaultBranchConditioning
import BoringMilliken.Examples
import BoringMilliken.DefaultBeforeFree
import BoringMilliken.ForestEndpoints

/-! A genuinely coupled example: a free right move stays boring after an
earlier default move, while an earlier non-default move conflicts with it. -/
namespace BoringMilliken.DefaultBranchConditioningCheck
open Examples LevelEvolution

private def freeMove : Prescription (fun _ : Fin 2 => Bool) :=
  Prescription.empty.insert 1 true

private theorem freeMove_boring : (oneRight 2).boring freeMove := by
  intro x y hx hy
  have h (z : Fin 2) (hz : freeMove z = some true) : z = 1 := by
    by_contra hn
    have he := Prescription.insert_ne (Prescription.empty : Prescription (fun _ : Fin 2 => Bool))
      1 z true (Ne.symm hn)
    have hz0 : freeMove z = none := by simpa [freeMove, Prescription.empty] using he
    rw [hz0] at hz
    cases hz
  exact (h x hx).trans (h y hy).symm

/-- The selected free right move and the earlier default move are jointly
boring; no product-independence assumption is involved. -/
example : (oneRight 2).boring (freeMove.insert 0 ((oneRight 2).defaultChild 0)) := by
  apply (oneRight 2).boring_insert_default_before freeMove freeMove_boring 0
  · simp [freeMove, Prescription.insert, Prescription.empty]
  · intro y hy
    have : y.val < 0 := hy
    omega

/-- Replacing that default by a right move is forbidden by the coupled rule. -/
example : ¬ (oneRight 2).boring (freeMove.insert 0 true) := by
  intro h
  apply no_two_rights (freeMove.insert 0 true) h (x := 0) (y := 1) (by decide)
  · simp [freeMove]
  · simp [freeMove, Prescription.insert]

/-- A boring free tuple has an actual jointly boring image after adjoining
the canonical default branch. -/
example {E : LevelEvolution} (D : E.ParentEdges) (a : Fin (E.width 0)) (n : Nat)
    (x : (D.defaultBranchConditioning a).unconditionedFreeEvolution.BoringRootTuple n) :
    ∃ y : E.BoringRootTuple n,
      y.1 ((D.defaultBranchConditioning a).node 0) = (D.defaultBranchConditioning a).node n ∧
      ∀ b : Fin ((D.defaultBranchConditioning a).freeWidth 0),
        y.1 (((D.defaultBranchConditioning a).freeIndex 0).index b) =
          ((D.defaultBranchConditioning a).freeIndex n).index (x.1 b) := by
  let C := D.defaultBranchConditioning a
  let hdefault := D.defaultBranchConditioning_child a
  exact ⟨C.defaultAdjoinBranch hdefault n x,
    C.defaultAdjoinBranch_branch hdefault n x,
    fun b => C.defaultAdjoinBranch_free hdefault n x b⟩


/-- The simultaneous compatibility statement applies to actual boring
forest tuples, preserving the original color domain. -/
example {T : Forest 2} (O : OrderedForest T) (B : O.BoringSystem)
    {m h : Nat} (base : Fin 2 → (O.toLevelEvolution B).BoringRootTuple m)
    (a : Fin (O.width 0)) (P : ((O.toLevelEvolution B).tail m).PathFamily)
    (A : Fin (O.width m) → Prop) (hP : P.Boring A h)
    (hleft : ∀ i t, A t → (base i).1 a < t)
    (hdom : ∀ i b, b ≠ a → A ((base i).1 b))
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → Fin 3) :
    ∃ (Q : ((O.toLevelEvolution B).tail m).PathFamily) (hQ : Q.Boring (fun _ => True) h)
      (v : Fin 2 → Fin 3), ∀ i,
        v i = colour (m + h) (RootTuple.image (O.toLevelEvolution B) (base i) Q hQ) ∧
        RootTuple.Extends (O.toLevelEvolution B) (O.parentEdges B) (base i).1
          (RootTuple.image (O.toLevelEvolution B) (base i) Q hQ).1 ∧
        (RootTuple.image (O.toLevelEvolution B) (base i) Q hQ).1 a =
          ((O.toLevelEvolution B).tail m).defaultPath ((base i).1 a) h ∧
        ∀ b, b ≠ a → (RootTuple.image (O.toLevelEvolution B) (base i) Q hQ).1 b = P.node ((base i).1 b) h :=
  RootTuple.exists_default_branch_colour_vector (O.toLevelEvolution B) (O.parentEdges B)
    base a P A hP hleft hdom colour

end BoringMilliken.DefaultBranchConditioningCheck
