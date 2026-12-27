import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Sigma

/-! # Coherent enumerations of finitely branching levels

Given an enumeration of the roots and an order on the children of each
node, enumerate every next level in lexicographic blocks.  The construction
does not assume a common bound on the sizes of the child sets.  The supplied
successor equivalence records that each node at the next level has exactly
one parent.
-/

namespace BoringMilliken

universe u

/-- A sequence of levels with finite, linearly ordered child sets. -/
structure BranchingLevels where
  Level : Nat → Type u
  rootWidth : Nat
  rootEnum : Fin rootWidth ≃ Level 0
  Child : ∀ {k}, Level k → Type u
  childFinite : ∀ {k} (x : Level k), Fintype (Child x)
  childOrder : ∀ {k} (x : Level k), LinearOrder (Child x)
  nextEquiv : ∀ k, (Σ x : Level k, Child x) ≃ Level (k + 1)

namespace BranchingLevels

variable (F : BranchingLevels.{u})

/-- An arbitrary enumeration of one level. -/
structure Stage (k : Nat) where
  width : Nat
  enum : Fin width ≃ F.Level k

noncomputable section

private abbrev Stage.Block {k : Nat} (s : F.Stage k) :=
  Lex (Σ i : Fin s.width, F.Child (s.enum i))

@[instance_reducible] private def Stage.blockFinite {k : Nat} (s : F.Stage k) : Fintype s.Block := by
  letI : ∀ i, Fintype (F.Child (s.enum i)) := fun i => F.childFinite (s.enum i)
  exact inferInstance

@[instance_reducible] private def Stage.blockOrder {k : Nat} (s : F.Stage k) : LinearOrder s.Block := by
  letI : ∀ i, LinearOrder (F.Child (s.enum i)) := fun i => F.childOrder (s.enum i)
  exact inferInstance

private def Stage.blockCount {k : Nat} (s : F.Stage k) : Nat :=
  @Fintype.card s.Block s.blockFinite

private def Stage.sorted {k : Nat} (s : F.Stage k) :
    letI := s.blockOrder
    Fin s.blockCount ≃o s.Block := by
  letI := s.blockFinite
  letI := s.blockOrder
  exact monoEquivOfFin s.Block rfl

/-- Enumerate children in blocks indexed by the preceding level, using the
given order inside each block. -/
def nextStage {k : Nat} (s : F.Stage k) : F.Stage (k + 1) := by
  exact ⟨s.blockCount,
    s.sorted.toEquiv.trans (toLex.symm.trans ((Equiv.sigmaCongrLeft s.enum).trans (F.nextEquiv k)))⟩

/-- Successively order all levels by their parent and then by the child's
original local order. -/
def stages : (k : Nat) → F.Stage k
  | 0 => ⟨F.rootWidth, F.rootEnum⟩
  | k + 1 => F.nextStage (stages k)

private theorem next_index {k : Nat} (s : F.Stage k) (i : Fin s.width)
    (a : F.Child (s.enum i)) :
    letI := s.blockOrder
    (F.nextStage s).enum.symm (F.nextEquiv k ⟨s.enum i, a⟩) =
      s.sorted.symm (toLex ⟨i, a⟩) := by
  letI := s.blockOrder
  change s.sorted.symm (toLex ((Equiv.sigmaCongrLeft s.enum).symm
    ((F.nextEquiv k).symm ((F.nextEquiv k) ⟨s.enum i, a⟩)))) = _
  rw [Equiv.symm_apply_apply]
  have h : (Equiv.sigmaCongrLeft s.enum) ⟨i, a⟩ = ⟨s.enum i, a⟩ := rfl
  rw [← h, Equiv.symm_apply_apply]

/-- Children of earlier parents precede children of later parents. -/
theorem next_parent_order {k : Nat} (s : F.Stage k) (i j : Fin s.width)
    (hij : i < j) (a : F.Child (s.enum i)) (b : F.Child (s.enum j)) :
    (F.nextStage s).enum.symm (F.nextEquiv k ⟨s.enum i, a⟩) <
      (F.nextStage s).enum.symm (F.nextEquiv k ⟨s.enum j, b⟩) := by
  letI : ∀ i, LinearOrder (F.Child (s.enum i)) := fun i => F.childOrder (s.enum i)
  rw [F.next_index, F.next_index]
  exact s.sorted.symm.strictMono (Sigma.Lex.left _ _ hij)

/-- Within a block the original order of the children is preserved. -/
theorem next_child_order {k : Nat} (s : F.Stage k) (i : Fin s.width)
    (a b : F.Child (s.enum i)) (hab : @LT.lt _ (F.childOrder (s.enum i)).toLT a b) :
    (F.nextStage s).enum.symm (F.nextEquiv k ⟨s.enum i, a⟩) <
      (F.nextStage s).enum.symm (F.nextEquiv k ⟨s.enum i, b⟩) := by
  letI : ∀ i, LinearOrder (F.Child (s.enum i)) := fun i => F.childOrder (s.enum i)
  rw [F.next_index, F.next_index]
  exact s.sorted.symm.strictMono (Sigma.Lex.right _ _ hab)

end
end BranchingLevels
end BoringMilliken
