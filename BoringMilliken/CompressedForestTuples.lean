import BoringMilliken.CompressedForest
import BoringMilliken.ParentDecoderUniqueness
import BoringMilliken.RelabelEvolution


namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Boring root tuples agree between the actual compressed forest and the long-gap evolution. -/
theorem compressedRootTuple_boring_iff (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    {n : Nat} (x : (O.thinEvolution B 0 jump).RootTuple n) :
    RootTuple.Boring
      ((O.compressedOrdered B jump hj).toLevelEvolution (O.compressedBoringSystem B jump hj)) x ↔
    RootTuple.Boring (O.thinEvolution B 0 jump) x := by
  exact RootTuple.relabel_boring_iff (O.thinEvolution B 0 jump)
    (fun k a => (O.compressedOrdered B jump hj).Child k a)
    (fun k a => (O.compressedChildEquiv B jump hj k a).symm) x

/-- The correspondence preserves the literal root-indexed endpoints. -/
noncomputable def compressedRootTupleEquiv (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (n : Nat) : (O.thinEvolution B 0 jump).BoringRootTuple n ≃
      ((O.compressedOrdered B jump hj).toLevelEvolution (O.compressedBoringSystem B jump hj)).BoringRootTuple n where
  toFun x := ⟨x.1, (O.compressedRootTuple_boring_iff B jump hj x.1).2 x.2⟩
  invFun x := ⟨x.1, (O.compressedRootTuple_boring_iff B jump hj x.1).1 x.2⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

/-- A parent decoder transported from the original long-gap evolution. -/
noncomputable def compressedRelabelParentEdges (jump : Nat → Nat) (hj : ∀ n, 0 < jump n) :
    ((O.compressedOrdered B jump hj).toLevelEvolution (O.compressedBoringSystem B jump hj)).ParentEdges :=
  (O.thinParentEdges B 0 jump).relabel (O.thinEvolution B 0 jump)
    (fun k a => (O.compressedOrdered B jump hj).Child k a)
    (fun k a => (O.compressedChildEquiv B jump hj k a).symm)

/-- The decoder built from actual forest edges equals the transported one. -/
theorem compressedParentEdges_eq (jump : Nat → Nat) (hj : ∀ n, 0 < jump n) :
    (O.compressedOrdered B jump hj).parentEdges (O.compressedBoringSystem B jump hj) =
      O.compressedRelabelParentEdges B jump hj := by
  apply ParentEdges.eq_of_child_target_injective
  intro k x a b h
  exact (O.compressedOrdered B jump hj).target_child_injective
    (O.compressedBoringSystem B jump hj) k x a b h

/-- Root-tuple extension agrees across relabelling and the actual forest decoder. -/
theorem compressedRootTuple_extends_iff (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    {m h : Nat} (x : (O.thinEvolution B 0 jump).RootTuple m)
    (y : (O.thinEvolution B 0 jump).RootTuple (m + h)) :
    RootTuple.Extends
      ((O.compressedOrdered B jump hj).toLevelEvolution (O.compressedBoringSystem B jump hj))
      ((O.compressedOrdered B jump hj).parentEdges (O.compressedBoringSystem B jump hj)) x y ↔
    RootTuple.Extends (O.thinEvolution B 0 jump) (O.thinParentEdges B 0 jump) x y := by
  rw [O.compressedParentEdges_eq B jump hj]
  exact RootTuple.relabel_extends_iff (O.thinEvolution B 0 jump)
    (fun k a => (O.compressedOrdered B jump hj).Child k a)
    (fun k a => (O.compressedChildEquiv B jump hj k a).symm)
    (O.thinParentEdges B 0 jump) x y

end OrderedForest
end BoringMilliken
