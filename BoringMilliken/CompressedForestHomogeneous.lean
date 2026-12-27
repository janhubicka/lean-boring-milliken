import BoringMilliken.CompressedForestTuples
import BoringMilliken.RelabelHasHomogeneous

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Transport a colouring to actual compressed-forest root tuples. -/
noncomputable def compressedRootColour {κ : Type u} (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (colour : (n : Nat) → (O.thinEvolution B 0 jump).BoringRootTuple n → κ)
    (n : Nat) (x : ((O.compressedOrdered B jump hj).toLevelEvolution
      (O.compressedBoringSystem B jump hj)).BoringRootTuple n) : κ :=
  colour n ((O.compressedRootTupleEquiv B jump hj n).symm x)

/-- Homogeneous witnesses transport both ways between the actual compressed
forest and the original long-gap evolution, preserving the base and colour. -/
theorem compressedHasHomogeneous_iff {κ : Type u} (jump : Nat → Nat) (hj : ∀ n, 0 < jump n)
    (m : Nat) (base : (O.thinEvolution B 0 jump).BoringRootTuple m)
    (colour : (n : Nat) → (O.thinEvolution B 0 jump).BoringRootTuple n → κ)
    (t : Nat) (c : κ) :
    RootTuple.HasHomogeneous
      ((O.compressedOrdered B jump hj).toLevelEvolution (O.compressedBoringSystem B jump hj))
      ((O.compressedOrdered B jump hj).parentEdges (O.compressedBoringSystem B jump hj)) m
      (O.compressedRootTupleEquiv B jump hj m base) (O.compressedRootColour B jump hj colour) t c ↔
    RootTuple.HasHomogeneous (O.thinEvolution B 0 jump) (O.thinParentEdges B 0 jump)
      m base colour t c := by
  let E := O.thinEvolution B 0 jump
  let D := fun k a => (O.compressedOrdered B jump hj).Child k a
  let e := fun k a => (O.compressedChildEquiv B jump hj k a).symm
  have hinj : ∀ k x, Function.Injective (E.target k x) := by
    intro k x a b h
    have hp : (⟨x, a⟩ : Σ y : Fin (E.width k), E.child k y) = ⟨x, b⟩ :=
      O.thin_edges_injective B 0 jump k h
    exact eq_of_heq (Sigma.mk.inj hp).2
  exact RootTuple.relabel_hasHomogeneous_iff_anyDecoder E D e
    (O.thinParentEdges B 0 jump)
    ((O.compressedOrdered B jump hj).parentEdges (O.compressedBoringSystem B jump hj))
    hinj m base colour t c

end OrderedForest
end BoringMilliken
