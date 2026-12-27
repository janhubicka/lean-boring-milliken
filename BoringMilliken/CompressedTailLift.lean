import BoringMilliken.ThinTailLift
import BoringMilliken.CompressedForestBoring
import BoringMilliken.RelabelEvolution

/-! # Lifting paths from the actual compressed forest -/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- A boring path family in the compressed forest lifts from any retained
level to the original forest, preserving all selected endpoints. -/
theorem compressedTail_lift (jump : Nat → Nat) (hj : ∀ n, 0 < jump n) (b : Nat)
    (Q : (((O.compressedOrdered B jump hj).toLevelEvolution
      (O.compressedBoringSystem B jump hj)).tail b).PathFamily)
    (active : Fin (O.width (retainedLevel 0 jump b)) → Prop) (h : Nat)
    (hQ : Q.Boring active h) :
    ∃ P : ((O.toLevelEvolution B).tail (retainedLevel 0 jump b)).PathFamily,
      P.Boring active (retainedLevel 0 (fun k => jump (b + k)) h) ∧
      ∀ a, active a → HEq (P.node a (retainedLevel 0 (fun k => jump (b + k)) h)) (Q.node a h) := by
  let E := O.thinEvolution B 0 jump
  let D := fun k a => (O.compressedOrdered B jump hj).Child k a
  let e := fun k a => (O.compressedChildEquiv B jump hj k a).symm
  let Q' := Q.unlabel (E.tail b) (fun k a => D (b + k) a) (fun k a => e (b + k) a)
  have hQ' : Q'.Boring active h :=
    (Q.unlabel_boring_iff (E.tail b) (fun k a => D (b + k) a)
      (fun k a => e (b + k) a) active h).2 hQ
  obtain ⟨P, hP, hp⟩ := O.thinTail_lift B jump b Q' active h hQ'
  exact ⟨P, hP, hp⟩

end OrderedForest
end BoringMilliken
