import BoringMilliken.DefaultSuccessors
import BoringMilliken.GapTransport
import BoringMilliken.SafetyTransport

/-! # Defaults in induced successor systems

Conditioning on an empty prescription and transporting successor labels
preserves the default successor. In particular this applies to the first
edges of an induced system on selected source nodes.
-/
namespace BoringMilliken
namespace OrderedSafety
variable {n m : Nat} {C : Fin n → Type u} {D : Fin n → Type v}

@[simp] theorem transport_defaultChild (B : OrderedSafety C) (e : ∀ i, C i ≃ D i) (i : Fin n) :
    (B.transport e).defaultChild i = e i (B.defaultChild i) := by
  simp [defaultChild, transport]

theorem conditionedSublevel_empty_default (B : OrderedSafety C) (e : OrderedSublevel m n) (i : Fin m) :
    (B.conditionedSublevel e Prescription.empty B.boring_empty (by intro i; rfl)).defaultChild i =
      B.defaultChild (e.index i) := by
  change B.safe (e.index i) ((Prescription.empty.before (e.index i)).overlay
      (Prescription.empty.liftSublevel e)) = B.safe (e.index i) Prescription.empty
  have he : (Prescription.empty : Prescription C).before (e.index i) = Prescription.empty := by
    funext j
    simp [Prescription.before, Prescription.restrict, Prescription.empty]
  rw [he, Prescription.liftSublevel_empty]
  rfl

end OrderedSafety

namespace LevelEvolution
variable (E : LevelEvolution)

theorem gapSafety_defaultChild {m : Nat} (e : OrderedSublevel m (E.width 0)) (i : Fin m) :
    (E.gapSafety e).defaultChild i = (E.safety 0).defaultChild (e.index i) :=
  (E.safety 0).conditionedSublevel_empty_default e i

end LevelEvolution
end BoringMilliken
