import BoringMilliken.DefaultInduced

/-! # Safe successors in an induced system

An empty-conditioned sublevel uses the original safe choice on the lifted
prescription. Transport through child equivalences sends that successor to
the corresponding selected descendant.
-/
namespace BoringMilliken
namespace OrderedSafety
variable {n m : Nat} {C : Fin n → Type u} {D : Fin n → Type v}

theorem transport_safe (B : OrderedSafety C) (e : ∀ i, C i ≃ D i)
    (i : Fin n) (a : Prescription D) :
    (B.transport e).safe i a = e i (B.safe i (a.mapChildren (fun j => (e j).symm))) := rfl

theorem conditionedSublevel_empty_safe (B : OrderedSafety C) (e : OrderedSublevel m n)
    (i : Fin m) (a : Prescription (fun i => C (e.index i))) :
    (B.conditionedSublevel e Prescription.empty B.boring_empty (by intro i; rfl)).safe i a =
      B.safe (e.index i) (a.liftSublevel e) := by
  change B.safe (e.index i) ((Prescription.empty.before (e.index i)).overlay
      (a.liftSublevel e)) = B.safe (e.index i) (a.liftSublevel e)
  have he : (Prescription.empty : Prescription C).before (e.index i) = Prescription.empty := by
    funext j
    simp [Prescription.before, Prescription.restrict, Prescription.empty]
  rw [he]
  rfl

end OrderedSafety

namespace LevelEvolution
variable (E : LevelEvolution)

theorem gapSafety_safe {m : Nat} (e : OrderedSublevel m (E.width 0))
    (i : Fin m) (a : Prescription (fun i => E.child 0 (e.index i))) :
    (E.gapSafety e).safe i a = (E.safety 0).safe (e.index i) (a.liftSublevel e) :=
  (E.safety 0).conditionedSublevel_empty_safe e i a

end LevelEvolution
end BoringMilliken
