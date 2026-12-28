import BoringMilliken.PathFamilyTail

/-! # Completing arbitrary active path families

Any jointly boring family of prescribed paths can be completed on all
sources while retaining the prescribed paths at each intermediate level.
The completion uses the ordered-safety operation, not independence.
-/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- Safely complete the basic maps induced by the active paths. -/
noncomputable def PathFamily.completeActive (P : E.PathFamily) (A : Fin (E.width 0) → Prop) :
    E.PathFamily :=
  E.completedPaths (fun k => P.induced A k)

/-- Every active path is unchanged at every finite height. -/
theorem PathFamily.completeActive_node (P : E.PathFamily) (A : Fin (E.width 0) → Prop)
    (a : Fin (E.width 0)) (ha : A a) (h k : Nat) (hk : k ≤ h) :
    (P.completeActive E A).node a k = P.node a k := by
  let maps : E.Maps := fun j => P.induced A j
  have hp : E.PrescribedPath maps h (P.node a) := by
    intro j hj
    exact ⟨P.child a j, P.induced_selected A a ha j, (P.step a j).symm⟩
  have he := E.walk_agrees maps h (P.node a) hp k hk
  rw [P.start a] at he
  exact he

/-- Joint boringness of the active family yields a full boring completion. -/
theorem PathFamily.completeActive_boring (P : E.PathFamily) (A : Fin (E.width 0) → Prop)
    (h : Nat) (hP : P.Boring A h) : (P.completeActive E A).Boring (fun _ => True) h := by
  intro k hk
  change (E.safety k).boring ((E.completedPaths (fun j => P.induced A j)).induced (fun _ => True) k)
  rw [PathFamily.induced_completed]
  exact (E.safety k).hereditary _ ((E.safety k).complete_boring _ (hP k hk)) _

end LevelEvolution
end BoringMilliken
