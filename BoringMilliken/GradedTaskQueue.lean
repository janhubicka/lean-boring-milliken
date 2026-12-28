import BoringMilliken.HLDiagonal
import Mathlib.Data.Nat.Pairing

/-! # Fair scheduling of finite levels

Each finite level is scheduled, allowing empty levels and finite colour
sets without requiring a globally sorted list. At stage j the scheduled
level is at most j, and every task is scheduled. -/
namespace BoringMilliken
namespace GradedTaskQueue

variable (Task : Nat → Type u) [∀ n, Fintype (Task n)]

/-- A possibly empty slot at each stage, using a pairing of level and rank. -/
noncomputable def slot (j : Nat) : Option (Σ n, Task n) := by
  classical
  let p := Nat.unpair j
  exact if h : p.2 < Fintype.card (Task p.1) then
    some ⟨p.1, (Fintype.equivFin (Task p.1)).symm ⟨p.2, h⟩⟩
  else none

/-- The canonical stage at which a task is visited. -/
noncomputable def code (p : Σ n, Task n) : Nat :=
  Nat.pair p.1 ((Fintype.equivFin (Task p.1)) p.2).val

theorem slot_code (p : Σ n, Task n) : slot Task (code Task p) = some p := by
  classical
  rcases p with ⟨n, x⟩
  unfold code slot
  dsimp only
  rw [Nat.unpair_pair]
  simp

theorem level_le_stage {j : Nat} {p : Σ n, Task n} (h : slot Task j = some p) : p.1 ≤ j := by
  classical
  unfold slot at h
  dsimp only at h
  split at h
  · rename_i hsize
    have he := Option.some.inj h
    have hp : (Nat.unpair j).1 = p.1 := congrArg Sigma.fst he
    exact hp ▸ Nat.unpair_left_le j
  · cases h

theorem every_task (p : Σ n, Task n) :
    ∃ j, slot Task j = some p ∧ p.1 ≤ j :=
  ⟨code Task p, slot_code Task p, level_le_stage Task (slot_code Task p)⟩

end GradedTaskQueue
end BoringMilliken
