import BoringMilliken.LongMaps

/-! # Completing paths after an intermediate level

A boring partial family may be cut at any level and safely completed on
every node there. Its originally selected paths are preserved after the cut.
-/

namespace BoringMilliken
namespace LevelEvolution
namespace PathFamily

variable {E : LevelEvolution} (P : E.PathFamily)

/-- Complete the basic maps induced by a path family after level `s`. -/
noncomputable def tailCompletion (active : Fin (E.width 0) → Prop) (s : Nat) :
    (E.tail s).PathFamily :=
  (E.tail s).completedPaths (fun k => P.induced active (s + k))

/-- Every chosen root follows its old path after the cut. -/
theorem tailCompletion_node (active : Fin (E.width 0) → Prop) (s : Nat)
    (a : Fin (E.width 0)) (ha : active a) (k : Nat) :
    (P.tailCompletion active s).node (P.node a s) k = P.node a (s + k) := by
  let F : (E.tail s).Maps := fun k => P.induced active (s + k)
  induction k with
  | zero => rfl
  | succ k ih =>
      change (E.tail s).walk F (P.node a s) k = P.node a (s + k) at ih
      change (E.tail s).walk F (P.node a s) (k + 1) = _
      rw [(E.tail s).walk_succ F (P.node a s) k, ih]
      change E.target (s + k) (P.node a (s + k))
        ((E.safety (s + k)).completedChild (P.induced active (s + k)) (P.node a (s + k))) = _
      rw [(E.safety (s + k)).completedChild_agrees _ _ _ (P.induced_selected active a ha (s + k))]
      simpa only [Nat.add_succ] using (P.step a (s + k)).symm

/-- A boring partial map becomes a full boring continuation after the cut;
any selection of its new paths remains boring. -/
theorem tailCompletion_boring (active : Fin (E.width 0) → Prop) (s h : Nat)
    (selected : Fin ((E.tail s).width 0) → Prop) (hf : P.Boring active (s + h)) :
    (P.tailCompletion active s).Boring selected h := by
  let F : (E.tail s).Maps := fun k => P.induced active (s + k)
  intro k hk
  change ((E.tail s).safety k).boring
    (((E.tail s).completedPaths F).induced selected k)
  rw [@PathFamily.induced_completed (E.tail s) F selected k]
  exact (E.safety (s + k)).hereditary _
    ((E.safety (s + k)).complete_boring _ (hf (s + k) (by omega))) _

end PathFamily
end LevelEvolution
end BoringMilliken
