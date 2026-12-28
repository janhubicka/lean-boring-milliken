import BoringMilliken.FreeConeCompletion
import BoringMilliken.PrefixConeVector
import BoringMilliken.Examples

/-! A genuinely coupled three-root binary evolution. A prescribed free
right-going path is retained while both earlier roots follow their defaults.
The completed family is jointly boring at every finite height. -/
namespace BoringMilliken.FreeConeCompletionCheck
open LevelEvolution Examples

private abbrev E : LevelEvolution where
  width := fun k => 3 * 2 ^ k
  child := fun _ _ => Bool
  target := fun k x b => ⟨2 * x.val + (if b then 1 else 0), by
    have hx := x.isLt
    simp only [Nat.pow_succ]
    cases b <;> simp_all <;> omega⟩
  target_order := by
    intro k x y h a b
    change 2 * x.val + (if a then 1 else 0) < 2 * y.val + (if b then 1 else 0)
    cases a <;> cases b <;> simp_all <;> omega
  safety := fun k => oneRight (3 * 2 ^ k)

private def D : E.ParentEdges where
  parent k y := ⟨y.val / 2, by
    have hy := y.isLt
    change y.val < 3 * 2 ^ (k + 1) at hy
    rw [Nat.pow_succ] at hy
    change y.val / 2 < 3 * 2 ^ k
    omega⟩
  child k y := if y.val % 2 = 1 then true else false
  target_eq := by
    intro k y
    apply Fin.ext
    by_cases h : y.val % 2 = 1
    · simp [E, h]; omega
    · simp [E, h]; omega

private theorem singleton_boring (n : Nat) (i : Fin n) (v : Bool) :
    (oneRight n).boring (Prescription.empty.insert i v) := by
  intro x y hx hy
  have h (z : Fin n) (hz : ((Prescription.empty : Prescription (fun _ : Fin n => Bool)).insert i v) z = some true) : z = i := by
    by_contra hn
    have he := Prescription.insert_ne (Prescription.empty : Prescription (fun _ : Fin n => Bool))
      i z v (Ne.symm hn)
    have hz0 : ((Prescription.empty : Prescription (fun _ : Fin n => Bool)).insert i v) z = none := by
      simpa [Prescription.empty] using he
    rw [hz0] at hz
    cases hz
  exact (h x hx).trans (h y hy).symm

private def rootTwo : Fin (E.width 0) := ⟨2, by decide⟩
private def roots : Finset (Fin (E.width 0)) := {rootTwo}
private noncomputable def F := D.rootSetFreeCones roots
private noncomputable def G := F.unconditionedEvolution
private noncomputable def H := G.tail 0

private noncomputable def q : Fin (F.width 0) :=
  Classical.choose ((D.rootSetIndex_zero_mem_iff roots rootTwo).2 (by simp [roots]))

private theorem q_root : (F.index 0).index q = rootTwo :=
  Classical.choose_spec ((D.rootSetIndex_zero_mem_iff roots rootTwo).2 (by simp [roots]))

private noncomputable def maps : H.Maps := fun k =>
  Prescription.empty.insert (H.defaultPath q k) (decide (k = 0))

private theorem maps_boring (k : Nat) : (H.safety k).boring (maps k) := by
  change (E.safety (0 + k)).boring
    (Prescription.empty.overlay ((maps k).liftSublevel (F.index (0 + k))))
  change (E.safety (0 + k)).boring
    ((Prescription.empty.insert (H.defaultPath q k) (decide (k = 0))).liftSublevel (F.index (0 + k)))
  dsimp only [H, G, LevelEvolution.tail, FreeConeSelection.unconditionedEvolution]
  rw [Prescription.liftSublevel_insert, Prescription.liftSublevel_empty]
  exact singleton_boring _ _ _

private noncomputable def P : H.PathFamily := H.completedPaths maps

private theorem P_boring (h : Nat) : P.Boring (fun _ => True) h := by
  intro k hk
  change (H.safety k).boring ((H.completedPaths maps).induced (fun _ => True) k)
  rw [PathFamily.induced_completed]
  exact (H.safety k).hereditary _ ((H.safety k).complete_boring _ (maps_boring k)) _

private theorem left_of_free (t : Fin (E.width 0)) (ht : t < rootTwo) :
    ∀ a : Fin (F.width 0), t < (F.index 0).index a := by
  intro a
  have ha := D.rootSetIndex_root roots 0 a
  change (F.index 0).index a ∈ roots at ha
  have he : (F.index 0).index a = rootTwo := by simpa [roots] using ha
  rw [he]
  exact ht

private def t0 : Fin ((E.tail 0).width 0) := ⟨0, by change 0 < 3; decide⟩
private def t1 : Fin ((E.tail 0).width 0) := ⟨1, by change 1 < 3; decide⟩

/-- Completion preserves the free right move and defaults both earlier
roots, while the coupled ambient safety condition holds at every height. -/
example :
    let Q := F.completedFreePaths 0 P (fun _ => True)
    (∀ h, Q.Boring (fun _ => True) h) ∧
    Q.node t0 1 = ⟨0, by change 0 < 6; decide⟩ ∧
    Q.node t1 1 = ⟨2, by change 2 < 6; decide⟩ ∧
    Q.node rootTwo 1 = ⟨5, by change 5 < 6; decide⟩ := by
  let Q := F.completedFreePaths 0 P (fun _ => True)
  have hb (h : Nat) : Q.Boring (fun _ => True) h := by
    exact F.completedFreePaths_boring 0 P (fun _ => True) h (P_boring h)
  have h0 := F.completedFreePaths_left 0 P (fun _ => True) t0
    (fun a _ => left_of_free t0 (by decide) a) 1 1 (le_refl _)
  have h1 := F.completedFreePaths_left 0 P (fun _ => True) t1
    (fun a _ => left_of_free t1 (by decide) a) 1 1 (le_refl _)
  have hq := F.completedFreePaths_selected 0 P (fun _ => True) q trivial 1 1 (le_refl _)
  have hv : maps 0 q = some true := by
    change ((Prescription.empty : Prescription (H.child 0)).insert (H.defaultPath q 0) true) q = some true
    change ((Prescription.empty : Prescription (H.child 0)).insert q true) q = some true
    exact Prescription.insert_self _ _ _
  have hc := (H.safety 0).completedChild_agrees (maps 0) q true hv
  have hp : P.node q 1 = H.target 0 q true := by
    change H.target 0 q ((H.safety 0).completedChild (maps 0) q) = _
    rw [hc]
  rw [q_root, hp] at hq
  change Q.node rootTwo 1 = (F.index (0 + 1)).index (F.target 0 q true) at hq
  rw [F.target_index, q_root] at hq
  refine ⟨hb, ?_, ?_, ?_⟩
  · rw [h0, (E.tail 0).defaultPath_step]
    rfl
  · rw [h1, (E.tail 0).defaultPath_step]
    rfl
  · change Q.node rootTwo 1 = E.target 0 rootTwo true
    exact hq

end BoringMilliken.FreeConeCompletionCheck
