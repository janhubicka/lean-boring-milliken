import BoringMilliken.LongMaps
import Mathlib.Logic.Function.Basic

/-! # Composition of boring partial path maps

Restrict the first path map to the points that can continue through the
second. Gluing their induced basic maps at the joint gives a boring path
map with exactly the composite endpoints. No independence is assumed.
-/

namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

private theorem dependent_heq {α : Sort u} {β : α → Sort v} (f : ∀ a, β a)
    {x y : α} (h : x = y) : HEq (f x) (f y) := by
  cases h
  rfl

theorem tail_tail (s h : Nat) : (E.tail s).tail h = E.tail (s + h) := by
  cases E with
  | mk width child target order safety =>
      simp [tail, Nat.add_assoc]
      refine ⟨?_, ?_, ?_⟩
      · apply Function.hfunext rfl
        intro k k' hk
        cases hk
        exact dependent_heq child (Nat.add_assoc s h k).symm
      · apply Function.hfunext rfl
        intro k k' hk
        cases hk
        exact dependent_heq target (Nat.add_assoc s h k).symm
      · apply Function.hfunext rfl
        intro k k' hk
        cases hk
        exact dependent_heq safety (Nat.add_assoc s h k).symm

theorem transport_path_node {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (Q : E₂.PathFamily) (a : Fin (E₁.width 0)) (b : Fin (E₂.width 0))
    (hab : HEq a b) (k : Nat) : HEq ((he.symm ▸ Q).node a k) (Q.node b k) := by
  cases he
  have hab' : a = b := eq_of_heq hab
  subst b
  rfl

theorem transport_path_boring {E₁ E₂ : LevelEvolution} (he : E₁ = E₂)
    (Q : E₂.PathFamily) (A : Fin (E₁.width 0) → Prop) (C : Fin (E₂.width 0) → Prop)
    (hAC : HEq A C) (h : Nat) (hq : Q.Boring C h) : (he.symm ▸ Q).Boring A h := by
  cases he
  have hAC' : A = C := eq_of_heq hAC
  subst C
  exact hq

/-- Source points where both consecutive partial maps are defined. -/
def compDomain (P : E.PathFamily) (h : Nat)
    (A : Fin (E.width 0) → Prop) (C : Fin (E.width h) → Prop) : Fin (E.width 0) → Prop :=
  fun a => A a ∧ C (P.node a h)

/-- The images of those points at the joint level. -/
def jointDomain (P : E.PathFamily) (h : Nat)
    (A : Fin (E.width 0) → Prop) (C : Fin (E.width h) → Prop) : Fin (E.width h) → Prop :=
  fun z => ∃ a, E.compDomain P h A C a ∧ P.node a h = z

/-- Use the first partial map before the joint and the second after it. -/
noncomputable def gluedMaps (P : E.PathFamily) (h : Nat) (Q : (E.tail h).PathFamily)
    (A : Fin (E.width 0) → Prop) (C : Fin (E.width h) → Prop) : E.Maps := by
  classical
  exact fun k => if hk : k < h then P.induced (E.compDomain P h A C) k else
    Eq.ndrec (motive := fun n => Prescription (E.child n))
      (Q.induced (E.jointDomain P h A C) (k - h)) (Nat.add_sub_of_le (by omega))

theorem glued_before (P : E.PathFamily) (h : Nat) (Q : (E.tail h).PathFamily)
    (A : Fin (E.width 0) → Prop) (C : Fin (E.width h) → Prop) (k : Nat) (hk : k < h) :
    E.gluedMaps P h Q A C k = P.induced (E.compDomain P h A C) k := by
  simp [gluedMaps, hk]

theorem glued_after (P : E.PathFamily) (h : Nat) (Q : (E.tail h).PathFamily)
    (A : Fin (E.width 0) → Prop) (C : Fin (E.width h) → Prop) (t : Nat) :
    E.gluedMaps P h Q A C (h + t) = Q.induced (E.jointDomain P h A C) t := by
  have transport (r : Nat) (hr : h + r = h + t) (ht : r = t) :
      Eq.ndrec (motive := fun n => Prescription (E.child n))
        (Q.induced (E.jointDomain P h A C) r) hr = Q.induced (E.jointDomain P h A C) t := by
    subst r
    rfl
  unfold gluedMaps
  split
  · omega
  · exact transport _ _ (Nat.add_sub_cancel_left h t)

theorem glued_boring (P : E.PathFamily) (h : Nat) (Q : (E.tail h).PathFamily)
    (A : Fin (E.width 0) → Prop) (C : Fin (E.width h) → Prop) (j : Nat)
    (hf : P.Boring A h) (hg : Q.Boring C j) :
    ∀ k < h + j, (E.safety k).boring (E.gluedMaps P h Q A C k) := by
  intro k hk
  by_cases hk0 : k < h
  · rw [E.glued_before P h Q A C k hk0]
    exact (P.boring_restrict A (E.compDomain P h A C) h hf (by intro a ha; exact ha.1)) k hk0
  · have hle : h ≤ k := by omega
    obtain ⟨t, rfl⟩ : ∃ t, k = h + t := ⟨k - h, by omega⟩
    rw [E.glued_after]
    apply (Q.boring_restrict C (E.jointDomain P h A C) j hg ?_) t (by omega)
    intro z hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact ha.2

theorem glued_before_agrees (P : E.PathFamily) (h : Nat) (Q : (E.tail h).PathFamily)
    (A : Fin (E.width 0) → Prop) (C : Fin (E.width h) → Prop)
    (a : Fin (E.width 0)) (ha : E.compDomain P h A C a) (k : Nat) (hk : k ≤ h) :
    E.walk (E.gluedMaps P h Q A C) a k = P.node a k := by
  have hp : E.PrescribedPath (E.gluedMaps P h Q A C) h (P.node a) := by
    intro t ht
    refine ⟨P.child a t, ?_, (P.step a t).symm⟩
    rw [E.glued_before P h Q A C t ht]
    exact P.induced_selected _ a ha t
  simpa [P.start] using E.walk_agrees (E.gluedMaps P h Q A C) h (P.node a) hp k hk

theorem glued_after_agrees (P : E.PathFamily) (h : Nat) (Q : (E.tail h).PathFamily)
    (A : Fin (E.width 0) → Prop) (C : Fin (E.width h) → Prop)
    (a : Fin (E.width 0)) (ha : E.compDomain P h A C a) (t : Nat) :
    E.walk (E.gluedMaps P h Q A C) a (h + t) = Q.node (P.node a h) t := by
  induction t with
  | zero =>
      exact (E.glued_before_agrees P h Q A C a ha h (Nat.le_refl h)).trans (Q.start _).symm
  | succ t ih =>
      have hdom : E.jointDomain P h A C (P.node a h) := ⟨a, ha, rfl⟩
      have hv : E.gluedMaps P h Q A C (h + t) (Q.node (P.node a h) t) =
          some (Q.child (P.node a h) t) := by
        rw [E.glued_after]
        exact Q.induced_selected _ _ hdom t
      have htarget : E.transition (E.gluedMaps P h Q A C) (h + t) (Q.node (P.node a h) t) =
          Q.node (P.node a h) (t + 1) := by
        unfold transition
        rw [(E.safety (h + t)).completedChild_agrees _ _ _ hv]
        exact (Q.step (P.node a h) t).symm
      have hstep : E.walk (E.gluedMaps P h Q A C) a (h + (t + 1)) =
          E.transition (E.gluedMaps P h Q A C) (h + t)
            (E.walk (E.gluedMaps P h Q A C) a (h + t)) := rfl
      exact hstep.trans ((congrArg (E.transition (E.gluedMaps P h Q A C) (h + t)) ih).trans htarget)

theorem glued_completed_boring (P : E.PathFamily) (h : Nat) (Q : (E.tail h).PathFamily)
    (A : Fin (E.width 0) → Prop) (C : Fin (E.width h) → Prop) (j : Nat)
    (hf : P.Boring A h) (hg : Q.Boring C j) :
    (E.completedPaths (E.gluedMaps P h Q A C)).Boring (E.compDomain P h A C) (h + j) := by
  intro k hk
  rw [PathFamily.induced_completed]
  exact (E.safety k).hereditary _ ((E.safety k).complete_boring _
    (E.glued_boring P h Q A C j hf hg k hk)) _

/-- Composition of arbitrary boring partial long maps, represented by
paths. It has precisely the composite endpoints on the composite domain. -/
theorem compose_paths (P : E.PathFamily) (h : Nat) (Q : (E.tail h).PathFamily)
    (A : Fin (E.width 0) → Prop) (C : Fin (E.width h) → Prop) (j : Nat)
    (hf : P.Boring A h) (hg : Q.Boring C j) :
    ∃ R : E.PathFamily, R.Boring (E.compDomain P h A C) (h + j) ∧
      ∀ a, E.compDomain P h A C a → R.node a (h + j) = Q.node (P.node a h) j := by
  exact ⟨E.completedPaths (E.gluedMaps P h Q A C),
    E.glued_completed_boring P h Q A C j hf hg,
    fun a ha => E.glued_after_agrees P h Q A C a ha j⟩

end LevelEvolution
end BoringMilliken
