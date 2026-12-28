import BoringMilliken.FreeConeSelection
import BoringMilliken.BranchConditionedPaths

/-! # Completing a free-cone map in the ambient forest

An arbitrary jointly boring family of paths in a free-cone evolution can be
safely completed on the entire ambient level. The completion preserves every
prescribed free path and sends every source to their left along its default
path. This is a finite-gap and infinite-path construction; assembling the
completed gaps into a protected strong-product refinement is separate.
-/
namespace BoringMilliken
namespace LevelEvolution.FreeConeSelection

variable {E : LevelEvolution} (F : E.FreeConeSelection)

private theorem dependent_index_heq {k l : Nat} (he : k = l)
    (i : Fin (F.width k)) (j : Fin (F.width l)) (hij : HEq i j) :
    HEq ((F.index k).index i) ((F.index l).index j) := by
  cases he
  cases hij
  rfl

/-- Put the induced free prescriptions at their actual ambient nodes. -/
noncomputable def liftedMaps (s : Nat) (P : (F.unconditionedEvolution.tail s).PathFamily)
    (A : Fin ((F.unconditionedEvolution.tail s).width 0) → Prop) : (E.tail s).Maps :=
  fun k => (P.induced A k).liftSublevel (F.index (s + k))

@[simp] theorem liftedMaps_selected (s : Nat) (P : (F.unconditionedEvolution.tail s).PathFamily)
    (A : Fin ((F.unconditionedEvolution.tail s).width 0) → Prop) (k : Nat)
    (i : Fin (F.width (s + k))) :
    F.liftedMaps s P A k ((F.index (s + k)).index i) = P.induced A k i :=
  Prescription.liftSublevel_selected (F.index (s + k)) (P.induced A k) i

/-- The lifted prescriptions are boring exactly when the free paths are. -/
theorem liftedMaps_boring_iff (s : Nat) (P : (F.unconditionedEvolution.tail s).PathFamily)
    (A : Fin ((F.unconditionedEvolution.tail s).width 0) → Prop) (h : Nat) :
    P.Boring A h ↔ ∀ k < h, ((E.tail s).safety k).boring (F.liftedMaps s P A k) := by
  constructor
  · intro hb k hk
    have hh := hb k hk
    change (E.safety (s + k)).boring
      (Prescription.empty.overlay ((P.induced A k).liftSublevel (F.index (s + k)))) at hh
    exact hh
  · intro hb k hk
    change (E.safety (s + k)).boring
      (Prescription.empty.overlay ((P.induced A k).liftSublevel (F.index (s + k))))
    exact hb k hk

/-- Complete all lifted prescriptions, including those outside the free
cones, by the ambient ordered-safe operation. -/
noncomputable def completedFreePaths (s : Nat) (P : (F.unconditionedEvolution.tail s).PathFamily)
    (A : Fin ((F.unconditionedEvolution.tail s).width 0) → Prop) : (E.tail s).PathFamily :=
  (E.tail s).completedPaths (F.liftedMaps s P A)

/-- The completed ambient path family is jointly boring. -/
theorem completedFreePaths_boring (s : Nat) (P : (F.unconditionedEvolution.tail s).PathFamily)
    (A : Fin ((F.unconditionedEvolution.tail s).width 0) → Prop) (h : Nat) (hP : P.Boring A h) :
    (F.completedFreePaths s P A).Boring (fun _ => True) h := by
  have hlift := (F.liftedMaps_boring_iff s P A h).1 hP
  intro k hk
  change ((E.tail s).safety k).boring
    (((E.tail s).completedPaths (F.liftedMaps s P A)).induced (fun _ => True) k)
  rw [PathFamily.induced_completed]
  exact ((E.tail s).safety k).hereditary _
    (((E.tail s).safety k).complete_boring _ (hlift k hk)) _

/-- Every prescribed free path is retained at every intermediate level. -/
theorem completedFreePaths_selected (s : Nat) (P : (F.unconditionedEvolution.tail s).PathFamily)
    (A : Fin ((F.unconditionedEvolution.tail s).width 0) → Prop)
    (a : Fin ((F.unconditionedEvolution.tail s).width 0)) (ha : A a)
    (h k : Nat) (hk : k ≤ h) :
    (F.completedFreePaths s P A).node ((F.index s).index a) k =
      (F.index (s + k)).index (P.node a k) := by
  let G := E.tail s
  let maps := F.liftedMaps s P A
  let p : ∀ k, Fin (G.width k) := fun k => (F.index (s + k)).index (P.node a k)
  have hp : G.PrescribedPath maps h p := by
    intro j hj
    refine ⟨P.child a j, ?_, ?_⟩
    · change F.liftedMaps s P A j ((F.index (s + j)).index (P.node a j)) = _
      exact (F.liftedMaps_selected s P A j (P.node a j)).trans (P.induced_selected A a ha j)
    · have hstep := P.step a j
      change P.node a (j + 1) = F.target (s + j) (P.node a j) (P.child a j) at hstep
      have htarget := (F.target_index (s + j) (P.node a j) (P.child a j)).symm
      rw [← hstep] at htarget
      apply eq_of_heq
      exact (heq_of_eq htarget).trans
        (F.dependent_index_heq (Nat.add_assoc s j 1) (P.node a (j + 1)) (P.node a (j + 1)) HEq.rfl)
  have hstart : p 0 = (F.index s).index a := by
    exact eq_of_heq (F.dependent_index_heq (Nat.add_zero s) (P.node a 0) a (heq_of_eq (P.start a)))
  have hagree := G.walk_agrees maps h p hp k hk
  rw [hstart] at hagree
  exact hagree

/-- Every ambient source before all active free sources follows its default
path throughout the completion. -/
theorem completedFreePaths_left (s : Nat) (P : (F.unconditionedEvolution.tail s).PathFamily)
    (A : Fin ((F.unconditionedEvolution.tail s).width 0) → Prop)
    (t : Fin ((E.tail s).width 0)) (ht : ∀ a, A a → t < (F.index s).index a)
    (h k : Nat) (hk : k ≤ h) :
    (F.completedFreePaths s P A).node t k = (E.tail s).defaultPath t k := by
  let G := E.tail s
  let maps := F.liftedMaps s P A
  let Q := F.completedFreePaths s P A
  induction k with
  | zero => rfl
  | succ k ih =>
      have hnone : ∀ z, z ≤ Q.node t k → maps k z = none := by
        intro z hz
        by_cases he : ∃ i, (F.index (s + k)).index i = z
        · obtain ⟨i, rfl⟩ := he
          have heq : maps k ((F.index (s + k)).index i) = P.induced A k i :=
            F.liftedMaps_selected s P A k i
          by_cases hn : P.induced A k i = none
          · exact heq.trans hn
          · obtain ⟨a, ha, hp⟩ := (P.induced_domain A k i).1 hn
            have horder := Q.node_order (ht a ha) k
            have hselected := F.completedFreePaths_selected s P A a ha h k (by omega)
            rw [hselected, hp] at horder
            exact False.elim ((not_lt_of_ge hz) horder)
        · exact Prescription.liftSublevel_unselected (F.index (s + k)) (P.induced A k) z (not_exists.mp he)
      change ∀ z, z ≤ G.walk maps t k → maps k z = none at hnone
      have hprev : G.walk maps t k = G.defaultPath t k := ih (by omega)
      change G.walk maps t (k + 1) = G.defaultPath t (k + 1)
      rw [G.walk_succ, G.defaultPath_step, LevelEvolution.transition,
        (G.safety k).completedChild_left _ _ hnone, hprev]
      rfl

/-- One ambient boring completion simultaneously preserves all prescribed
free paths and defaults every ambient source to their left. -/
theorem exists_completedFreePaths (s : Nat) (P : (F.unconditionedEvolution.tail s).PathFamily)
    (A : Fin ((F.unconditionedEvolution.tail s).width 0) → Prop) (h : Nat) (hP : P.Boring A h) :
    ∃ Q : (E.tail s).PathFamily, Q.Boring (fun _ => True) h ∧
      (∀ a, A a → ∀ k ≤ h, Q.node ((F.index s).index a) k =
        (F.index (s + k)).index (P.node a k)) ∧
      (∀ t, (∀ a, A a → t < (F.index s).index a) → ∀ k ≤ h,
        Q.node t k = (E.tail s).defaultPath t k) := by
  refine ⟨F.completedFreePaths s P A, F.completedFreePaths_boring s P A h hP, ?_, ?_⟩
  · intro a ha k hk; exact F.completedFreePaths_selected s P A a ha h k hk
  · intro t ht k hk; exact F.completedFreePaths_left s P A t ht h k hk

/-- If the free paths are boring at every finite height, a single completion
works at every height with the same preservation and default properties. -/
theorem exists_completedFreePaths_infinite (s : Nat) (P : (F.unconditionedEvolution.tail s).PathFamily)
    (A : Fin ((F.unconditionedEvolution.tail s).width 0) → Prop) (hP : ∀ h, P.Boring A h) :
    ∃ Q : (E.tail s).PathFamily, (∀ h, Q.Boring (fun _ => True) h) ∧
      (∀ a, A a → ∀ k, Q.node ((F.index s).index a) k =
        (F.index (s + k)).index (P.node a k)) ∧
      (∀ t, (∀ a, A a → t < (F.index s).index a) → ∀ k,
        Q.node t k = (E.tail s).defaultPath t k) := by
  refine ⟨F.completedFreePaths s P A, fun h => F.completedFreePaths_boring s P A h (hP h), ?_, ?_⟩
  · intro a ha k; exact F.completedFreePaths_selected s P A a ha k k (le_refl k)
  · intro t ht k; exact F.completedFreePaths_left s P A t ht k k (le_refl k)

end LevelEvolution.FreeConeSelection
end BoringMilliken
