import BoringMilliken.Paths

/-! # Long partial extension maps from paths

A family of paths determines a partial basic map at every intermediate
level.  Ordered targets ensure that paths from distinct starting nodes do
not merge, so these basic maps are unambiguous.  This file constructs the
maps and their exact domains, proves that restriction preserves boringness,
and completes them without changing any originally prescribed path.

The representation includes an arbitrary continuation beyond the finite
height under consideration.  Transport between this path representation
and an ambient forest extension map is a separate geometric obligation.
-/

namespace BoringMilliken
namespace OrderedSafety

variable {n : Nat} {Child : Fin n → Type u} (B : OrderedSafety Child)

/-- At an originally missing coordinate, completion uses the safe choice
determined by the original earlier prescription. -/
theorem completedChild_missing (f : Prescription Child) (x : Fin n) (hx : f x = none) :
    B.completedChild f x = B.safe x (f.before x) := by
  have h := B.complete_missing f x hx
  rw [B.completedChild_spec f x] at h
  exact Option.some.inj h

end OrderedSafety

namespace LevelEvolution

variable (E : LevelEvolution)

/-- Rebase an evolution at an arbitrary ambient level. -/
def tail (s : Nat) : LevelEvolution where
  width := fun k => E.width (s + k)
  child := fun k x => E.child (s + k) x
  target := fun k x a => E.target (s + k) x a
  target_order := fun k x y h a b => E.target_order (s + k) x y h a b
  safety := fun k => E.safety (s + k)

/-- One path from each starting node, including an arbitrary continuation
after the finite height used by a particular long map. -/
structure PathFamily where
  node : (a : Fin (E.width 0)) → (k : Nat) → Fin (E.width k)
  child : (a : Fin (E.width 0)) → (k : Nat) → E.child k (node a k)
  start : ∀ a, node a 0 = a
  step : ∀ a k, node a (k + 1) = E.target k (node a k) (child a k)

/-- The paths given by completion of any family of basic maps. -/
noncomputable def completedPaths (f : E.Maps) : E.PathFamily where
  node := E.walk f
  child := fun a k => (E.safety k).completedChild (f k) (E.walk f a k)
  start := E.walk_zero f
  step := by intro a k; rfl

theorem walk_lt_iff (f : E.Maps) (a b : Fin (E.width 0)) (k : Nat) :
    E.walk f a k < E.walk f b k ↔ a < b := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact hab
    · by_cases he : a = b
      · subst b; omega
      · have hba : b < a := by omega
        have h' := E.walk_order f hba k
        omega
  · exact fun h => E.walk_order f h k

namespace PathFamily

variable {E} (P : E.PathFamily)

/-- Paths beginning in the original order remain in that order. -/
theorem node_order {a b : Fin (E.width 0)} (hab : a < b) (k : Nat) :
    P.node a k < P.node b k := by
  induction k with
  | zero => simpa [P.start] using hab
  | succ k ih =>
      rw [P.step, P.step]
      exact E.target_order k _ _ ih _ _

/-- Distinct starting nodes never merge. -/
theorem node_injective (k : Nat) : Function.Injective (fun a => P.node a k) := by
  intro a b h
  change P.node a k = P.node b k at h
  by_cases hab : a = b
  · exact hab
  · have hval : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
    have hcases : a < b ∨ b < a := by omega
    cases hcases with
    | inl hlt =>
        have hlt' := P.node_order hlt k
        rw [h] at hlt'
        omega
    | inr hlt =>
        have hlt' := P.node_order hlt k
        rw [h] at hlt'
        omega

/-- The basic maps traced by exactly the selected starting nodes. -/
noncomputable def induced (active : Fin (E.width 0) → Prop) : E.Maps := by
  classical
  exact fun k y => if h : ∃ a, active a ∧ P.node a k = y then
    (Classical.choose_spec h).2 ▸ some (P.child (Classical.choose h) k)
  else none

@[simp] theorem induced_selected (active : Fin (E.width 0) → Prop)
    (a : Fin (E.width 0)) (ha : active a) (k : Nat) :
    P.induced active k (P.node a k) = some (P.child a k) := by
  classical
  unfold induced
  split
  next h =>
    have transport (b : Fin (E.width 0)) (hb : P.node b k = P.node a k) :
        Eq.ndrec (motive := fun x => Option (E.child k x)) (some (P.child b k)) hb =
          some (P.child a k) := by
      have he : b = a := P.node_injective k hb
      subst b
      rfl
    exact transport _ _
  next h => exact False.elim (h ⟨a, ha, rfl⟩)

/-- No extraneous prescriptions are introduced at later levels. -/
theorem induced_domain (active : Fin (E.width 0) → Prop) (k : Nat)
    (y : Fin (E.width k)) :
    P.induced active k y ≠ none ↔ ∃ a, active a ∧ P.node a k = y := by
  classical
  by_cases h : ∃ a, active a ∧ P.node a k = y
  · obtain ⟨a, ha, rfl⟩ := h
    have hex : ∃ b, active b ∧ P.node b k = P.node a k := ⟨a, ha, rfl⟩
    simp [ha, hex]
  · simp [induced, h]

/-- The mask of the nodes reached by a given subset of starting nodes. -/
noncomputable def reached (active : Fin (E.width 0) → Prop) (k : Nat) :
    Fin (E.width k) → Bool := by
  classical
  exact fun y => decide (∃ a, active a ∧ P.node a k = y)

/-- Restricting the long map is the same as restricting every induced
basic map to the corresponding reached nodes. -/
theorem induced_restriction (active smaller : Fin (E.width 0) → Prop)
    (hsub : ∀ a, smaller a → active a) (k : Nat) :
    P.induced smaller k = (P.induced active k).restrict (P.reached smaller k) := by
  classical
  funext y
  by_cases h : ∃ a, smaller a ∧ P.node a k = y
  · obtain ⟨a, ha, rfl⟩ := h
    have hex : ∃ b, smaller b ∧ P.node b k = P.node a k := ⟨a, ha, rfl⟩
    simp [Prescription.restrict, reached, ha, hsub a ha, hex]
  · simp [induced, Prescription.restrict, reached, h]

/-- The selected paths are exactly the paths prescribed by the induced
basic maps. -/
theorem prescribed (active : Fin (E.width 0) → Prop) (a : Fin (E.width 0))
    (ha : active a) (h : Nat) : E.PrescribedPath (P.induced active) h (P.node a) := by
  intro k hk
  exact ⟨P.child a k, P.induced_selected active a ha k, (P.step a k).symm⟩

/-- A long map is boring exactly when all of its traced basic maps are
boring. Only the finite interval below `h` is relevant. -/
def Boring (active : Fin (E.width 0) → Prop) (h : Nat) : Prop :=
  ∀ k < h, (E.safety k).boring (P.induced active k)

theorem boring_restrict (active smaller : Fin (E.width 0) → Prop) (h : Nat)
    (hf : P.Boring active h) (hsub : ∀ a, smaller a → active a) :
    P.Boring smaller h := by
  intro k hk
  rw [P.induced_restriction active smaller hsub k]
  exact (E.safety k).hereditary _ (hf k hk) _

/-- Completing each basic map yields boring basic maps on the full levels. -/
theorem completion_boring (active : Fin (E.width 0) → Prop) (h : Nat)
    (hf : P.Boring active h) (k : Nat) (hk : k < h) :
    (E.safety k).boring (E.completeMaps (P.induced active) k) :=
  (E.safety k).complete_boring _ (hf k hk)

/-- The completed long map agrees with the prescribed path at every
intermediate level. -/
theorem completion_agrees (active : Fin (E.width 0) → Prop) (a : Fin (E.width 0))
    (ha : active a) (h k : Nat) (hk : k ≤ h) :
    E.walk (P.induced active) a k = P.node a k := by
  simpa [P.start] using E.walk_agrees (P.induced active) h (P.node a)
    (P.prescribed active a ha h) k hk

/-- At an intermediate node on the completed path from `x`, the original
prescription to its left comes exactly from starting nodes to the left of
`x`. Thus choices at `x` cannot depend on original paths to its right. -/
theorem prefix_eq_earlier (active : Fin (E.width 0) → Prop)
    (x : Fin (E.width 0)) (h k : Nat) (hk : k ≤ h) :
    (P.induced active k).before (E.walk (P.induced active) x k) =
      P.induced (fun a => active a ∧ a < x) k := by
  classical
  funext y
  by_cases hy : y < E.walk (P.induced active) x k
  · have hb : (P.induced active k).before (E.walk (P.induced active) x k) y =
        P.induced active k y := by simp [Prescription.before, Prescription.restrict, hy]
    rw [hb]
    by_cases hn : P.induced active k y = none
    · rw [hn]
      rw [P.induced_restriction active (fun a => active a ∧ a < x) (by intro a ha; exact ha.1) k]
      simp [Prescription.restrict, hn]
    · obtain ⟨a, ha, hay⟩ := (P.induced_domain active k y).1 hn
      have hagree := P.completion_agrees active a ha h k hk
      have hpaths : E.walk (P.induced active) a k < E.walk (P.induced active) x k := by
        rw [hagree, hay]
        exact hy
      have hax : a < x := (E.walk_lt_iff _ a x k).1 hpaths
      rw [← hay]
      simp [ha, hax]
  · have hearlier : P.induced (fun a => active a ∧ a < x) k y = none := by
      by_cases hn : P.induced (fun a => active a ∧ a < x) k y = none
      · exact hn
      · exfalso
        obtain ⟨a, ha, hay⟩ := (P.induced_domain (fun a => active a ∧ a < x) k y).1 hn
        have hagree := P.completion_agrees active a ha.1 h k hk
        have hlt := E.walk_order (P.induced active) ha.2 k
        rw [hagree, hay] at hlt
        exact hy hlt
    simp [Prescription.before, Prescription.restrict, hy, hearlier]

/-- An initially unprescribed starting node stays outside the induced
domain at every level of its completed path. -/
theorem completion_unassigned (active : Fin (E.width 0) → Prop)
    (x : Fin (E.width 0)) (hx : ¬ active x) (h k : Nat) (hk : k ≤ h) :
    P.induced active k (E.walk (P.induced active) x k) = none := by
  by_cases hn : P.induced active k (E.walk (P.induced active) x k) = none
  · exact hn
  · exfalso
    obtain ⟨a, ha, he⟩ := (P.induced_domain active k _).1 hn
    have hagree := P.completion_agrees active a ha h k hk
    have hxa : x = a := (E.completedPaths (P.induced active)).node_injective k
      (he.symm.trans hagree.symm)
    exact hx (hxa ▸ ha)

/-- At each step of a newly completed path, the safe choice depends only
on the paths originally starting before that path. -/
theorem completion_missing (active : Fin (E.width 0) → Prop)
    (x : Fin (E.width 0)) (hx : ¬ active x) (h k : Nat) (hk : k < h) :
    E.walk (P.induced active) x (k + 1) =
      E.target k (E.walk (P.induced active) x k)
        ((E.safety k).safe (E.walk (P.induced active) x k)
          (P.induced (fun a => active a ∧ a < x) k)) := by
  rw [E.walk_succ]
  unfold transition
  rw [(E.safety k).completedChild_missing _ _ (P.completion_unassigned active x hx h k (by omega)),
    P.prefix_eq_earlier active x h k (by omega)]

/-- Inducing maps from completed paths and then selecting starting nodes is
a restriction of the already completed basic maps. -/
theorem induced_completed (f : E.Maps) (active : Fin (E.width 0) → Prop) (k : Nat) :
    (E.completedPaths f).induced active k =
      (E.completeMaps f k).restrict ((E.completedPaths f).reached active k) := by
  classical
  funext y
  by_cases h : ∃ a, active a ∧ (E.completedPaths f).node a k = y
  · obtain ⟨a, ha, rfl⟩ := h
    have hex : ∃ b, active b ∧ (E.completedPaths f).node b k =
        (E.completedPaths f).node a k := ⟨a, ha, rfl⟩
    have hr : (E.completedPaths f).reached active k ((E.completedPaths f).node a k) = true := by
      simp [reached, hex]
    rw [(E.completedPaths f).induced_selected active a ha k]
    rw [Prescription.restrict, hr]
    change some ((E.safety k).completedChild (f k) (E.walk f a k)) =
      (E.safety k).complete (f k) (E.walk f a k)
    exact ((E.safety k).completedChild_spec _ _).symm
  · simp [induced, Prescription.restrict, reached, h]

/-- Any selection of paths from the completed map remains boring. -/
theorem completed_selection_boring (active selected : Fin (E.width 0) → Prop)
    (h : Nat) (hf : P.Boring active h) :
    (E.completedPaths (P.induced active)).Boring selected h := by
  intro k hk
  rw [induced_completed]
  exact (E.safety k).hereditary _ ((E.safety k).complete_boring _ (hf k hk)) _

/-- Adjoining the completed path of one node preserves boringness. -/
theorem adjoin_boring (active : Fin (E.width 0) → Prop) (x : Fin (E.width 0))
    (h : Nat) (hf : P.Boring active h) :
    (E.completedPaths (P.induced active)).Boring (fun a => active a ∨ a = x) h :=
  P.completed_selection_boring active (fun a => active a ∨ a = x) h hf

/-- The completed path to the left of the original domain uses only the
distinguished left successors. -/
theorem completion_left (active : Fin (E.width 0) → Prop)
    (x : Fin (E.width 0)) (hx : ∀ a, active a → x < a) (h k : Nat) (hk : k < h) :
    E.walk (P.induced active) x (k + 1) =
      E.target k (E.walk (P.induced active) x k)
        ((E.safety k).safe (E.walk (P.induced active) x k) Prescription.empty) := by
  apply E.walk_left_of_before_domain (P.induced active) h active P.node P.start
  · intro a ha
    exact P.prescribed active a ha h
  · intro k hk y
    exact P.induced_domain active k y
  · exact hx
  · exact hk

end PathFamily
end LevelEvolution
end BoringMilliken
