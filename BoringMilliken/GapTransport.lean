import BoringMilliken.LongMaps
import BoringMilliken.SublevelConditioning

/-! # Transporting boringness across a filled gap

Fix a full boring continuation from the level immediately after the source.
Choose a basic partial map at the source, then follow that continuation.
The resulting long map is boring exactly when the initial basic map is
boring. This is the finite-level mechanism behind inducing a boring system
on a strong subtree. Showing that an arbitrary strong subtree supplies the
required common continuation remains a separate geometric step.
-/

namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- Drop the first level, keeping successor indices definitionally aligned. -/
def afterFirst : LevelEvolution where
  width := fun k => E.width (k + 1)
  child := fun k x => E.child (k + 1) x
  target := fun k x a => E.target (k + 1) x a
  target_order := fun k x y h a b => E.target_order (k + 1) x y h a b
  safety := fun k => E.safety (k + 1)

/-- Choose one first edge at every source node and follow the given
continuation from its target. -/
def graft (c : (a : Fin (E.width 0)) → E.child 0 a)
    (Q : E.afterFirst.PathFamily) : E.PathFamily where
  node a
    | 0 => a
    | k + 1 => Q.node (E.target 0 a (c a)) k
  child a
    | 0 => c a
    | k + 1 => Q.child (E.target 0 a (c a)) k
  start := by intro a; rfl
  step := by
    intro a k
    cases k with
    | zero => exact Q.start (E.target 0 a (c a))
    | succ k => exact Q.step (E.target 0 a (c a)) k

/-- The first-step prescription associated to the domain of a basic map
is that original map, when missing first edges are filled by completion. -/
theorem graft_induced_zero (f : Prescription (E.child 0)) (Q : E.afterFirst.PathFamily) :
    let c := fun a => (E.safety 0).completedChild f a
    (E.graft c Q).induced (fun a => f a ≠ none) 0 = f := by
  funext y
  cases hy : f y with
  | none =>
      by_cases hn : (E.graft (fun a => (E.safety 0).completedChild f a) Q).induced
          (fun a => f a ≠ none) 0 y = none
      · exact hn
      · exfalso
        obtain ⟨a, ha, hay⟩ :=
          ((E.graft (fun a => (E.safety 0).completedChild f a) Q).induced_domain
            (fun a => f a ≠ none) 0 y).1 hn
        change a = y at hay
        subst a
        exact ha hy
  | some v =>
      have ha : f y ≠ none := by simp [hy]
      have hs := (E.graft (fun a => (E.safety 0).completedChild f a) Q).induced_selected
        (fun a => f a ≠ none) y ha 0
      change (E.graft (fun a => (E.safety 0).completedChild f a) Q).induced
        (fun a => f a ≠ none) 0 y = some ((E.safety 0).completedChild f y) at hs
      rw [(E.safety 0).completedChild_agrees f y v hy] at hs
      exact hs

/-- At subsequent levels the grafted map is precisely the restriction of the
continuation to the first-step targets of the original domain. -/
theorem graft_induced_succ (c : (a : Fin (E.width 0)) → E.child 0 a)
    (Q : E.afterFirst.PathFamily) (active : Fin (E.width 0) → Prop) (k : Nat) :
    (E.graft c Q).induced active (k + 1) =
      Q.induced (fun y => ∃ a, active a ∧ E.target 0 a (c a) = y) k := by
  classical
  funext y
  by_cases hex : ∃ a, active a ∧ Q.node (E.target 0 a (c a)) k = y
  · obtain ⟨a, ha, rfl⟩ := hex
    have hfirst : ∃ b, active b ∧ E.target 0 b (c b) = E.target 0 a (c a) := ⟨a, ha, rfl⟩
    have hp := (E.graft c Q).induced_selected active a ha (k + 1)
    have hq := Q.induced_selected (fun y => ∃ b, active b ∧ E.target 0 b (c b) = y)
      (E.target 0 a (c a)) hfirst k
    change (E.graft c Q).induced active (k + 1) (Q.node (E.target 0 a (c a)) k) =
      some (Q.child (E.target 0 a (c a)) k) at hp
    exact hp.trans hq.symm
  · have hp : (E.graft c Q).induced active (k + 1) y = none := by
      by_cases hn : (E.graft c Q).induced active (k + 1) y = none
      · exact hn
      · exfalso
        obtain ⟨a, ha, hay⟩ := ((E.graft c Q).induced_domain active (k + 1) y).1 hn
        exact hex ⟨a, ha, hay⟩
    have hq : Q.induced (fun z => ∃ a, active a ∧ E.target 0 a (c a) = z) k y = none := by
      by_cases hn : Q.induced (fun z => ∃ a, active a ∧ E.target 0 a (c a) = z) k y = none
      · exact hn
      · exfalso
        obtain ⟨z, ⟨a, ha, haz⟩, hzy⟩ :=
          (Q.induced_domain (fun z => ∃ a, active a ∧ E.target 0 a (c a) = z) k y).1 hn
        subst z
        exact hex ⟨a, ha, hzy⟩
    exact hp.trans hq.symm

/-- Following a full boring continuation converts the first-step boring
condition exactly into boringness of the entire long partial map. -/
theorem graft_boring_iff (f : Prescription (E.child 0)) (Q : E.afterFirst.PathFamily)
    (h : Nat) (hq : Q.Boring (fun _ => True) h) :
    let c := fun a => (E.safety 0).completedChild f a
    (E.graft c Q).Boring (fun a => f a ≠ none) (h + 1) ↔ (E.safety 0).boring f := by
  constructor
  · intro hb
    have hzero := hb 0 (Nat.zero_lt_succ h)
    simpa [E.graft_induced_zero f Q] using hzero
  · intro hf k hk
    cases k with
    | zero => simpa [E.graft_induced_zero f Q] using hf
    | succ k =>
        rw [E.graft_induced_succ]
        have hrestrict := Q.boring_restrict (fun _ => True)
          (fun y => ∃ a, f a ≠ none ∧
            E.target 0 a ((E.safety 0).completedChild f a) = y)
          h hq (by intro a ha; trivial)
        exact hrestrict k (by omega)

/-- A boring partial continuation can be completed to a full boring
continuation without moving any of its selected paths on the finite gap. -/
theorem fullContinuation_exists (Q : E.afterFirst.PathFamily)
    (active : Fin (E.afterFirst.width 0) → Prop) (h : Nat) (hq : Q.Boring active h) :
    ∃ R : E.afterFirst.PathFamily,
      R.Boring (fun _ => True) h ∧
        ∀ a, active a → ∀ k ≤ h, R.node a k = Q.node a k := by
  refine ⟨(E.afterFirst).completedPaths (Q.induced active),
    Q.completed_selection_boring active (fun _ => True) h hq, ?_⟩
  intro a ha k hk
  exact Q.completion_agrees active a ha h k hk

/-- Ordered safety on any selected family of source nodes. A child in this
system denotes the original first edge; a strong subtree identifies it with
the unique selected descendant above that edge. -/
noncomputable def gapSafety {m : Nat} (e : OrderedSublevel m (E.width 0)) :
    OrderedSafety (fun i => E.child 0 (e.index i)) :=
  (E.safety 0).conditionedSublevel e Prescription.empty (E.safety 0).boring_empty (by
    intro i
    rfl)

@[simp] theorem gapSafety_boring {m : Nat} (e : OrderedSublevel m (E.width 0))
    (f : Prescription (fun i => E.child 0 (e.index i))) :
    (E.gapSafety e).boring f ↔ (E.safety 0).boring (f.liftSublevel e) := by
  change (E.safety 0).boring (Prescription.empty.overlay (f.liftSublevel e)) ↔ _
  have he : Prescription.empty.overlay (f.liftSublevel e) = f.liftSublevel e := by
    funext x
    simp [Prescription.overlay, Prescription.empty]
  rw [he]

/-- For a fixed full boring gap, the selected-node system is boring exactly
when its continuation through that gap is boring. -/
theorem gapSafety_path_iff {m : Nat} (e : OrderedSublevel m (E.width 0))
    (f : Prescription (fun i => E.child 0 (e.index i)))
    (Q : E.afterFirst.PathFamily) (h : Nat) (hq : Q.Boring (fun _ => True) h) :
    let ambient := f.liftSublevel e
    let c := fun a => (E.safety 0).completedChild ambient a
    (E.graft c Q).Boring (fun a => ambient a ≠ none) (h + 1) ↔ (E.gapSafety e).boring f := by
  exact (E.graft_boring_iff (f.liftSublevel e) Q h hq).trans (E.gapSafety_boring e f).symm

/-- All immediate children of a selected source family. In a strong
subtree, each of these roots has exactly one selected continuation. -/
def firstBoundary {m : Nat} (e : OrderedSublevel m (E.width 0)) :
    Fin (E.width 1) → Prop := fun y =>
  ∃ (i : Fin m) (v : E.child 0 (e.index i)), E.target 0 (e.index i) v = y

/-- A boring gap on the full boundary can be completed to a common full
continuation. It retains every boundary path, and the induced ordered system
has exactly the boring maps that result from continuing through this gap.
This assumes an actual strong subtree's gap has already been represented by
the path family `Q`; it does not construct that geometric representation. -/
theorem induced_gap_exists {m : Nat} (e : OrderedSublevel m (E.width 0))
    (Q : E.afterFirst.PathFamily) (h : Nat) (hq : Q.Boring (E.firstBoundary e) h) :
    ∃ R : E.afterFirst.PathFamily,
      R.Boring (fun _ => True) h ∧
      (∀ (i : Fin m) (v : E.child 0 (e.index i)) k, k ≤ h →
        R.node (E.target 0 (e.index i) v) k = Q.node (E.target 0 (e.index i) v) k) ∧
      (∀ f : Prescription (fun i => E.child 0 (e.index i)),
        let ambient := f.liftSublevel e
        let c := fun a => (E.safety 0).completedChild ambient a
        (E.graft c R).Boring (fun a => ambient a ≠ none) (h + 1) ↔
          (E.gapSafety e).boring f) := by
  obtain ⟨R, hR, hpaths⟩ := E.fullContinuation_exists Q (E.firstBoundary e) h hq
  refine ⟨R, hR, ?_, ?_⟩
  · intro i v k hk
    exact hpaths _ ⟨i, v, rfl⟩ k hk
  · intro f
    exact E.gapSafety_path_iff e f R h hR

end LevelEvolution
end BoringMilliken
