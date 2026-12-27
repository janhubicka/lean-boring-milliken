import BoringMilliken.GapTransport
import BoringMilliken.PathComposition

/-! A genuinely prefix-dependent safety rule on two ordered nodes. A right
choice at the first node forces a right choice at the second. The example is
an ordered-level system; actual forest edges are checked separately. -/

namespace BoringMilliken.LongMapExample

def coupled : OrderedSafety (fun _ : Fin 2 => Bool) where
  boring := fun f => f 0 ≠ some true ∨ f 1 ≠ some false
  nonempty := ⟨Prescription.empty, by simp [Prescription.empty]⟩
  hereditary := by
    intro f hf keep
    rcases hf with h0 | h1
    · left
      cases hk : keep 0 <;> simp [Prescription.restrict, hk, h0]
    · right
      cases hk : keep 1 <;> simp [Prescription.restrict, hk, h1]
  safe := fun _ before => if before 0 = some true then true else false
  safety := by
    intro f hf x hx
    have hcases : x = 0 ∨ x = 1 := by
      have h := x.isLt
      omega
    rcases hcases with h0 | h1
    · subst x
      left
      simp [Prescription.before, Prescription.restrict]
    · subst x
      by_cases h0 : f 0 = some true
      · right
        simp [Prescription.before, Prescription.restrict, h0]
      · left
        simpa [Prescription.insert_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0)] using h0

def evolution : LevelEvolution where
  width := fun _ => 2
  child := fun _ _ => Bool
  target := fun _ x _ => x
  target_order := by intro k x y h a b; exact h
  safety := fun _ => coupled

def paths : evolution.PathFamily where
  node := fun a _ => a
  child := fun a _ => if a.val = 0 then true else false
  start := by intro a; rfl
  step := by intro a k; rfl

def active (a : Fin 2) : Prop := a = 0

theorem initial_boring : paths.Boring active 2 := by
  intro k hk
  right
  have hn : paths.induced active k (1 : Fin 2) = none := by
    by_cases h : paths.induced active k (1 : Fin 2) = none
    · exact h
    · exfalso
      obtain ⟨a, ha, he⟩ := (paths.induced_domain active k (1 : Fin 2)).1 h
      change a = (1 : Fin 2) at he
      change a = (0 : Fin 2) at ha
      exact (by decide : (0 : Fin 2) ≠ 1) (ha.symm.trans he)
  rw [hn]
  intro h
  cases h

/-- At every step the newly added second path must choose right, because
the originally prescribed first path chooses right. -/
theorem added_child_is_right (k : Nat) (hk : k < 2) :
    (evolution.safety k).completedChild (paths.induced active k)
      (evolution.walk (paths.induced active) (1 : Fin 2) k) = true := by
  classical
  have hnot : ¬ active (1 : Fin 2) := by
    change (1 : Fin 2) ≠ 0
    decide
  have hu := paths.completion_unassigned active (1 : Fin 2) hnot 2 k (by omega)
  rw [(evolution.safety k).completedChild_missing _ _ hu,
    paths.prefix_eq_earlier active (1 : Fin 2) 2 k (by omega)]
  have ha : active 0 ∧ (0 : Fin 2) < 1 := by
    change (0 : Fin 2) = 0 ∧ (0 : Fin 2) < 1
    decide
  have h0 := paths.induced_selected (fun a => active a ∧ a < (1 : Fin 2)) (0 : Fin 2) ha k
  change paths.induced (fun a => active a ∧ a < (1 : Fin 2)) k (0 : Fin 2) = some true at h0
  change coupled.safe (evolution.walk (paths.induced active) (1 : Fin 2) k)
    (paths.induced (fun a => active a ∧ a < (1 : Fin 2)) k) = true
  simp only [coupled, h0, ↓reduceIte]

example : (evolution.completedPaths (paths.induced active)).Boring
    (fun a => active a ∨ a = (1 : Fin 2)) 2 :=
  paths.adjoin_boring active (1 : Fin 2) 2 initial_boring

def gapPaths : evolution.afterFirst.PathFamily where
  node := fun a _ => a
  child := fun _ _ => false
  start := by intro a; rfl
  step := by intro a k; rfl

theorem gap_full_boring : gapPaths.Boring (fun _ => True) 2 := by
  intro k hk
  left
  have h0 := gapPaths.induced_selected (fun _ => True) (0 : Fin 2) trivial k
  change gapPaths.induced (fun _ => True) k (0 : Fin 2) = some false at h0
  rw [h0]
  decide

def firstRight : Prescription (evolution.child 0) := fun x =>
  if x.val = 0 then some true else none

/-- The gap theorem applies while the first edge uses a coupled, nontrivial
right choice and the continuation itself consists entirely of left choices. -/
example : (evolution.graft (fun a => (evolution.safety 0).completedChild firstRight a) gapPaths).Boring
    (fun a => firstRight a ≠ none) 3 := by
  apply (evolution.graft_boring_iff firstRight gapPaths 2 gap_full_boring).2
  right
  change (none : Option Bool) ≠ some false
  decide

def tailPaths : (evolution.tail 1).PathFamily where
  node := fun a _ => a
  child := fun _ _ => false
  start := by intro a; rfl
  step := by intro a k; rfl

theorem tail_boring : tailPaths.Boring active 2 := by
  intro k hk
  left
  have ha : active (0 : Fin 2) := rfl
  have hv := tailPaths.induced_selected active (0 : Fin 2) ha k
  change tailPaths.induced active k (0 : Fin 2) = some false at hv
  rw [hv]
  decide

/-- A right-going first segment and a left-going second segment compose
on the shared partial domain, even for the coupled safety rule. -/
example : ∃ R : evolution.PathFamily,
    R.Boring active 3 ∧ R.node (0 : Fin 2) 3 = (0 : Fin 2) := by
  have hp : paths.Boring active 1 := by
    intro k hk
    exact initial_boring k (by omega)
  obtain ⟨R, hR, he⟩ := evolution.compose_paths paths 1 tailPaths active active 2 hp tail_boring
  refine ⟨R, ?_, ?_⟩
  · apply R.boring_restrict _ active 3 hR
    intro a ha
    change active a ∧ active (paths.node a 1)
    exact ⟨ha, ha⟩
  · have ha : evolution.compDomain paths 1 active active (0 : Fin 2) := by
      change active (0 : Fin 2) ∧ active (paths.node (0 : Fin 2) 1)
      exact ⟨rfl, rfl⟩
    exact he (0 : Fin 2) ha

end BoringMilliken.LongMapExample
