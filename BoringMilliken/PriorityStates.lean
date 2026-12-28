import BoringMilliken.FinitePriority

/-! # Ordered priority for properties of entire extension maps

The induction in the Halpern--Läuchli argument needs to remember the map
built so far: the property of a slice refers to the images of all tuples
using its distinguished node. This generalizes `finite_priority`, whose
property depends only on the current image of an individual node.
-/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- A full boring map from level zero, represented by all of its paths. -/
structure PriorityState where
  height : Nat
  paths : E.PathFamily
  boring : paths.Boring (fun _ => True) height

namespace PriorityState

/-- The identity on the initial level. -/
noncomputable def initial : E.PriorityState where
  height := 0
  paths := E.completedPaths E.emptyMaps
  boring := by intro k hk; omega

/-- Append a full boring map at the current level. -/
noncomputable def extend (s : E.PriorityState) (h : Nat)
    (Q : (E.tail s.height).PathFamily) (hQ : Q.Boring (fun _ => True) h) : E.PriorityState where
  height := s.height + h
  paths := E.completedPaths (E.gluedMaps s.paths s.height Q (fun _ => True) (fun _ => True))
  boring := by
    have hb := E.glued_completed_boring s.paths s.height Q (fun _ => True) (fun _ => True)
      h s.boring hQ
    exact (E.completedPaths _).boring_restrict _ _ _ hb (by intro a ha; exact ⟨trivial, trivial⟩)

@[simp] theorem extend_height (s : E.PriorityState) (h : Nat)
    (Q : (E.tail s.height).PathFamily) (hQ : Q.Boring (fun _ => True) h) :
    (s.extend E h Q hQ).height = s.height + h := rfl

/-- At the final level, the appended map has precisely the composite endpoints. -/
theorem extend_endpoint (s : E.PriorityState) (h : Nat)
    (Q : (E.tail s.height).PathFamily) (hQ : Q.Boring (fun _ => True) h)
    (a : Fin (E.width 0)) :
    (s.extend E h Q hQ).paths.node a (s.extend E h Q hQ).height =
      Q.node (s.paths.node a s.height) h := by
  exact E.glued_after_agrees s.paths s.height Q (fun _ => True) (fun _ => True)
    a ⟨trivial, trivial⟩ h

/-- The initial portion of an accumulated map survives an extension. -/
theorem extend_prefix (s : E.PriorityState) (h : Nat)
    (Q : (E.tail s.height).PathFamily) (hQ : Q.Boring (fun _ => True) h)
    (a : Fin (E.width 0)) (k : Nat) (hk : k ≤ s.height) :
    (s.extend E h Q hQ).paths.node a k = s.paths.node a k := by
  exact E.glued_before_agrees s.paths s.height Q (fun _ => True) (fun _ => True)
    a ⟨trivial, trivial⟩ k hk

end PriorityState

/-- Process the selected sources from left to right. A new full boring map
establishes its own requirement and follows default paths on all earlier
sources. The requirements may depend on the *whole accumulated map*, and
need only be preserved when their own source follows its default path. -/
theorem finite_priority_on_states (A : Fin (E.width 0) → Prop)
    (good : E.PriorityState → Fin (E.width 0) → Prop)
    (hstable : ∀ (s : E.PriorityState) a, good s a → ∀ h
      (Q : (E.tail s.height).PathFamily) (hQ : Q.Boring (fun _ => True) h),
      Q.node (s.paths.node a s.height) h =
        (E.tail s.height).defaultPath (s.paths.node a s.height) h →
      good (s.extend E h Q hQ) a)
    (hchoose : ∀ (s : E.PriorityState) a, A a →
      ∃ (h : Nat) (Q : (E.tail s.height).PathFamily) (hQ : Q.Boring (fun _ => True) h),
        (∀ b, b < s.paths.node a s.height →
          Q.node b h = (E.tail s.height).defaultPath b h) ∧
        good (s.extend E h Q hQ) a) :
    ∃ s : E.PriorityState, ∀ a, A a → good s a := by
  classical
  have stage : ∀ i, i ≤ E.width 0 → ∃ s : E.PriorityState,
      ∀ a, A a → a.val < i → good s a := by
    intro i
    induction i with
    | zero =>
        intro _
        exact ⟨PriorityState.initial E, by intro a ha hi; omega⟩
    | succ i ih =>
        intro hi
        obtain ⟨s, hs⟩ := ih (by omega)
        let a : Fin (E.width 0) := ⟨i, by omega⟩
        by_cases ha : A a
        · obtain ⟨h, Q, hQ, hleft, hgood⟩ := hchoose s a ha
          refine ⟨s.extend E h Q hQ, ?_⟩
          intro b hb hbi
          by_cases hlt : b.val < i
          · have hba : b < a := by change b.val < i; exact hlt
            have horder := s.paths.node_order hba s.height
            exact hstable s b (hs b hb hlt) h Q hQ (hleft _ horder)
          · have heq : b = a := by apply Fin.ext; change b.val = i; omega
            subst b
            exact hgood
        · refine ⟨s, ?_⟩
          intro b hb hbi
          apply hs b hb
          by_contra hn
          have heq : b = a := by apply Fin.ext; change b.val = i; omega
          exact ha (heq ▸ hb)
  obtain ⟨s, hs⟩ := stage (E.width 0) (le_refl _)
  exact ⟨s, fun a ha => hs a ha a.isLt⟩

end LevelEvolution
end BoringMilliken
