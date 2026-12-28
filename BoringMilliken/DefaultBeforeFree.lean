import BoringMilliken.DefaultSuccessors
import BoringMilliken.RootTuples

/-! # Completing free paths with defaults to their left

A whole family of mutually dependent boring paths can be safely completed
without changing any selected path. Every source strictly before that family
then follows its default path. Applied above a boring base tuple, this gives
an actual boring extension with the distinguished coordinate defaulted.
-/
namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- Complete an arbitrary boring partial path family, retaining all chosen
paths and all default paths starting before its domain. -/
theorem complete_paths_before_domain (P : E.PathFamily)
    (A : Fin (E.width 0) → Prop) (h : Nat) (hP : P.Boring A h) :
    ∃ Q : E.PathFamily, Q.Boring (fun _ => True) h ∧
      (∀ a, A a → ∀ k ≤ h, Q.node a k = P.node a k) ∧
      (∀ t, (∀ a, A a → t < a) → ∀ k ≤ h, Q.node t k = E.defaultPath t k) := by
  let Q := E.completedPaths (P.induced A)
  have hQ : Q.Boring (fun _ => True) h := P.completed_selection_boring A (fun _ => True) h hP
  refine ⟨Q, hQ, ?_, ?_⟩
  · intro a ha k hk
    exact P.completion_agrees A a ha h k hk
  · intro t ht k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        have hstep := P.completion_left A t ht h k (by omega)
        change Q.node t (k + 1) = _ at hstep
        have hprev : E.walk (P.induced A) t k = E.defaultPath t k := ih (by omega)
        rw [hstep, E.defaultPath_step, hprev]
        rfl

/-- Above an actual boring base tuple, arbitrary jointly boring free paths
can be completed to a boring tuple while the distinguished coordinate follows
its default path. -/
theorem RootTuple.default_branch_compatible_image (D : E.ParentEdges)
    {m h : Nat} (base : E.BoringRootTuple m) (a : Fin (E.width 0))
    (P : (E.tail m).PathFamily) (A : Fin (E.width m) → Prop)
    (hP : P.Boring A h)
    (hleft : ∀ t, A t → base.1 a < t)
    (hdom : ∀ b, b ≠ a → A (base.1 b)) :
    ∃ (Q : (E.tail m).PathFamily) (hQ : Q.Boring (fun _ => True) h),
      RootTuple.Extends E D base.1 (RootTuple.image E base Q hQ).1 ∧
      (RootTuple.image E base Q hQ).1 a = (E.tail m).defaultPath (base.1 a) h ∧
      ∀ b, b ≠ a → (RootTuple.image E base Q hQ).1 b = P.node (base.1 b) h := by
  obtain ⟨Q, hQ, hagree, hdefault⟩ :=
    (E.tail m).complete_paths_before_domain P A h hP
  refine ⟨Q, hQ, RootTuple.image_extends E D base Q hQ, ?_, ?_⟩
  · exact hdefault (base.1 a) hleft h (le_refl h)
  · intro b hb
    exact hagree (base.1 b) (hdom b hb) h (le_refl h)



/-- One safely completed free path family works simultaneously for every
compatible base in a family, using its own default branch for each base. -/
theorem RootTuple.default_branch_compatible_family {ι : Type u} (D : E.ParentEdges)
    {m h : Nat} (base : ι → E.BoringRootTuple m) (a : Fin (E.width 0))
    (P : (E.tail m).PathFamily) (A : Fin (E.width m) → Prop)
    (hP : P.Boring A h)
    (hleft : ∀ i t, A t → (base i).1 a < t)
    (hdom : ∀ i b, b ≠ a → A ((base i).1 b)) :
    ∃ (Q : (E.tail m).PathFamily) (hQ : Q.Boring (fun _ => True) h),
      ∀ i, RootTuple.Extends E D (base i).1 (RootTuple.image E (base i) Q hQ).1 ∧
        (RootTuple.image E (base i) Q hQ).1 a = (E.tail m).defaultPath ((base i).1 a) h ∧
        ∀ b, b ≠ a → (RootTuple.image E (base i) Q hQ).1 b = P.node ((base i).1 b) h := by
  obtain ⟨Q, hQ, hagree, hdefault⟩ :=
    (E.tail m).complete_paths_before_domain P A h hP
  refine ⟨Q, hQ, ?_⟩
  intro i
  refine ⟨RootTuple.image_extends E D (base i) Q hQ, ?_, ?_⟩
  · exact hdefault ((base i).1 a) (hleft i) h (le_refl h)
  · intro b hb
    exact hagree ((base i).1 b) (hdom i b hb) h (le_refl h)

/-- In particular, a colouring of boring ambient tuples yields a well-defined
vector for all the compatible bases after the common free extension. -/
theorem RootTuple.exists_default_branch_colour_vector {ι : Type u} {κ : Type v}
    (D : E.ParentEdges) {m h : Nat} (base : ι → E.BoringRootTuple m)
    (a : Fin (E.width 0)) (P : (E.tail m).PathFamily) (A : Fin (E.width m) → Prop)
    (hP : P.Boring A h) (hleft : ∀ i t, A t → (base i).1 a < t)
    (hdom : ∀ i b, b ≠ a → A ((base i).1 b))
    (colour : (n : Nat) → E.BoringRootTuple n → κ) :
    ∃ (Q : (E.tail m).PathFamily) (hQ : Q.Boring (fun _ => True) h) (v : ι → κ),
      ∀ i, v i = colour (m + h) (RootTuple.image E (base i) Q hQ) ∧
        RootTuple.Extends E D (base i).1 (RootTuple.image E (base i) Q hQ).1 ∧
        (RootTuple.image E (base i) Q hQ).1 a = (E.tail m).defaultPath ((base i).1 a) h ∧
        ∀ b, b ≠ a → (RootTuple.image E (base i) Q hQ).1 b = P.node ((base i).1 b) h := by
  obtain ⟨Q, hQ, hfamily⟩ := RootTuple.default_branch_compatible_family E D (m := m) (h := h) base a P A hP hleft hdom
  exact ⟨Q, hQ, fun i => colour (m + h) (RootTuple.image E (base i) Q hQ), fun i => ⟨rfl, hfamily i⟩⟩

end LevelEvolution
end BoringMilliken
