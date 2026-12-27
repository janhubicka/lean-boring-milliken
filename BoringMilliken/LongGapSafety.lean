import BoringMilliken.EndpointPaths

/-! # Ordered safety across an arbitrary finite gap

In a parent-decoded level system with injectively named edges, a child in a
thinned level is an actual descendant endpoint. Its unique intermediate path
determines the traced basic maps. These endpoint prescriptions satisfy ordered
safety: completing a missing path depends only on the originally prescribed
paths to its left. No globally safe successor or independence is assumed.

The companion forest adapter constructs the parent decoder from the existing
ambient trees and applies this result to selected ambient levels.
-/

namespace BoringMilliken
namespace LevelEvolution

variable (E : LevelEvolution)

/-- Completions of a missing path agree if their prescribed earlier paths
agree at every intermediate level. -/
theorem completion_missing_congr_earlier (P Q : E.PathFamily)
    (A C : Fin (E.width 0) → Prop) (x : Fin (E.width 0))
    (hxA : ¬ A x) (hxC : ¬ C x) (h : Nat)
    (hp : ∀ k < h, P.induced (fun a => A a ∧ a < x) k =
      Q.induced (fun a => C a ∧ a < x) k) :
    ∀ k ≤ h, E.walk (P.induced A) x k = E.walk (Q.induced C) x k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [P.completion_missing A x hxA h k (by omega),
        Q.completion_missing C x hxC h k (by omega), ih (by omega), hp k (by omega)]

namespace ParentEdges
variable {E} (D : E.ParentEdges)

/-- In a tree with injectively named edges, it is enough to compare the
earlier endpoints: their full finite paths are then determined. -/
theorem completion_missing_congr_endpoints (D : E.ParentEdges) (P Q : E.PathFamily)
    (A C : Fin (E.width 0) → Prop) (x : Fin (E.width 0))
    (hxA : ¬ A x) (hxC : ¬ C x) (h : Nat)
    (hE : ∀ k, Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x =>
      E.target k p.1 p.2))
    (hactive : ∀ a, a < x → (A a ↔ C a))
    (hend : ∀ a, A a → a < x → P.node a h = Q.node a h) :
    ∀ k ≤ h, E.walk (P.induced A) x k = E.walk (Q.induced C) x k := by
  apply E.completion_missing_congr_earlier P Q A C x hxA hxC h
  intro k hk
  have he : (fun a => A a ∧ a < x) = (fun a => C a ∧ a < x) := by
    funext a
    apply propext
    constructor
    · intro ha; exact ⟨(hactive a ha.2).1 ha.1, ha.2⟩
    · intro ha; exact ⟨(hactive a ha.2).2 ha.1, ha.2⟩
  rw [← he]
  exact D.induced_eq_of_endpoints P Q (fun a => A a ∧ a < x) h hE
    (by intro a ha; exact hend a ha.1 ha.2) k hk

/-- An actual endpoint at distance `h` over a given source node. -/
abbrev GapChild (h : Nat) (x : Fin (E.width 0)) :=
  {z : Fin (E.width h) // D.root h z = x}

def gapEndpoint {h : Nat} (f : Prescription (D.GapChild h)) :
    Fin (E.width 0) → Option (Fin (E.width h)) :=
  fun a => (f a).map Subtype.val

def gapActive {h : Nat} (f : Prescription (D.GapChild h)) : Fin (E.width 0) → Prop :=
  fun a => f a ≠ none

noncomputable def gapPaths {h : Nat} (f : Prescription (D.GapChild h)) : E.PathFamily :=
  D.endpointPaths h (D.gapEndpoint f)

theorem gapPaths_agree {h : Nat} (f : Prescription (D.GapChild h))
    (a : Fin (E.width 0)) (z : D.GapChild h a) (hz : f a = some z) :
    (D.gapPaths f).node a h = z.1 := by
  apply D.endpointPaths_spec h (D.gapEndpoint f) a z.1
  · simp [gapEndpoint, hz]
  · exact z.2

/-- Endpoints over an earlier source precede endpoints over a later source. -/
theorem gapChild_order {h : Nat} {x y : Fin (E.width 0)} (hxy : x < y)
    (a : D.GapChild h x) (b : D.GapChild h y) : a.1 < b.1 := by
  let f : Prescription (D.GapChild h) := (Prescription.empty.insert x a).insert y b
  have hfx : f x = some a := by
    have hne : y ≠ x := by omega
    simp [f, Prescription.insert_ne _ _ _ _ hne]
  have hfy : f y = some b := by simp [f]
  have hord := (D.gapPaths f).node_order hxy h
  rw [D.gapPaths_agree f x a hfx, D.gapPaths_agree f y b hfy] at hord
  exact hord

def gapBoring {h : Nat} (f : Prescription (D.GapChild h)) : Prop :=
  (D.gapPaths f).Boring (D.gapActive f) h

theorem gapBoring_iff_paths {h : Nat} (f : Prescription (D.GapChild h)) (P : E.PathFamily)
    (hE : ∀ k, Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x =>
      E.target k p.1 p.2))
    (hp : ∀ a z, f a = some z → P.node a h = z.1) :
    D.gapBoring f ↔ P.Boring (D.gapActive f) h := by
  apply D.boring_iff_of_endpoints (D.gapPaths f) P (D.gapActive f) h hE
  intro a ha
  cases he : f a with
  | none => exact False.elim (ha he)
  | some z => exact (D.gapPaths_agree f a z he).trans (hp a z he).symm

noncomputable def gapSafe {h : Nat} (f : Prescription (D.GapChild h))
    (x : Fin (E.width 0)) : D.GapChild h x :=
  ⟨E.walk ((D.gapPaths f).induced (D.gapActive f)) x h,
    D.root_node (E.completedPaths ((D.gapPaths f).induced (D.gapActive f))) x h⟩

/-- At a missing source the completed endpoint depends only on the original
earlier endpoints, including for prefix-dependent safe choices. -/
theorem gapSafe_before {h : Nat} (f : Prescription (D.GapChild h))
    (x : Fin (E.width 0)) (hx : f x = none)
    (hE : ∀ k, Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x =>
      E.target k p.1 p.2)) : D.gapSafe f x = D.gapSafe (f.before x) x := by
  apply Subtype.ext
  apply D.completion_missing_congr_endpoints (D.gapPaths f) (D.gapPaths (f.before x))
    (D.gapActive f) (D.gapActive (f.before x)) x
  · intro ha; exact ha hx
  · simp [gapActive, Prescription.before, Prescription.restrict]
  · exact hE
  · intro a ha
    simp [gapActive, Prescription.before, Prescription.restrict, ha]
  · intro a ha hax
    cases he : f a with
    | none => exact False.elim (ha he)
    | some z =>
        have hf : f.before x a = some z := by simp [Prescription.before, Prescription.restrict, hax, he]
        exact (D.gapPaths_agree f a z he).trans (D.gapPaths_agree (f.before x) a z hf).symm
  · exact Nat.le_refl h

theorem gapBoring_empty (h : Nat) : D.gapBoring (Prescription.empty : Prescription (D.GapChild h)) := by
  classical
  intro k hk
  have he : (D.gapPaths (Prescription.empty : Prescription (D.GapChild h))).induced
      (D.gapActive (Prescription.empty : Prescription (D.GapChild h))) k = Prescription.empty := by
    funext y
    simp [LevelEvolution.PathFamily.induced, gapActive, Prescription.empty]
  rw [he]
  exact (E.safety k).boring_empty

theorem gapBoring_restrict {h : Nat} (f : Prescription (D.GapChild h))
    (keep : Fin (E.width 0) → Bool) (hf : D.gapBoring f)
    (hE : ∀ k, Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x =>
      E.target k p.1 p.2)) : D.gapBoring (f.restrict keep) := by
  classical
  let g := f.restrict keep
  let P := D.gapPaths f
  have hsub : ∀ a, D.gapActive g a → D.gapActive f a := by
    intro a ha
    by_cases hk : keep a = true
    · simpa [g, gapActive, Prescription.restrict, hk] using ha
    · simp [g, gapActive, Prescription.restrict, hk] at ha
  have hp : ∀ a z, g a = some z → P.node a h = z.1 := by
    intro a z hz
    by_cases hk : keep a = true
    · have he : f a = some z := by simpa [g, Prescription.restrict, hk] using hz
      exact D.gapPaths_agree f a z he
    · simp [g, Prescription.restrict, hk] at hz
  apply (D.gapBoring_iff_paths g P hE hp).2
  exact P.boring_restrict (D.gapActive f) (D.gapActive g) h hf hsub

/-- Insert the path determined by the earlier prescription and preserve the
whole boring map, including choices originally prescribed to its right. -/
theorem gapBoring_insert_safe {h : Nat} (f : Prescription (D.GapChild h))
    (x : Fin (E.width 0)) (hx : f x = none) (hf : D.gapBoring f)
    (hE : ∀ k, Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x =>
      E.target k p.1 p.2)) :
    D.gapBoring (f.insert x (D.gapSafe (f.before x) x)) := by
  classical
  let P := D.gapPaths f
  let R := E.completedPaths (P.induced (D.gapActive f))
  let g := f.insert x (D.gapSafe (f.before x) x)
  have hp : ∀ a z, g a = some z → R.node a h = z.1 := by
    intro a z hz
    by_cases he : x = a
    · subst a
      have hsame : D.gapSafe (f.before x) x = z := by simpa [g] using hz
      subst z
      change (D.gapSafe f x).1 = (D.gapSafe (f.before x) x).1
      exact congrArg Subtype.val (D.gapSafe_before f x hx hE)
    · have hfa : f a = some z := by simpa [g, Prescription.insert_ne _ _ _ _ he] using hz
      have ha : D.gapActive f a := by simp [gapActive, hfa]
      exact (P.completion_agrees (D.gapActive f) a ha h h (Nat.le_refl h)).trans (D.gapPaths_agree f a z hfa)
  have hsub : ∀ a, D.gapActive g a → D.gapActive f a ∨ a = x := by
    intro a ha
    by_cases he : x = a
    · exact Or.inr he.symm
    · left
      simpa [g, gapActive, Prescription.insert_ne _ _ _ _ he] using ha
  apply (D.gapBoring_iff_paths g R hE hp).2
  exact R.boring_restrict (fun a => D.gapActive f a ∨ a = x) (D.gapActive g) h
    (P.adjoin_boring (D.gapActive f) x h hf) hsub

/-- The boring long maps form an ordered-safety system on all descendant
endpoints at the chosen later level. -/
noncomputable def gapOrderedSafety (h : Nat)
    (hE : ∀ k, Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x =>
      E.target k p.1 p.2)) : OrderedSafety (D.GapChild h) where
  boring := D.gapBoring
  nonempty := ⟨Prescription.empty, D.gapBoring_empty h⟩
  hereditary := by intro f hf keep; exact D.gapBoring_restrict f keep hf hE
  safe := fun x a => D.gapSafe a x
  safety := by intro f hf x hx; exact D.gapBoring_insert_safe f x hx hf hE

@[simp] theorem gapOrderedSafety_boring {h : Nat}
    (hE : ∀ k, Function.Injective (fun p : Σ x : Fin (E.width k), E.child k x =>
      E.target k p.1 p.2)) (f : Prescription (D.GapChild h)) :
    (D.gapOrderedSafety h hE).boring f ↔ D.gapBoring f := Iff.rfl

end ParentEdges
end LevelEvolution
end BoringMilliken
