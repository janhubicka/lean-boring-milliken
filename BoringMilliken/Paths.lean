import BoringMilliken.OrderedSafety

/-! # Completion along finitely many levels

The ordered levels below represent exactly the data supplied by a
lexicographically enumerated forest, including the fact that immediate
successors of an earlier node precede those of a later node.  This file
proves preservation of prescribed paths and the left-path property of
completion; the adapter from `Milliken.AmbientTree` is a separate task.
-/

namespace BoringMilliken
namespace OrderedSafety

variable {n : Nat} {Child : Fin n → Type u} (B : OrderedSafety Child)

/-- The selected child at a coordinate of the full completion. -/
noncomputable def completedChild (f : Prescription Child) (x : Fin n) : Child x :=
  Classical.choose (B.complete_full f x)

theorem completedChild_spec (f : Prescription Child) (x : Fin n) :
    B.complete f x = some (B.completedChild f x) :=
  Classical.choose_spec (B.complete_full f x)

theorem completedChild_agrees (f : Prescription Child) (x : Fin n) (v : Child x)
    (hv : f x = some v) : B.completedChild f x = v := by
  have h := B.complete_extends f x v hv
  rw [B.completedChild_spec f x] at h
  exact Option.some.inj h

theorem completedChild_left (f : Prescription Child) (x : Fin n)
    (h : ∀ y, y ≤ x → f y = none) : B.completedChild f x = B.safe x Prescription.empty := by
  have h' := B.complete_left f x h
  rw [B.completedChild_spec f x] at h'
  exact Option.some.inj h'

end OrderedSafety

/-- An abstract lexicographically enumerated pruned forest, with a specific
boring system. The varying finite widths do not posit regular branching. -/
structure LevelEvolution where
  width : Nat → Nat
  child : (k : Nat) → Fin (width k) → Type u
  target : (k : Nat) → (x : Fin (width k)) → child k x → Fin (width (k + 1))
  target_order : ∀ k (x y : Fin (width k)), x < y →
    ∀ a b, target k x a < target k y b
  safety : ∀ k, OrderedSafety (child k)

namespace LevelEvolution

variable (E : LevelEvolution)

abbrev Maps := ∀ k, Prescription (E.child k)

/-- Complete each induced basic prescription separately. -/
def completeMaps (f : E.Maps) : E.Maps := fun k => (E.safety k).complete (f k)

theorem completeMaps_boring (f : E.Maps) (hf : ∀ k, (E.safety k).boring (f k)) :
    ∀ k, (E.safety k).boring (E.completeMaps f k) :=
  fun k => (E.safety k).complete_boring _ (hf k)

/-- One step of the completed extension map. -/
noncomputable def transition (f : E.Maps) (k : Nat) (x : Fin (E.width k)) :
    Fin (E.width (k + 1)) :=
  E.target k x ((E.safety k).completedChild (f k) x)

theorem transition_order (f : E.Maps) (k : Nat) {x y : Fin (E.width k)} (h : x < y) :
    E.transition f k x < E.transition f k y := E.target_order k x y h _ _

/-- The extension from level zero to every successive level, after
completion. Reindexing levels gives the same definition from any level. -/
noncomputable def walk (f : E.Maps) (x : Fin (E.width 0)) :
    (k : Nat) → Fin (E.width k)
  | 0 => x
  | k + 1 => E.transition f k (walk f x k)

@[simp] theorem walk_zero (f : E.Maps) (x : Fin (E.width 0)) : E.walk f x 0 = x := rfl

@[simp] theorem walk_succ (f : E.Maps) (x : Fin (E.width 0)) (k : Nat) :
    E.walk f x (k + 1) = E.transition f k (E.walk f x k) := rfl

theorem walk_order (f : E.Maps) {x y : Fin (E.width 0)} (h : x < y) (k : Nat) :
    E.walk f x k < E.walk f y k := by
  induction k with
  | zero => exact h
  | succ k ih => exact E.transition_order f k ih

/-- A path prescribed by the original partial basic maps. -/
def PrescribedPath (f : E.Maps) (h : Nat) (p : ∀ k, Fin (E.width k)) : Prop :=
  ∀ k < h, ∃ v, f k (p k) = some v ∧ E.target k (p k) v = p (k + 1)

/-- Composition of completed basic maps preserves every originally
prescribed path on a finite interval. No independence is assumed. -/
theorem walk_agrees (f : E.Maps) (h : Nat) (p : ∀ k, Fin (E.width k))
    (hp : E.PrescribedPath f h p) (k : Nat) (hk : k ≤ h) :
    E.walk f (p 0) k = p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨v, hv, ht⟩ := hp k (by omega)
    rw [E.walk_succ, ih (by omega), transition, (E.safety k).completedChild_agrees _ _ _ hv]
    exact ht

/-- A point initially strictly before the prescribed domain always takes
the distinguished left child. The assumed domain equality says that the
partial maps are induced from exactly the original prescribed paths;
it excludes unrelated prescriptions introduced later. -/
theorem walk_left_of_before_domain (f : E.Maps) (h : Nat)
    (active : Fin (E.width 0) → Prop)
    (p : (a : Fin (E.width 0)) → ∀ k, Fin (E.width k))
    (hstart : ∀ a, p a 0 = a)
    (hp : ∀ a, active a → E.PrescribedPath f h (p a))
    (hdom : ∀ k < h, ∀ y, f k y ≠ none ↔ ∃ a, active a ∧ p a k = y)
    (x : Fin (E.width 0)) (hx : ∀ a, active a → x < a) (k : Nat) (hk : k < h) :
    E.walk f x (k + 1) =
      E.target k (E.walk f x k) ((E.safety k).safe (E.walk f x k) Prescription.empty) := by
  rw [E.walk_succ, transition]
  rw [(E.safety k).completedChild_left]
  intro y hy
  by_cases hn : f k y = none
  · exact hn
  exfalso
  obtain ⟨a, ha, hay⟩ := (hdom k hk y).1 hn
  have hpa := E.walk_agrees f h (p a) (hp a ha) k (by omega)
  rw [hstart a] at hpa
  have hlt := E.walk_order f (hx a ha) k
  rw [hpa, hay] at hlt
  omega

end LevelEvolution
end BoringMilliken
