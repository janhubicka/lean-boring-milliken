import BoringMilliken.Conditioning

/-! # A coupled ordered-safe system

The binary example in the density discussion: at most one right-going
choice is allowed on the level.  It satisfies ordered safety but does not
satisfy independence, already on two nodes.
-/

namespace BoringMilliken.Examples

open Prescription

/-- Boolean labels, with `true` interpreted as going right. -/
def AtMostOneRight {n : Nat} (f : Prescription (fun _ : Fin n => Bool)) : Prop :=
  ∀ x y, f x = some true → f y = some true → x = y

def oneRight (n : Nat) : OrderedSafety (fun _ : Fin n => Bool) where
  boring := AtMostOneRight
  nonempty := ⟨Prescription.empty, by intro x y hx; simp [Prescription.empty] at hx⟩
  hereditary := by
    intro f hf keep x y hx hy
    apply hf x y
    · cases h : keep x <;> simp [Prescription.restrict, h] at hx ⊢
      exact hx
    · cases h : keep y <;> simp [Prescription.restrict, h] at hy ⊢
      exact hy
  safe := fun _ _ => false
  safety := by
    intro f hf x hx y z hy hz
    have hny : x ≠ y := by
      intro h; subst y; simp at hy
    have hnz : x ≠ z := by
      intro h; subst z; simp at hz
    rw [Prescription.insert_ne _ _ _ _ hny] at hy
    rw [Prescription.insert_ne _ _ _ _ hnz] at hz
    exact hf y z hy hz

/-- The two-right obstruction holds on every level, with no cardinality
assumption other than having two distinct prescribed coordinates. -/
theorem no_two_rights {n : Nat} (f : Prescription (fun _ : Fin n => Bool))
    (hf : (oneRight n).boring f) {x y : Fin n} (h : x ≠ y)
    (hx : f x = some true) (hy : f y = some true) : False := h (hf x y hx hy)

/-- In particular, singletons alone do not characterize boringness. -/
theorem oneRight_not_independent : ¬ (oneRight 2).Independent := by
  intro hi
  let f : Prescription (fun _ : Fin 2 => Bool) := fun _ => some true
  have hsing : ∀ x, (oneRight 2).boring (f.restrict (fun y => decide (y = x))) := by
    intro x y z hy hz
    have hy' : y = x := by simpa [f, Prescription.restrict] using hy
    have hz' : z = x := by simpa [f, Prescription.restrict] using hz
    exact hy'.trans hz'.symm
  have hf := (hi f).2 hsing
  exact no_two_rights f hf (x := 0) (y := 1) (by decide) rfl rfl

end BoringMilliken.Examples
