import BoringMilliken.Conditioning

/-! # Completion over a fixed prescription

A fixed prescription can encode one step of a branch in the lexicographically
first tree. The free coordinates can be any set of remaining nodes. A single
right-to-left completion fills them jointly, using only the original earlier
fixed and free assignments. This does not yet construct the branch or prove
its compatibility across infinitely many levels.
-/

namespace BoringMilliken
namespace Prescription

variable {n : Nat} {Child : Fin n → Type u}

/-- The nonempty coordinates of the left prescription are preserved by any
extension of the overlay. -/
theorem overlay_eq_of_extends (q f g : Prescription Child)
    (hg : g.Extends (q.overlay f)) : q.overlay g = g := by
  funext x
  cases hq : q x with
  | none => simp [overlay, hq]
  | some v =>
    have h : g x = some v := hg x v (by simp [overlay, hq])
    simp [overlay, hq, h]

end Prescription

namespace OrderedSafety

variable {n : Nat} {Child : Fin n → Type u} (B : OrderedSafety Child)

/-- Complete free coordinates while preserving a fixed compatible partial
prescription. The selected child at a new free coordinate is determined by the
original fixed and free assignments strictly before it. -/
theorem conditioned_complete (q f : Prescription Child) (keep : Fin n → Bool)
    (hbor : B.boring (q.overlay f))
    (hfree : ∀ x, keep x = true → q x = none)
    (hsupported : ∀ x v, f x = some v → keep x = true) :
    ∃ g : Prescription Child,
      B.boring (q.overlay g) ∧ g.Extends f ∧
      (∀ x, keep x = true → ∃ v, g x = some v) ∧
      (∀ x, keep x = false → g x = none) ∧
      (∀ x, keep x = true → f x = none →
        g x = some (B.safe x ((q.before x).overlay (f.before x)))) := by
  let r := B.complete (q.overlay f)
  let g := r.restrict keep
  have hre : r.Extends (q.overlay f) := B.complete_extends _
  have he : q.overlay r = r := q.overlay_eq_of_extends f r hre
  have hborR : B.boring (q.overlay r) := by
    rw [he]
    exact B.complete_boring _ hbor
  refine ⟨g, B.conditioned_restrict q r hborR keep, ?_, ?_, ?_, ?_⟩
  · intro x v hx
    have hk := hsupported x v hx
    have hqx := hfree x hk
    have hr : r x = some v := hre x v (by simp [hqx, hx])
    simpa [g, Prescription.restrict, hk] using hr
  · intro x hx
    obtain ⟨v, hv⟩ := B.complete_full (q.overlay f) x
    exact ⟨v, by simpa [g, r, Prescription.restrict, hx] using hv⟩
  · intro x hx
    simp [g, Prescription.restrict, hx]
  · intro x hk hf
    have hqx := hfree x hk
    have hempty : q.overlay f x = none := by simp [hqx, hf]
    have hv := B.complete_missing (q.overlay f) x hempty
    rw [Prescription.overlay_before] at hv
    simpa [g, r, Prescription.restrict, hk] using hv

end OrderedSafety
end BoringMilliken
