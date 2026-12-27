import BoringMilliken.OrderedSafety

/-! # Restriction and conditioning of ordered safety

The fixed prescriptions in the branch-conditioning argument are merged with
prescriptions on the free nodes.  The augmented rule below sees only the
combined prefix, exactly as in Claim `branches` of the manuscript.
-/

namespace BoringMilliken
namespace Prescription

variable {n : Nat} {Child : Fin n → Type u}

/-- Left-biased union of two prescriptions. -/
def overlay (q f : Prescription Child) : Prescription Child :=
  fun x => (q x).or (f x)

@[simp] theorem overlay_none {q f : Prescription Child} {x : Fin n}
    (hq : q x = none) : q.overlay f x = f x := by simp [overlay, hq]

@[simp] theorem overlay_some {q f : Prescription Child} {x : Fin n} {v : Child x}
    (hq : q x = some v) : q.overlay f x = some v := by simp [overlay, hq]

theorem overlay_before (q f : Prescription Child) (x : Fin n) :
    (q.overlay f).before x = (q.before x).overlay (f.before x) := by
  funext y
  by_cases h : y < x <;> simp [before, restrict, overlay, h]

theorem overlay_insert (q f : Prescription Child) (x : Fin n) (v : Child x)
    (hq : q x = none) :
    q.overlay (f.insert x v) = (q.overlay f).insert x v := by
  funext y
  by_cases h : x = y
  · subst y; simp [hq]
  · simp [overlay, insert_ne _ _ _ _ h]

/-- Keeping a fixed assignment and restricting the free assignment is an
ordinary restriction of the overlay. -/
theorem overlay_restrict (q f : Prescription Child) (keep : Fin n → Bool) :
    q.overlay (f.restrict keep) =
      (q.overlay f).restrict (fun x => (q x).isSome || keep x) := by
  funext x
  cases hq : q x <;> cases hk : keep x <;> simp [overlay, restrict, hq, hk]

end Prescription

namespace OrderedSafety

variable {n : Nat} {Child : Fin n → Type u} (B : OrderedSafety Child)

/-- Heredity for the conditioned system.  No independence hypothesis. -/
theorem conditioned_restrict (q f : Prescription Child) (hf : B.boring (q.overlay f))
    (keep : Fin n → Bool) : B.boring (q.overlay (f.restrict keep)) := by
  rw [Prescription.overlay_restrict]
  exact B.hereditary _ hf _

/-- Ordered safety after fixing a prescription: the safe choice depends on
exactly the prefixes of the fixed and free prescriptions. In particular, if
all fixed coordinates precede `x`, the full fixed prescription is available.
This is the single-level kernel of branch conditioning, not its fusion step. -/
theorem conditioned_insert (q f : Prescription Child) (hf : B.boring (q.overlay f))
    (x : Fin n) (hq : q x = none) (hx : f x = none) :
    B.boring (q.overlay (f.insert x (B.safe x ((q.before x).overlay (f.before x))))) := by
  rw [Prescription.overlay_insert _ _ _ _ hq, ← Prescription.overlay_before]
  exact B.safety _ hf x (by simp [hq, hx])

/-- Independence means exactly that the allowed partial prescriptions are
identified by their singleton restrictions (including the empty case). -/
def Independent : Prop := ∀ f : Prescription Child,
  B.boring f ↔ ∀ x, B.boring (f.restrict (fun y => decide (y = x)))

/-- In an independent system, replacing a coordinate by any singleton-allowed
choice gives a boring prescription, provided all other choices were boring. -/
theorem independent_insert (hI : B.Independent) (f : Prescription Child)
    (hf : B.boring f) (x : Fin n) (v : Child x)
    (hv : B.boring (Prescription.empty.insert x v)) :
    B.boring (f.insert x v) := by
  apply (hI _).2
  intro y
  by_cases h : x = y
  · subst y
    have he : (f.insert x v).restrict (fun z => decide (z = x)) =
        Prescription.empty.insert x v := by
      funext z; by_cases hz : x = z
      · subst z; simp [Prescription.restrict]
      · have hz' : z ≠ x := Ne.symm hz
        simp [Prescription.restrict, Prescription.insert, hz, hz', Prescription.empty]
    rw [he]; exact hv
  · have he : (f.insert x v).restrict (fun z => decide (z = y)) =
        f.restrict (fun z => decide (z = y)) := by
      funext z; by_cases hz : z = y
      · subst z; simp [Prescription.restrict, Prescription.insert_ne _ _ _ _ h]
      · simp [Prescription.restrict, hz]
    rw [he]; exact (hI _).1 hf y

end OrderedSafety
end BoringMilliken
