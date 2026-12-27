import BoringMilliken.OrderedSafety
import Mathlib.Logic.Equiv.Defs

/-! # Transporting ordered safety across child equivalences

Each node may have its own equivalence between two child types. Relabel every
partial prescription through these equivalences while keeping the order of
the source nodes unchanged. Heredity and ordered safety transport without
assuming independence of the choices at different nodes.
-/

namespace BoringMilliken
namespace Prescription

variable {n : Nat} {C : Fin n → Type u} {D : Fin n → Type v}

/-- Apply a node-dependent relabelling to each prescribed child. -/
def mapChildren (g : ∀ i, C i → D i) (f : Prescription C) : Prescription D :=
  fun i => (f i).map (g i)

@[simp] theorem mapChildren_empty (g : ∀ i, C i → D i) :
    mapChildren g Prescription.empty = Prescription.empty := rfl

@[simp] theorem mapChildren_restrict (g : ∀ i, C i → D i) (f : Prescription C)
    (keep : Fin n → Bool) :
    mapChildren g (f.restrict keep) = (mapChildren g f).restrict keep := by
  funext i
  cases h : keep i <;> simp [mapChildren, restrict, h]

@[simp] theorem mapChildren_before (g : ∀ i, C i → D i) (f : Prescription C) (i : Fin n) :
    mapChildren g (f.before i) = (mapChildren g f).before i := by
  exact mapChildren_restrict g f _

@[simp] theorem mapChildren_insert (g : ∀ i, C i → D i) (f : Prescription C)
    (i : Fin n) (v : C i) : mapChildren g (f.insert i v) = (mapChildren g f).insert i (g i v) := by
  funext j
  by_cases h : i = j
  · subst j; simp [mapChildren]
  · simp [mapChildren, insert_ne _ _ _ _ h]

end Prescription

namespace OrderedSafety

variable {n : Nat} {C : Fin n → Type u} {D : Fin n → Type v}

/-- Move an ordered-safety system across arbitrary dependent child
equivalences, retaining the original order of the source nodes. -/
def transport (B : OrderedSafety C) (e : ∀ i, C i ≃ D i) : OrderedSafety D where
  boring := fun f => B.boring (Prescription.mapChildren (fun i => (e i).symm) f)
  nonempty := by
    refine ⟨Prescription.empty, ?_⟩
    simpa using B.boring_empty
  hereditary := by
    intro f hf keep
    rw [Prescription.mapChildren_restrict]
    exact B.hereditary _ hf keep
  safe := fun x a => e x (B.safe x (Prescription.mapChildren (fun i => (e i).symm) a))
  safety := by
    intro f hf x hx
    have h := B.safety (Prescription.mapChildren (fun i => (e i).symm) f) hf x (by
      simp [Prescription.mapChildren, hx])
    simpa only [Prescription.mapChildren_insert, Prescription.mapChildren_before,
      Equiv.symm_apply_apply] using h

theorem transport_boring (B : OrderedSafety C) (e : ∀ i, C i ≃ D i) (f : Prescription D) :
    (B.transport e).boring f ↔ B.boring (Prescription.mapChildren (fun i => (e i).symm) f) := Iff.rfl

end OrderedSafety
end BoringMilliken
