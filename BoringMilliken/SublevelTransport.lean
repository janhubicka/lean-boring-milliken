import BoringMilliken.SublevelComposition
import BoringMilliken.SafetyTransport

/-! # Ordered selection and relabelling commute

Selecting an ordered sublevel and changing its child labels commute.
Together with associativity of selection and transport this identifies
the safety structure induced by nested retained levels, once the actual
geometric node and child equivalences have been identified.
-/
namespace BoringMilliken

namespace OrderedSafety
variable {k m n : Nat} {C : Fin n → Type u} {D : Fin n → Type v}

private theorem map_lift (e : OrderedSublevel m n) (g : ∀ i, C i → D i)
    (f : Prescription (fun i => C (e.index i))) :
    Prescription.mapChildren g (f.liftSublevel e) =
      (Prescription.mapChildren (fun i => g (e.index i)) f).liftSublevel e := by
  funext x
  by_cases hx : ∃ i, e.index i = x
  · obtain ⟨i, rfl⟩ := hx
    change (f.liftSublevel e (e.index i)).map (g (e.index i)) = _
    rw [Prescription.liftSublevel_selected, Prescription.liftSublevel_selected]
    rfl
  · have hnx : ∀ i, e.index i ≠ x := not_exists.mp hx
    change (f.liftSublevel e x).map (g x) = _
    rw [Prescription.liftSublevel_unselected e f x hnx,
      Prescription.liftSublevel_unselected e _ x hnx]
    rfl

private theorem eq_of_boring_and_safe {l : Nat} {H : Fin l → Type v}
    (A B : OrderedSafety H) (hbor : A.boring = B.boring) (hsafe : A.safe = B.safe) : A = B := by
  cases A
  cases B
  cases hbor
  cases hsafe
  rfl

/-- Selecting nodes after transporting their child labels gives exactly
the same safety system as transporting the restricted system. -/
theorem select_transport (B : OrderedSafety C) (φ : ∀ i, C i ≃ D i)
    (e : OrderedSublevel m n) :
    (B.transport φ).select e = (B.select e).transport (fun i => φ (e.index i)) := by
  apply eq_of_boring_and_safe
  · funext f
    apply propext
    rw [select_boring, transport_boring, transport_boring, select_boring, map_lift]
  · funext i f
    rw [select_safe]
    change φ (e.index i) (B.safe (e.index i)
        (Prescription.mapChildren (fun j => (φ j).symm) (f.liftSublevel e))) =
      φ (e.index i) ((B.select e).safe i
        (Prescription.mapChildren (fun j => (φ (e.index j)).symm) f))
    rw [select_safe, map_lift]

/-- Iterated transport is transport through the composite equivalence,
including the choice operation on arbitrary input prescriptions. -/
theorem transport_trans {H : Fin n → Type w} (B : OrderedSafety C)
    (φ : ∀ i, C i ≃ D i) (ψ : ∀ i, D i ≃ H i) :
    (B.transport φ).transport ψ = B.transport (fun i => (φ i).trans (ψ i)) := by
  have he (f : Prescription H) :
      Prescription.mapChildren (fun i => (φ i).symm)
        (Prescription.mapChildren (fun i => (ψ i).symm) f) =
      Prescription.mapChildren (fun i => ((φ i).trans (ψ i)).symm) f := by
    funext j
    cases h : f j <;> simp [Prescription.mapChildren, h]
  apply eq_of_boring_and_safe
  · funext f
    exact congrArg B.boring (he f)
  · funext i f
    exact congrArg (fun x => ψ i (φ i (B.safe i x))) (he f)

/-- A pair of successive ordered selections with their dependent child
relabellings is exactly one composite selection and composite relabelling.
No admissibility, independence or uniform branching hypothesis is needed. -/
theorem select_transport_select_transport
    {E : Fin m → Type v} {H : Fin k → Type w} (B : OrderedSafety C)
    (e : OrderedSublevel m n) (a : OrderedSublevel k m)
    (φ : ∀ i, C (e.index i) ≃ E i) (ψ : ∀ i, E (a.index i) ≃ H i) :
    (((B.select e).transport φ).select a).transport ψ =
      (B.select (e.compose a)).transport (fun i => (φ (a.index i)).trans (ψ i)) := by
  rw [select_transport, select_compose, transport_trans]

end OrderedSafety
end BoringMilliken
