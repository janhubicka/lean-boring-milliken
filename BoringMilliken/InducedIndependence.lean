import BoringMilliken.OrderedIndependentDensity
import BoringMilliken.SelectedForestSafety
import BoringMilliken.AllLevelConeModel

/-! # Independence is preserved by induced ordered systems -/
namespace BoringMilliken
namespace OrderedSafety
variable {n m : ℕ} {C : Fin n → Type u} {D : Fin n → Type v}

/-- Independence transports through dependent child relabellings. -/
theorem independent_transport (B : OrderedSafety C) (hI : B.Independent)
    (e : ∀ i, C i ≃ D i) : (B.transport e).Independent := by
  intro f
  simp only [transport_boring, Prescription.mapChildren_restrict]
  exact hI _

/-- Independence passes to an arbitrary ordered sublevel. -/
theorem independent_select (B : OrderedSafety C) (hI : B.Independent)
    (e : OrderedSublevel m n) : (B.select e).Independent := by
  intro f
  constructor
  · intro h i
    exact (B.select e).hereditary _ h _
  · intro h
    apply (select_boring B e f).2
    apply (hI _).2
    intro x
    by_cases hx : ∃ i, e.index i = x
    · obtain ⟨i,rfl⟩ := hx
      have he : (f.restrict (fun j => decide (j = i))).liftSublevel e =
          (f.liftSublevel e).restrict (fun j => decide (j = e.index i)) := by
        funext z
        by_cases hz : ∃ j, e.index j = z
        · obtain ⟨j,rfl⟩ := hz
          simp [Prescription.restrict, e.injective.eq_iff]
        · have hz' := not_exists.mp hz
          simp [Prescription.restrict, Prescription.liftSublevel_unselected _ _ _ hz']
      rw [← he]
      exact (select_boring B e _).1 (h i)
    · have he : (f.liftSublevel e).restrict (fun j => decide (j = x)) = Prescription.empty := by
        funext z
        by_cases hz : z = x
        · subst z
          simp [Prescription.restrict, Prescription.liftSublevel_unselected _ _ _ (not_exists.mp hx),
            Prescription.empty]
        · simp [Prescription.restrict, hz, Prescription.empty]
      rw [he]
      exact B.boring_empty

end OrderedSafety
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- The selected strong forest's actual induced safety is independent. -/
theorem selectedStrongBoringSystem_independent (hI : ∀ k, (B k).Independent)
    (S : ∀ i, StrongSubtree (T i)) (levels : ℕ → ℕ)
    (hs : ∀ i, (S i).levels = levels) (hl : StrictMono levels) (n : ℕ) :
    (O.selectedStrongBoringSystem B S levels hs hl n).Independent := by
  apply OrderedSafety.independent_transport
  change ((B (levels n)).select (O.selectedSublevel S levels n)).Independent
  exact OrderedSafety.independent_select _ (hI _) _

/-- The actual all-level cone forest inherits independence. -/
theorem allLevelConeModel_independent (hI : ∀ k, (B k).Independent)
    (s n : ℕ) : ((O.allLevelConeModel B s).boringSystem n).Independent := by
  apply OrderedSafety.independent_transport
  rw [O.fullTailSelection_safety B s n]
  exact hI _

end OrderedForest
end BoringMilliken
