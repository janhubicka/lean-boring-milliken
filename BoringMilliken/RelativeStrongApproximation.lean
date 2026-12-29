import BoringMilliken.StrongStepEquiv

/-! # Exact finite-carrier transport to the containing strong forest

An approximation in the induced ordered forest maps into the original
forest by the actual node-value injection, independently of the choice of
its infinite realizer. The image consists of actual boring approximations,
including their original finite-carrier containment relation.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution
variable {d : ℕ} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (W : O.BoringStrongPoint B)
local notation "A" => O.selectedStrongOrdered B W.val.coordinate W.val.levels W.val.synchronized W.val.levels_strictMono
local notation "D" => O.selectedStrongBoringSystem B W.val.coordinate W.val.levels W.val.synchronized W.val.levels_strictMono

/-- Composition as a point of the original boring strong space. -/
noncomputable def composeBoringPoint (Q : (A).BoringStrongPoint D) : O.BoringStrongPoint B :=
  ⟨composeVector W.val Q.val,O.composeVector_boring B W.val Q.val W.property Q.property⟩

/-- Compose a finite approximation using an arbitrary boring realization
inside the selected forest. -/
noncomputable def composeBoringApprox (n : ℕ) (a : (A).BoringStrongApprox D n) :
    O.BoringStrongApprox B n := (O.composeBoringPoint B W (Classical.choose a.property)).approx n

/-- The resulting finite carrier is exactly the image of the given
inner finite carrier. No realization data appear in this formula. -/
theorem composeBoringApprox_carrier (n : ℕ) (a : (A).BoringStrongApprox D n) (i : Fin d) :
    (O.composeBoringApprox B W n a).val.carriers i =
      StrongComposition.value (W.val.coordinate i) '' a.val.carriers i := by
  let Q := Classical.choose a.property
  have hQ : vectorApprox n Q.val = a.val := Classical.choose_spec a.property
  change ((composeVector W.val Q.val).coordinate i).initialPart n =
    StrongComposition.value (W.val.coordinate i) '' a.val.carriers i
  rw [composeVector_initialPart]
  exact congrArg (fun s => StrongComposition.value (W.val.coordinate i) '' s)
    (congrArg (fun x : FiniteVectorApprox (T.selectedStrongForest W.val.coordinate) n => x.carriers i) hQ)

theorem composeBoringApprox_injective (n : ℕ) :
    Function.Injective (O.composeBoringApprox B W n) := by
  intro a b he
  apply Subtype.ext
  apply FiniteVectorApprox.ext_carriers
  intro i
  have H := congrArg (fun x : O.BoringStrongApprox B n => x.val.carriers i) he
  rw [composeBoringApprox_carrier,composeBoringApprox_carrier] at H
  exact Set.image_injective.mpr (StrongComposition.value_injective (W.val.coordinate i)) H

/-- Composition of approximations commutes with the finite restriction
of any actual selected-forest boring point. -/
theorem composeBoringApprox_commutes (n : ℕ) (Q : (A).BoringStrongPoint D) :
    O.composeBoringApprox B W n (Q.approx n) = (O.composeBoringPoint B W Q).approx n := by
  apply Subtype.ext
  apply FiniteVectorApprox.ext_carriers
  intro i
  rw [composeBoringApprox_carrier]
  exact (composeVector_initialPart W.val Q.val n i).symm

/-- Containment of any two finite approximations, even of different
heights, is preserved and reflected in the original forest. -/
theorem composeBoringApprox_subset_iff (n m : ℕ)
    (a : (A).BoringStrongApprox D n) (b : (A).BoringStrongApprox D m) :
    (∀ i, (O.composeBoringApprox B W n a).val.carriers i ⊆
      (O.composeBoringApprox B W m b).val.carriers i) ↔
      (∀ i, a.val.carriers i ⊆ b.val.carriers i) := by
  constructor
  · intro h i x hx
    have H := h i
    rw [composeBoringApprox_carrier,composeBoringApprox_carrier] at H
    obtain ⟨y,hy,he⟩ := H ⟨x,hx,rfl⟩
    exact (StrongComposition.value_injective (W.val.coordinate i) he) ▸ hy
  · intro h i
    rw [composeBoringApprox_carrier,composeBoringApprox_carrier]
    exact Set.image_mono (h i)

/-- The original ambient carrier of a composed finite approximation is
contained in the composed infinite strong forest exactly when the
inner finite approximation is contained in the inner strong forest. -/
theorem composeBoringApprox_subcarrier_iff (n : ℕ)
    (a : (A).BoringStrongApprox D n) (Q : (A).BoringStrongPoint D) :
    (∀ i, (O.composeBoringApprox B W n a).val.carriers i ⊆
      ((O.composeBoringPoint B W Q).val.coordinate i).carrier) ↔
      (∀ i, a.val.carriers i ⊆ (Q.val.coordinate i).carrier) := by
  constructor
  · intro h i x hx
    have H := h i
    rw [composeBoringApprox_carrier] at H
    exact (composeVector_mem_iff W.val Q.val i x).1 (H ⟨x,hx,rfl⟩)
  · intro h i
    rw [composeBoringApprox_carrier]
    rintro _ ⟨x,hx,rfl⟩
    exact (composeVector_mem_iff W.val Q.val i x).2 (h i hx)

/-- The induced finite approximation space is canonically identified with
its image of actual finite original-forest approximations. -/
noncomputable def composeBoringApproxEquivRange (n : ℕ) :
    (A).BoringStrongApprox D n ≃ Set.range (O.composeBoringApprox B W n) :=
  Equiv.ofInjective _ (O.composeBoringApprox_injective B W n)

end OrderedForest
end BoringMilliken
