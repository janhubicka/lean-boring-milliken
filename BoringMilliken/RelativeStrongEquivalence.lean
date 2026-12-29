import BoringMilliken.StrongBoundaryReflection
import BoringMilliken.RelativeStrongApproximation

/-! # Exact relative boring strong approximation space

Boring realizations in the induced ordered forest are precisely the
ambient boring realizations contained in the given strong product.
For finite approximations, containment of the finite carrier suffices.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken Milliken.GeneralTree LevelEvolution
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (W : O.BoringStrongPoint B)
local notation "A" => O.selectedStrongOrdered B W.val.coordinate W.val.levels W.val.synchronized W.val.levels_strictMono
local notation "D" => O.selectedStrongBoringSystem B W.val.coordinate W.val.levels W.val.synchronized W.val.levels_strictMono

/-- Boringness is both preserved and reflected under geometric
composition in the actual induced ordered forest. -/
theorem composeVector_boring_iff
    (Q : StrongVectorSubtree (T.selectedStrongForest W.val.coordinate)) :
    O.BoringStrongProduct B (composeVector W.val Q).coordinate (composeVector W.val Q).levels
      (composeVector W.val Q).synchronized (composeVector W.val Q).levels_strictMono ↔
    (A).BoringStrongProduct D Q.coordinate Q.levels Q.synchronized Q.levels_strictMono := by
  constructor
  · intro h
    constructor
    · exact composeVector_root_boring_reflect W.val O B Q W.property h
    · intro n
      exact O.composeStrong_boundary_boring_reflect B W.val.coordinate W.val.levels
        W.val.synchronized W.val.levels_strictMono Q.coordinate Q.levels Q.synchronized
        Q.levels_strictMono n (h.boundary_boring n)
  · exact O.composeVector_boring B W.val Q W.property

/-- Composition is injective on the actual infinite strong points. -/
theorem composeBoringPoint_injective : Function.Injective (O.composeBoringPoint B W) := by
  intro Q R h
  apply Subtype.ext
  apply StrongVectorSubtree.ext_coordinate
  intro i
  apply StrongSubtree.ext_carrier
  have he := congrArg (fun U : O.BoringStrongPoint B => (U.val.coordinate i).carrier) h
  change StrongComposition.value (W.val.coordinate i) '' (Q.val.coordinate i).carrier =
      StrongComposition.value (W.val.coordinate i) '' (R.val.coordinate i).carrier at he
  exact Set.image_injective.mpr (StrongComposition.value_injective (W.val.coordinate i)) he

/-- Every ambient boring strong point contained in the containing forest
has an actual boring preimage under composition. -/
theorem composeBoringPoint_surjective_of_refines (U : O.BoringStrongPoint B)
    (hU : U.val.Refines W.val) :
    ∃ Q : (A).BoringStrongPoint D, O.composeBoringPoint B W Q = U := by
  obtain ⟨Q,hQ⟩ := exists_composeVector_eq W.val U.val hU
  have hbor : O.BoringStrongProduct B (composeVector W.val Q).coordinate
      (composeVector W.val Q).levels (composeVector W.val Q).synchronized
      (composeVector W.val Q).levels_strictMono := by rw [hQ]; exact U.property
  refine ⟨⟨Q,(O.composeVector_boring_iff B W Q).1 hbor⟩,Subtype.ext hQ⟩

theorem composeBoringPoint_range_iff (U : O.BoringStrongPoint B) :
    U ∈ Set.range (O.composeBoringPoint B W) ↔ U.val.Refines W.val := by
  constructor
  · rintro ⟨Q,rfl⟩
    exact composeVector_subset W.val Q.val
  · exact O.composeBoringPoint_surjective_of_refines B W U

/-- The finite carrier alone suffices: a finite ambient boring
approximation contained in W has a boring infinite realization inside W.
The original witness need not have been contained in W. -/
theorem boringApprox_exists_relative_realizer (n : Nat) (a : O.BoringStrongApprox B n)
    (hsub : ∀ i, a.val.carriers i ⊆ (W.val.coordinate i).carrier) :
    ∃ U : O.BoringStrongPoint B, U.val.Refines W.val ∧ U.approx n = a := by
  let hd := W.val.dimension_pos
  obtain ⟨f,hf⟩ := O.strongProjectionPoint_surjective B hd W
  obtain ⟨V,hV⟩ := a.property
  have hcarrier (i : Fin d) : (V.val.coordinate i).initialPart n ⊆ (f.projection i).carrier := by
    have H := hsub i
    rw [← hV] at H
    rw [← hf] at H
    exact H
  obtain ⟨b,⟨m,hm⟩,hb⟩ := f.finiteRelativeProjection_surjective V.val.coordinate
    V.val.levels V.val.synchronized V.val.levels_strictMono V.property n hd hcarrier
  obtain ⟨g,hg,hgb⟩ := FiniteScheme.exists_relativeExtension hm
  let U := O.strongProjectionPoint B hd g
  refine ⟨U,?_,?_⟩
  · rw [← hf]
    exact FullScheme.projection_mono hg
  · apply Subtype.ext
    apply FiniteVectorApprox.ext_carriers
    intro i
    change (g.projection i).initialPart n = a.val.carriers i
    rw [← FiniteScheme.projectionCarrier_approx g n i,hgb,hb i]
    exact congrArg (fun x : FiniteVectorApprox T n => x.carriers i) hV

/-- Exact range of actual finite boring approximations, including height
zero: the only additional condition is ambient carrier containment. -/
theorem composeBoringApprox_range_iff (n : Nat) (a : O.BoringStrongApprox B n) :
    a ∈ Set.range (O.composeBoringApprox B W n) ↔
      ∀ i, a.val.carriers i ⊆ (W.val.coordinate i).carrier := by
  constructor
  · rintro ⟨b,rfl⟩ i
    rw [O.composeBoringApprox_carrier B W]
    rintro _ ⟨x,_,rfl⟩
    exact StrongComposition.value_mem (W.val.coordinate i) x
  · intro hsub
    obtain ⟨U,hU,ha⟩ := O.boringApprox_exists_relative_realizer B W n a hsub
    obtain ⟨Q,hQ⟩ := O.composeBoringPoint_surjective_of_refines B W U hU
    refine ⟨Q.approx n,?_⟩
    rw [O.composeBoringApprox_commutes B W,hQ,ha]

/-- Canonical equivalence of the induced finite approximation space and
the ambient boring approximations contained in the given strong forest. -/
noncomputable def composeBoringApproxEquivContained (n : Nat) :
    (A).BoringStrongApprox D n ≃
      {a : O.BoringStrongApprox B n // ∀ i, a.val.carriers i ⊆ (W.val.coordinate i).carrier} :=
  (O.composeBoringApproxEquivRange B W n).trans
    (Equiv.subtypeEquivRight (O.composeBoringApprox_range_iff B W n))

/-- The analogous equivalence for actual infinite points. -/
noncomputable def composeBoringPointEquivContained :
    (A).BoringStrongPoint D ≃ {U : O.BoringStrongPoint B // U.val.Refines W.val} :=
  (Equiv.ofInjective _ (O.composeBoringPoint_injective B W)).trans
    (Equiv.subtypeEquivRight (O.composeBoringPoint_range_iff B W))

end OrderedForest
end BoringMilliken
