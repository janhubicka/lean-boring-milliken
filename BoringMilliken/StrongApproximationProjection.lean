import BoringMilliken.SchemeNeighborhoodLift

/-! # The boring strong-product approximation space

Reuse the synchronized vector strong-subtree and finite-vector
approximation types from the Milliken library, restricted to boring
points and their realized finite prefixes. The scheme projection
commutes with approximations, has exact nonempty basic images and
covers every nonempty target basic neighbourhood.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- The positive-dimensional synchronized boring products are exactly the
boring points of the existing vector strong-subtree space. -/
def BoringStrongPoint :=
  {S : StrongVectorSubtree T // O.BoringStrongProduct B S.coordinate S.levels
    S.synchronized S.levels_strictMono}

/-- A finite boring product represented by its realized finite prefix
in the existing synchronized finite-vector approximation type. -/
def BoringStrongApprox (n : Nat) :=
  {a : FiniteVectorApprox T n // ∃ S : O.BoringStrongPoint B, vectorApprox n S.val = a}

namespace BoringStrongPoint

variable {O B}

/-- Restriction to a finite prefix. -/
def approx (S : O.BoringStrongPoint B) (n : Nat) : O.BoringStrongApprox B n :=
  ⟨vectorApprox n S.val,⟨S,rfl⟩⟩

theorem approx_eq_iff {S U : O.BoringStrongPoint B} {n : Nat} :
    S.approx n = U.approx n ↔
      ∀ i, (S.val.coordinate i).initialPart n = (U.val.coordinate i).initialPart n := by
  constructor
  · intro h i
    exact congrArg (fun a : O.BoringStrongApprox B n => a.val.carriers i) h
  · intro h
    apply Subtype.ext
    apply FiniteVectorApprox.ext_carriers
    exact h

end BoringStrongPoint

/-- View the projection of a full scheme as a point of the boring
strong-product approximation space. -/
noncomputable def strongProjectionPoint (hd : 0<d) (f : O.FullScheme B) :
    O.BoringStrongPoint B :=
  ⟨⟨f.projection,f.levels,f.levels_strict,f.projection_levels,hd⟩,f.projection_boring⟩

/-- The finite projection is the induced finite boring product. -/
noncomputable def strongProjectionApprox (hd : 0<d) {n : Nat} (a : O.FiniteScheme B n) :
    O.BoringStrongApprox B n :=
  (O.strongProjectionPoint B hd a.extend).approx n

/-- A.1 of the boring strong-product space follows from the existing
vector approximation laws, by restricting to the realized boring points. -/
noncomputable def strongApproximationSystem (hd : 0<d) : RamseySpace.ApproximationSystem where
  Point := O.BoringStrongPoint B
  Approx := O.BoringStrongApprox B
  le S U := S.val.Refines U.val
  le_refl S := S.val.refines_refl
  le_trans h₁ h₂ := StrongVectorSubtree.refines_trans h₁ h₂
  approx n S := S.approx n
  approx_surjective n a := by
    obtain ⟨S,hS⟩ := a.property
    exact ⟨S,Subtype.ext hS⟩
  empty := O.strongProjectionApprox B hd FiniteScheme.empty
  approx_zero S := Subtype.ext (vectorApprox_zero_eq S.val _)
  separated h := by
    apply Subtype.ext
    apply vectorApprox_separated
    intro n
    exact congrArg Subtype.val (h n)
  coherent h m hm := Subtype.ext (vectorApprox_coherent
    (congrArg Subtype.val h) hm.le)

/-- Projection commutes with the finite restrictions. -/
theorem strongProjection_commutes (hd : 0<d) (n : Nat) (f : O.FullScheme B) :
    O.strongProjectionApprox B hd (f.approx n) =
      (O.strongApproximationSystem B hd).approx n (O.strongProjectionPoint B hd f) := by
  apply BoringStrongPoint.approx_eq_iff.mpr
  intro i
  exact FiniteScheme.projectionCarrier_approx f n i

/-- The projection of infinite schemes onto boring strong products is
surjective, by safe full-map completion. -/
theorem strongProjectionPoint_surjective (hd : 0<d) :
    Function.Surjective (O.strongProjectionPoint B hd) := by
  intro S
  obtain ⟨f,hL,hf⟩ := FullScheme.projection_surjective S.val.coordinate
    S.val.levels S.val.synchronized S.val.levels_strictMono S.property
  refine ⟨f,?_⟩
  apply Subtype.ext
  apply StrongVectorSubtree.ext_coordinate
  intro i
  exact congrFun hf i

/-- Exact image of every nonempty scheme basic neighbourhood. -/
theorem strongProjection_image_eq (hd : 0<d) {n : Nat}
    (a : O.FiniteScheme B n) (f : O.FullScheme B)
    (hne : ((O.schemeApproximationSystem B).neighborhood a f).Nonempty) :
    O.strongProjectionPoint B hd '' (O.schemeApproximationSystem B).neighborhood a f =
      (O.strongApproximationSystem B hd).neighborhood (O.strongProjectionApprox B hd a)
        (O.strongProjectionPoint B hd f) := by
  ext S
  constructor
  · rintro ⟨c,hc,rfl⟩
    refine ⟨FullScheme.projection_mono hc.1,?_⟩
    rw [← O.strongProjection_commutes B hd n c]
    exact congrArg (O.strongProjectionApprox B hd) hc.2
  · intro hS
    obtain ⟨X,hX⟩ := hne
    obtain ⟨m,hm⟩ := (O.schemeFinitization B).exists_hasDepth_of_mem_neighborhood hX
    have ha := (FiniteScheme.hasDepth_iff_cut.mp hm).1
    have hp : ∀ i, a.projectionCarrier i = (S.val.coordinate i).initialPart n := by
      intro i
      exact (congrArg (fun b : O.BoringStrongApprox B n => b.val.carriers i) hS.2).symm
    obtain ⟨c,hc,hca,hcS⟩ := f.relativeProjection_surjective_with_prefix a ha
      S.val.coordinate S.val.levels S.val.synchronized S.val.levels_strictMono
      S.property hd hS.1 hp
    refine ⟨c,⟨hc,hca⟩,?_⟩
    apply Subtype.ext
    apply StrongVectorSubtree.ext_coordinate
    intro i
    exact congrFun hcS i

/-- Every nonempty target basic neighbourhood is the image of a
nonempty scheme neighbourhood. -/
theorem strongProjection_cover (hd : 0<d) {n : Nat}
    (a : (O.strongApproximationSystem B hd).Approx n)
    (S : (O.strongApproximationSystem B hd).Point)
    (hne : ((O.strongApproximationSystem B hd).neighborhood a S).Nonempty) :
    ∃ (b : O.FiniteScheme B n) (f : O.FullScheme B),
      O.strongProjectionApprox B hd b = a ∧ O.strongProjectionPoint B hd f = S ∧
        ((O.schemeApproximationSystem B).neighborhood b f).Nonempty := by
  obtain ⟨f,hf⟩ := O.strongProjectionPoint_surjective B hd S
  obtain ⟨U,hU⟩ := hne
  have hsub : ∀ i, (U.val.coordinate i).carrier ⊆ (f.projection i).carrier := by
    intro i
    have H := hU.1 i
    change (U.val.coordinate i).carrier ⊆ (S.val.coordinate i).carrier at H
    rw [← hf] at H
    exact H
  obtain ⟨g,hg,hgL,hgU⟩ := f.relativeProjection_surjective U.val.coordinate
    U.val.levels U.val.synchronized U.val.levels_strictMono U.property hsub hd
  have hU' : O.strongProjectionPoint B hd g = U := by
    apply Subtype.ext
    apply StrongVectorSubtree.ext_coordinate
    intro i
    exact congrFun hgU i
  refine ⟨g.approx n,f,?_,hf,⟨g,hg,rfl⟩⟩
  rw [O.strongProjection_commutes B hd n g,hU']
  exact hU.2

end OrderedForest
end BoringMilliken
