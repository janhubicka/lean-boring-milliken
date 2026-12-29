import BoringMilliken.SchemePigeonhole
import BoringMilliken.StrongApproximationProjection
import RamseySpace.Baire
import RamseySpace.Standard

/-! # Finite-colour Milliken theorems from the abstract Ramsey proof

Colour classes of a finite approximation have the abstract Baire
property. Use the existing abstract combinatorial proof (which needs
no topology dependencies) and finite successive refinement. Then
transfer to strong products along the checked exact projection.
-/
namespace BoringMilliken
open RamseySpace

/-- Abstract Baire property of a cylinder determined by one finite
approximation, using only A.1. -/
theorem cylinder_isAbstractBaire (S : ApproximationSystem) (n : Nat)
    (V : Set (S.Approx n)) :
    IsAbstractBaire {X : S.Point | S.approx n X ∈ V} := by
  intro m a Y hne
  obtain ⟨X,hX⟩ := hne
  let k := max m n
  let b := S.approx k X
  refine ⟨k,b,X,⟨Nat.le_max_left m n,X,hX.2,rfl⟩,hX.1,
    ⟨X,S.le_refl X,rfl⟩,?_⟩
  have he (Z : S.Point) (hZ : Z ∈ S.neighborhood b X) :
      S.approx n Z = S.approx n X := by
    by_cases h : n=k
    · have hZ' : S.approx k Z = S.approx k X := hZ.2
      rw [← h] at hZ'
      exact hZ'
    · exact S.coherent hZ.2 n (lt_of_le_of_ne (Nat.le_max_right m n) h)
  by_cases hx : S.approx n X ∈ V
  · left
    intro Z hZ
    change S.approx n Z ∈ V
    rwa [he Z hZ]
  · right
    apply Set.disjoint_left.mpr
    intro Z hZ hV
    exact hx ((he Z hZ) ▸ hV)

/-- Finite-colour Ramsey theorem for any approximation system
satisfying the abstract axioms and fusion completeness. -/
theorem finiteColourApproximation {S : ApproximationSystem}
    (R : AbstractRamseySpace S) (C : FusionComplete S)
    {κ : Type u} [Fintype κ] (n : Nat) (χ : S.Approx n → κ) (B : S.Point) :
    ∃ G, S.le G B ∧ ∃ c : κ, ∀ X, S.le X G → χ (S.approx n X) = c := by
  classical
  have hRamsey (c : κ) : IsRamseyOnBasicNeighborhoods
      {X : S.Point | χ (S.approx n X) = c} :=
    (isRamsey_iff_onBasicNeighborhoods R _).mp
      (IsAbstractBaire.isRamsey R C (cylinder_isAbstractBaire S n {a | χ a = c}))
  have aux (t : Finset κ) (B : S.Point) :
      ∃ G, S.le G B ∧
        ((∃ c : κ, ∀ X, S.le X G → χ (S.approx n X) = c) ∨
          ∀ X, S.le X G → χ (S.approx n X) ∉ t) := by
    induction t using Finset.induction_on generalizing B with
    | empty => exact ⟨B,S.le_refl B,Or.inr (by simp)⟩
    | @insert c t hc ih =>
      obtain ⟨Y,hY,hYχ⟩ := ih B
      rcases hYχ with hconst | havoid
      · exact ⟨Y,hY,Or.inl hconst⟩
      · obtain ⟨Z,hZ,hZχ⟩ := hRamsey c S.empty Y
          ⟨Y,S.le_refl Y,S.approx_zero Y⟩
        refine ⟨Z,S.le_trans hZ.1 hY,?_⟩
        rcases hZχ with hmono | hdis
        · exact Or.inl ⟨c,fun X hX => hmono ⟨hX,S.approx_zero X⟩⟩
        · right
          intro X hX hχ
          rcases Finset.mem_insert.mp hχ with he | ht
          · exact Set.disjoint_left.mp hdis (show X ∈ S.neighborhood S.empty Z from
                ⟨hX,S.approx_zero X⟩) he
          · exact havoid X (S.le_trans hX hZ.1) ht
  obtain ⟨G,hG,hχ⟩ := aux Finset.univ B
  rcases hχ with hconst | havoid
  · exact ⟨G,hG,hconst⟩
  · exact False.elim (havoid G (S.le_refl G) (Finset.mem_univ _))

namespace OrderedForest
open Milliken.GeneralTree
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)

/-- Milliken's theorem for full boring extension schemes in positive
dimension. Every finite subscheme of the refinement has the same
colour, without needing a topological import. -/
theorem schemeMilliken (hd : 0<d) {κ : Type u} [Fintype κ] (n : Nat)
    (χ : O.FiniteScheme B n → κ) (f : O.FullScheme B) :
    ∃ g : O.FullScheme B, g.RangeSubscheme f ∧ ∃ c : κ,
      ∀ a : O.FiniteScheme B n, (∃ m, a.RangeSubscheme (g.approx m)) → χ a = c := by
  obtain ⟨g,hg,c,hχ⟩ := finiteColourApproximation
    (O.schemeAbstractRamseySpace B hd) (O.schemeFusionComplete B) n χ f
  refine ⟨g,hg,c,?_⟩
  rintro a ⟨m,ha⟩
  obtain ⟨X,hX,hXa⟩ := FiniteScheme.exists_relativeExtension ha
  have h := hχ X hX
  change χ (X.approx n) = c at h
  rwa [hXa] at h

/-- The literal local-colouring formulation: the colour is defined only
on the finite subschemes of the given containing scheme. -/
theorem schemeMilliken_relative (hd : 0<d) {κ : Type u} [Fintype κ] (n : Nat)
    (f : O.FullScheme B)
    (χ : {a : O.FiniteScheme B n // ∃ m, a.RangeSubscheme (f.approx m)} → κ) :
    ∃ g : O.FullScheme B, g.RangeSubscheme f ∧ ∃ c : κ,
      ∀ a : {a : O.FiniteScheme B n // ∃ m, a.RangeSubscheme (f.approx m)},
        (∃ m, a.val.RangeSubscheme (g.approx m)) → χ a = c := by
  classical
  let χ' (a : O.FiniteScheme B n) : κ :=
    if h : ∃ m, a.RangeSubscheme (f.approx m) then χ ⟨a,h⟩
    else χ ⟨f.approx n,⟨n,FiniteScheme.rangeSubscheme_refl _⟩⟩
  obtain ⟨g,hg,c,hχ⟩ := O.schemeMilliken B hd n χ' f
  refine ⟨g,hg,c,?_⟩
  intro a ha
  have he := hχ a.val ha
  change (if h : ∃ m, a.val.RangeSubscheme (f.approx m) then χ ⟨a.val,h⟩ else _) = c at he
  rw [dite_eq_left a.property] at he
  exact he

/-- The synchronized boring strong-product finite-colour theorem,
for the realized finite approximation type of the Milliken library. -/
theorem strongMilliken (hd : 0<d) {κ : Type u} [Fintype κ] (n : Nat)
    (χ : O.BoringStrongApprox B n → κ) (S : O.BoringStrongPoint B) :
    ∃ U : O.BoringStrongPoint B, U.val.Refines S.val ∧ ∃ c : κ,
      ∀ V : O.BoringStrongPoint B, V.val.Refines U.val → χ (V.approx n) = c := by
  obtain ⟨f,hf⟩ := O.strongProjectionPoint_surjective B hd S
  obtain ⟨g,hg,c,hχ⟩ := O.schemeMilliken B hd n
    (fun a => χ (O.strongProjectionApprox B hd a)) f
  refine ⟨O.strongProjectionPoint B hd g,?_,c,?_⟩
  · rw [← hf]
    exact FullScheme.projection_mono hg
  · intro V hV
    obtain ⟨X,hX,hXL,hXV⟩ := g.relativeProjection_surjective V.val.coordinate
      V.val.levels V.val.synchronized V.val.levels_strictMono V.property hV hd
    have hVP : O.strongProjectionPoint B hd X = V := by
      apply Subtype.ext
      apply StrongVectorSubtree.ext_coordinate
      intro i
      exact congrFun hXV i
    have h := hχ (X.approx n) ((FullScheme.prefix_rangeSubscheme_iff.mp hX) n)
    rw [O.strongProjection_commutes B hd n X,hVP] at h
    exact h

/-- Milliken for every realized finite boring product contained in the
refinement, not only those already supplied with a relative infinite
continuation. -/
theorem strongMilliken_finite (hd : 0<d) {κ : Type u} [Fintype κ] (n : Nat)
    (χ : O.BoringStrongApprox B n → κ) (S : O.BoringStrongPoint B) :
    ∃ U : O.BoringStrongPoint B, U.val.Refines S.val ∧ ∃ c : κ,
      ∀ a : O.BoringStrongApprox B n,
        (∀ i, a.val.carriers i ⊆ (U.val.coordinate i).carrier) → χ a = c := by
  obtain ⟨f,hf⟩ := O.strongProjectionPoint_surjective B hd S
  obtain ⟨g,hg,c,hχ⟩ := O.schemeMilliken B hd n
    (fun a => χ (O.strongProjectionApprox B hd a)) f
  refine ⟨O.strongProjectionPoint B hd g,?_,c,?_⟩
  · rw [← hf]
    exact FullScheme.projection_mono hg
  · intro a ha
    obtain ⟨V,hV⟩ := a.property
    have hsub : ∀ i, (V.val.coordinate i).initialPart n ⊆ (g.projection i).carrier := by
      intro i
      have he := congrArg (fun b : FiniteVectorApprox T n => b.carriers i) hV
      change (V.val.coordinate i).initialPart n = a.val.carriers i at he
      rw [he]
      exact ha i
    obtain ⟨b,hb,hbV⟩ := g.finiteRelativeProjection_surjective V.val.coordinate
      V.val.levels V.val.synchronized V.val.levels_strictMono V.property n hd hsub
    have he : O.strongProjectionApprox B hd b = a := by
      apply Subtype.ext
      apply FiniteVectorApprox.ext_carriers
      intro i
      exact (hbV i).trans (congrArg (fun q : FiniteVectorApprox T n => q.carriers i) hV)
    have h := hχ b hb
    rwa [he] at h

/-- Global Milliken for boring strong products, by starting with the
projection of the empty scheme extended by identity maps. -/
theorem strongMilliken_global (hd : 0<d) {κ : Type u} [Fintype κ] (n : Nat)
    (χ : O.BoringStrongApprox B n → κ) :
    ∃ U : O.BoringStrongPoint B, ∃ c : κ,
      ∀ a : O.BoringStrongApprox B n,
        (∀ i, a.val.carriers i ⊆ (U.val.coordinate i).carrier) → χ a = c := by
  obtain ⟨U,_,c,hU⟩ := O.strongMilliken_finite B hd n χ
    (O.strongProjectionPoint B hd (FiniteScheme.empty.extend : O.FullScheme B))
  exact ⟨U,c,hU⟩

end OrderedForest
end BoringMilliken
