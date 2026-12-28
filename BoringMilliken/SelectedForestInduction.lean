import BoringMilliken.SelectedForestSafety
import BoringMilliken.RelabelDefaultStability
import BoringMilliken.DimensionInduction
import BoringMilliken.DenseImpliesStrong

/-! # Applying lower-dimensional density inside a selected strong product

The selected strong evolution is now identified with an actual ordered
forest after child relabelling. This lets the lower-dimensional product dense
theorem be applied there without an extra conditioned-density assumption.
Constructing a strong product with default-stable colours remains separate.
-/
namespace BoringMilliken
namespace OrderedForest
open Milliken.GeneralTree
open LevelEvolution

variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (a : Fin (O.width 0))
  (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b)

include hfirst in
/-- The conditional one-level conclusion for arbitrary root-tuple colours
on an actual forest. -/
theorem root_oneLevel_of_dense_and_defaultStable {κ : Type u} [Fintype κ]
    (hd : ProductDenseStatement d κ)
    (colour : (n : Nat) → (O.toLevelEvolution B).BoringRootTuple n → κ)
    (hstable : (O.toLevelEvolution B).DefaultStableColour a colour) :
    ∃ (m : Nat) (base : (O.toLevelEvolution B).BoringRootTuple m) (c : κ),
      RootTuple.HasHomogeneous (O.toLevelEvolution B) (O.parentEdges B) m base colour 1 c := by
  let E := O.toLevelEvolution B
  let cp : (n : Nat) → O.BoringProductTuple B n → κ :=
    fun n v => colour n (O.boringProductRootEquiv B n v)
  have he : O.productColourToRoots B cp = colour := by
    funext n x
    change colour n (O.boringProductRootEquiv B n ((O.boringProductRootEquiv B n).symm x)) = _
    rw [Equiv.apply_symm_apply]
  have hclaim := O.branchSliceClaim_of_productDense B a hfirst hd cp
  rw [he] at hclaim
  obtain ⟨base, c, hc⟩ := hclaim
  exact ⟨base.1, base.2, c,
    E.branchSlice_hasHomogeneous_one (O.parentEdges B) a colour hstable base c hc⟩

end OrderedForest
namespace OrderedForest
open Milliken.GeneralTree
open LevelEvolution
variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, StrongSubtree (T i)) (levels : Nat → Nat)
  (hs : ∀ i, (S i).levels = levels) (hlevels : StrictMono levels)

/-- Given a default-stable boring strong product, the lower-dimensional dense
product theorem yields an ambient one-level homogeneous endpoint map. -/
theorem strongProduct_oneLevel_of_dense_and_defaultStable {κ : Type u} [Fintype κ]
    (hS : O.BoringStrongProduct B S levels hs hlevels)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (a : Fin ((O.strongEvolution B S levels hs hlevels).width 0))
    (hfirst : ∀ b, b ≠ a → a < b)
    (hstable : (O.strongEvolution B S levels hs hlevels).DefaultStableColour a
      (O.strongSelectedRootColour B S levels hs hlevels hS.ambient_root_boring hS.boundary_boring
        (O.productColourToRoots B colour)))
    (hd : ProductDenseStatement d κ) :
    ∃ (m : Nat) (base : O.BoringProductTuple B m) (c : κ),
      O.ProductEndpointHasHomogeneous B m base colour 1 c := by
  let E := O.strongEvolution B S levels hs hlevels
  let P := O.strongEvolutionParentEdges B S levels hs hlevels
  let R := O.selectedStrongOrdered B S levels hs hlevels
  let BR := O.selectedStrongBoringSystem B S levels hs hlevels
  let child := fun n i => R.Child n i
  let e := fun n i => O.selectedForestChildEquiv B S levels hs hlevels n i
  let F := E.relabel child e
  let χ := O.strongSelectedRootColour B S levels hs hlevels hS.ambient_root_boring hS.boundary_boring
    (O.productColourToRoots B colour)
  let χF := RootTuple.relabelColour E child e χ
  have hstableF : F.DefaultStableColour a χF :=
    (E.defaultStableColour_relabel_iff child e a χ).2 hstable
  have hEF : R.toLevelEvolution BR = F := O.selectedStrongEvolution_eq_relabel B S levels hs hlevels
  let χR : (n : Nat) → (R.toLevelEvolution BR).BoringRootTuple n → κ := hEF.symm ▸ χF
  have hstableR : (R.toLevelEvolution BR).DefaultStableColour a χR :=
    (defaultStableColour_transport_back hEF a a HEq.rfl χF).1 hstableF
  obtain ⟨m, baseR, c, hwR⟩ := R.root_oneLevel_of_dense_and_defaultStable BR a hfirst hd χR hstableR
  have hexR : ∃ (m : Nat) (base : (R.toLevelEvolution BR).BoringRootTuple m) (c : κ),
      RootTuple.HasHomogeneous (R.toLevelEvolution BR) (R.parentEdges BR) m base χR 1 c :=
    ⟨m, baseR, c, hwR⟩
  obtain ⟨m, baseF, c, hwF⟩ :=
    (exists_oneLevelHomogeneous_transport hEF (R.parentEdges BR) χF).1 hexR
  let hEF' : R.toLevelEvolution BR = E.relabel child e := hEF
  let PF : (E.relabel child e).ParentEdges := hEF' ▸ R.parentEdges BR
  let baseE := (RootTuple.relabelEquiv E child e m).symm baseF
  have hb : RootTuple.relabelEquiv E child e m baseE = baseF :=
    (RootTuple.relabelEquiv E child e m).apply_symm_apply baseF
  have hwF' : RootTuple.HasHomogeneous F PF m
      (RootTuple.relabelEquiv E child e m baseE) χF 1 c := by
    rw [hb]
    exact hwF
  have hwE : RootTuple.HasHomogeneous E P m baseE χ 1 c :=
    (RootTuple.relabel_hasHomogeneous_iff_anyDecoder E child e P PF
      (O.strongEvolution_target_child_injective B S levels hs hlevels) m baseE χ 1 c).1 hwF'
  let ambientBase := O.strongBoringRootTupleToAmbient B S levels hs hlevels
    hS.ambient_root_boring hS.boundary_boring m baseE
  let productBase := (O.boringProductRootEquiv B (levels m)).symm ambientBase
  refine ⟨levels m, productBase, c, ?_⟩
  exact O.strongEvolution_transfer_of_boringProduct B S levels hs hlevels hS colour m baseE c hwE

end OrderedForest
end BoringMilliken

namespace BoringMilliken
open Milliken.GeneralTree
open LevelEvolution

/-- The outstanding stabilization assertion in positive dimension: every
colouring admits a boring strong product on which the first coordinate's
default extensions preserve colours of all boring tuples. -/
def ProductDefaultStabilizationStatement (d : Nat) (κ : Type u) : Prop :=
  ∀ (T : Forest (d + 1)) (O : OrderedForest T) (B : O.BoringSystem)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ),
    ∃ (levels : Nat → Nat) (hlevels : StrictMono levels)
      (S : ∀ i, StrongSubtree (T i)) (hs : ∀ i, (S i).levels = levels)
      (hS : O.BoringStrongProduct B S levels hs hlevels)
      (a : Fin ((O.strongEvolution B S levels hs hlevels).width 0)),
      (∀ b, b ≠ a → a < b) ∧
      (O.strongEvolution B S levels hs hlevels).DefaultStableColour a
        (O.strongSelectedRootColour B S levels hs hlevels hS.ambient_root_boring hS.boundary_boring
          (O.productColourToRoots B colour))

/-- The dimension induction reduces to lower-dimensional density and the
explicit stabilization assertion. No stabilization theorem is assumed
implicitly or introduced as an axiom. -/
theorem productSomewhereDense_succ_of_dense_and_stabilization {d : Nat} {κ : Type u} [Fintype κ]
    (hd : ProductDenseStatement d κ) (hs : ProductDefaultStabilizationStatement d κ) :
    ProductSomewhereDenseStatement (d + 1) κ := by
  intro T O B colour
  obtain ⟨levels, hlevels, S, hSlevels, hS, a, hfirst, hstable⟩ := hs T O B colour
  obtain ⟨m, base, c, hw⟩ := O.strongProduct_oneLevel_of_dense_and_defaultStable B S levels
    hSlevels hlevels hS colour a hfirst hstable hd
  exact ⟨m, base, 1, c, by omega, hw⟩

/-- With the already established SD-to-DS and DS-to-strong transfers, the
same conditional induction gives a monochromatic strong product. -/
theorem productStrong_succ_of_dense_and_stabilization {d : Nat} {κ : Type u} [Fintype κ]
    (hd : ProductDenseStatement d κ) (hs : ProductDefaultStabilizationStatement d κ) :
    ProductStrongStatement (d + 1) κ :=
  productSomewhereDense_implies_strong (productSomewhereDense_succ_of_dense_and_stabilization hd hs)


/-- The manuscript's SD-to-DS implication makes the induction usable from
the somewhere-dense statement in the preceding dimension. -/
theorem productSomewhereDense_succ_of_somewhereDense_and_stabilization
    {d : Nat} {κ : Type u} [Fintype κ]
    (hd : ProductSomewhereDenseStatement d κ) (hs : ProductDefaultStabilizationStatement d κ) :
    ProductSomewhereDenseStatement (d + 1) κ :=
  productSomewhereDense_succ_of_dense_and_stabilization (productSomewhereDense_implies_dense hd) hs

/-- The sole remaining induction premise, stated uniformly in the positive
dimensions, yields every positive-dimensional strong-product conclusion. -/
theorem productStrong_positive_of_all_stabilizations {κ : Type u} [Fintype κ]
    (hs : ∀ d, ProductDefaultStabilizationStatement d κ) :
    ∀ d, ProductStrongStatement (d + 1) κ := by
  have hsd : ∀ d, ProductSomewhereDenseStatement (d + 1) κ := by
    intro d
    induction d with
    | zero => exact productSomewhereDense_one
    | succ d ih =>
        exact productSomewhereDense_succ_of_somewhereDense_and_stabilization ih (hs (d + 1))
  intro d
  exact productSomewhereDense_implies_strong (hsd d)

end BoringMilliken
