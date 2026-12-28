import BoringMilliken.PrioritySlices
import BoringMilliken.BranchSliceForest
import BoringMilliken.StrongHomogeneousTransfer

/-! # The finite conclusion of the dimension induction

The manuscript first passes to a strong product with stable default colours.
Given stability and the branch claim on that product, the finite construction
and the transfer back to the original forest are now proved. The existence
of the stabilizing product, and instantiating the branch claim on its selected
evolution, are separate obligations.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest (d + 1)} (O : OrderedForest T) (B : O.BoringSystem)
  (a : Fin (O.width 0))
  (hfirst : ∀ b : Fin (O.width 0), b ≠ a → a < b)

include hfirst in
/-- On an actual ordered forest whose first coordinate already has stable
colours, the lower-dimensional dense product theorem supplies the full
one-level homogeneous endpoint map. -/
theorem product_oneLevel_of_dense_and_defaultStable {κ : Type u} [Fintype κ]
    (hd : ProductDenseStatement d κ)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hstable : (O.toLevelEvolution B).DefaultStableColour a (O.productColourToRoots B colour)) :
    ∃ (m : Nat) (base : O.BoringProductTuple B m) (c : κ),
      O.ProductEndpointHasHomogeneous B m base colour 1 c := by
  obtain ⟨rootBase, c, hc⟩ := O.branchSliceClaim_of_productDense B a hfirst hd colour
  have hw := (O.toLevelEvolution B).branchSlice_hasHomogeneous_one
    (O.parentEdges B) a (O.productColourToRoots B colour) hstable rootBase c hc
  let base := (O.boringProductRootEquiv B rootBase.1).symm rootBase.2
  have hbase : O.boringProductRootEquiv B rootBase.1 base = rootBase.2 :=
    (O.boringProductRootEquiv B rootBase.1).apply_symm_apply rootBase.2
  refine ⟨rootBase.1, base, c, (O.productEndpointHasHomogeneous_iff_root B rootBase.1 base colour 1 c).2 ?_⟩
  apply (O.endpointHasHomogeneous_iff B rootBase.1 _ _ 1 c).2
  rw [hbase]
  exact hw

end OrderedForest

namespace OrderedForest
open LevelEvolution
variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
  (levels : Nat → Nat) (hs : ∀ i, (S i).levels = levels)
  (hlevels : StrictMono levels)

/-- Given a boring strong product, stability and the branch claim on its
selected evolution imply an ambient homogeneous product endpoint map.
This does not assert either stability or the branch claim. -/
theorem strongProduct_oneLevel_of_branch_and_defaultStable {κ : Type u}
    (hS : O.BoringStrongProduct B S levels hs hlevels)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (a : Fin ((O.strongEvolution B S levels hs hlevels).width 0))
    (hstable : (O.strongEvolution B S levels hs hlevels).DefaultStableColour a
      (O.strongSelectedRootColour B S levels hs hlevels hS.ambient_root_boring hS.boundary_boring
        (O.productColourToRoots B colour)))
    (hbranch : (O.strongEvolution B S levels hs hlevels).BranchSliceClaim a
      (O.strongSelectedRootColour B S levels hs hlevels hS.ambient_root_boring hS.boundary_boring
        (O.productColourToRoots B colour))) :
    ∃ (m : Nat) (base : O.BoringProductTuple B m) (c : κ),
      O.ProductEndpointHasHomogeneous B m base colour 1 c := by
  let E := O.strongEvolution B S levels hs hlevels
  let χ := O.strongSelectedRootColour B S levels hs hlevels hS.ambient_root_boring hS.boundary_boring
    (O.productColourToRoots B colour)
  obtain ⟨base, c, hc⟩ := hbranch
  have hw := E.branchSlice_hasHomogeneous_one (O.strongEvolutionParentEdges B S levels hs hlevels)
    a χ hstable base c hc
  let ambientBase := O.strongBoringRootTupleToAmbient B S levels hs hlevels
    hS.ambient_root_boring hS.boundary_boring base.1 base.2
  let productBase := (O.boringProductRootEquiv B (levels base.1)).symm ambientBase
  refine ⟨levels base.1, productBase, c, ?_⟩
  exact O.strongEvolution_transfer_of_boringProduct B S levels hs hlevels hS colour base.1 base.2 c hw



/-- The selected-product conclusion with the branch claim reduced to dense
statements on its conditioned free evolutions. This isolates the remaining
interface needed to apply lower-dimensional product density there. -/
theorem strongProduct_oneLevel_of_conditionedDense_and_defaultStable {κ : Type u} [Fintype κ]
    (hS : O.BoringStrongProduct B S levels hs hlevels)
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (a : Fin ((O.strongEvolution B S levels hs hlevels).width 0))
    (hfirst : ∀ b, b ≠ a → a < b)
    (hstable : (O.strongEvolution B S levels hs hlevels).DefaultStableColour a
      (O.strongSelectedRootColour B S levels hs hlevels hS.ambient_root_boring hS.boundary_boring
        (O.productColourToRoots B colour)))
    (hfree : ∀ (branch : (O.strongEvolution B S levels hs hlevels).PathFamily)
      (hedges : ∀ k, ((O.strongEvolution B S levels hs hlevels).safety k).boring
        (Prescription.empty.insert (branch.node a k) (branch.child a k))),
      RootDenseStatement (((O.strongEvolutionParentEdges B S levels hs hlevels).branchConditioning
        branch a hedges).freeEvolution) κ) :
    ∃ (m : Nat) (base : O.BoringProductTuple B m) (c : κ),
      O.ProductEndpointHasHomogeneous B m base colour 1 c := by
  let E := O.strongEvolution B S levels hs hlevels
  let D := O.strongEvolutionParentEdges B S levels hs hlevels
  let χ := O.strongSelectedRootColour B S levels hs hlevels hS.ambient_root_boring hS.boundary_boring
    (O.productColourToRoots B colour)
  have hbranch : E.BranchSliceClaim a χ :=
    E.branchSliceClaim_of_conditionedDense D a hfirst
      (O.strongEvolution_target_child_injective B S levels hs hlevels) hfree χ
  exact O.strongProduct_oneLevel_of_branch_and_defaultStable B S levels hs hlevels hS colour a hstable hbranch

end OrderedForest
end BoringMilliken
