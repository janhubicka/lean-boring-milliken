import BoringMilliken.OneDimensionalBase
import BoringMilliken.ProductHomogeneousRestriction

/-! # One-dimensional finite construction on actual forest products -/

namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {T : Forest 1} (O : OrderedForest T) (B : O.BoringSystem)

theorem singleton_width_zero : O.width 0 = 1 := by
  have h := Fintype.card_congr O.rootIndexEquiv
  simpa using h

/-- If the default successor preserves the colour of every boring product,
the one-dimensional somewhere-dense conclusion holds for actual endpoint
maps. Constructing a default-stable strong subtree remains separate. -/
theorem oneDimensional_product_somewhereDense_of_defaultStep {κ : Type u} [Fintype κ]
    (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (hstep : ∀ n (v : O.BoringProductTuple B n),
      colour (n + 1) (O.boringProductImage B n 1 v
        ((O.toLevelEvolution B).tail n).defaultPathFamily
        (((O.toLevelEvolution B).tail n).defaultPathFamily_boring (fun _ => True) 1)) = colour n v) :
    ∃ (m : Nat) (base : O.BoringProductTuple B m) (c : κ),
      O.ProductEndpointHasHomogeneous B m base colour 1 c := by
  let E := O.toLevelEvolution B
  let χ := O.productColourToRoots B colour
  have hrootstep : ∀ n (x : E.BoringRootTuple n),
      χ (n + 1) (RootTuple.defaultImage E (h := 1) x) = χ n x := by
    intro n x
    let v := (O.boringProductRootEquiv B n).symm x
    have hv : O.boringProductRootEquiv B n v = x := (O.boringProductRootEquiv B n).apply_symm_apply x
    have hc := hstep n v
    change colour (n + 1) ((O.boringProductRootEquiv B (n + 1)).symm
      (RootTuple.image E (O.boringProductRootEquiv B n v) (E.tail n).defaultPathFamily
        ((E.tail n).defaultPathFamily_boring (fun _ => True) 1))) = colour n v at hc
    rw [hv] at hc
    exact hc
  obtain ⟨m, x, c, hx⟩ := E.one_dimensional_somewhereDense_of_defaultStep
    (O.parentEdges B) O.singleton_width_zero χ hrootstep
  let v := (O.boringProductRootEquiv B m).symm x
  have hv : O.boringProductRootEquiv B m v = x := (O.boringProductRootEquiv B m).apply_symm_apply x
  refine ⟨m, v, c, (O.productEndpointHasHomogeneous_iff_root B m v colour 1 c).2 ?_⟩
  apply (O.endpointHasHomogeneous_iff B m _ χ 1 c).2
  rw [hv]
  exact hx

end OrderedForest
end BoringMilliken
