import BoringMilliken.StrongHomogeneousTransfer

namespace BoringMilliken.ProductTransferExample
open LevelEvolution

def oddLevels (n : Nat) : Nat := 2 * n + 1

theorem oddLevels_strict : StrictMono oddLevels := by
  intro m n h
  change 2 * m + 1 < 2 * n + 1
  omega

/-- In two coordinates, a selected homogeneous witness above selected
level one transfers to the ambient source level four. The boring system is
arbitrary, so the coordinates need not be independent. -/
example (T : Forest 2) (O : OrderedForest T) (B : O.BoringSystem)
    (S : ∀ i, Milliken.GeneralTree.StrongSubtree (T i))
    (hs : ∀ i, (S i).levels = oddLevels)
    (hS : O.BoringStrongProduct B S oddLevels hs oddLevels_strict)
    {κ : Type u} (colour : (n : Nat) → O.BoringProductTuple B n → κ)
    (base : (O.strongEvolution B S oddLevels hs oddLevels_strict).BoringRootTuple 1)
    (c : κ)
    (hw : RootTuple.HasHomogeneous (O.strongEvolution B S oddLevels hs oddLevels_strict)
      (O.strongEvolutionParentEdges B S oddLevels hs oddLevels_strict) 1 base
      (O.strongSelectedRootColour B S oddLevels hs oddLevels_strict
        hS.ambient_root_boring hS.boundary_boring (O.productColourToRoots B colour)) 1 c) :
    let b := O.strongBoringRootTupleToAmbient B S oddLevels hs oddLevels_strict
      hS.ambient_root_boring hS.boundary_boring 1 base
    O.ProductEndpointHasHomogeneous B 3 ((O.boringProductRootEquiv B 3).symm b) colour 1 c := by
  exact O.strongEvolution_transfer_of_boringProduct B S oddLevels hs oddLevels_strict hS colour 1 base c hw

end BoringMilliken.ProductTransferExample
