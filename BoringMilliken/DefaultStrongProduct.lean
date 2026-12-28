import BoringMilliken.SelectedForestPaths

/-! # Default strong products on prescribed synchronized levels -/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (levels : Nat → Nat) (hlevels : StrictMono levels)

/-- The product obtained by following the original default paths from all
ambient roots to the first selected level. -/
noncomputable def defaultStrongProductRoot : O.BoringProductTuple B (levels 0) := by
  let G := O.toLevelEvolution B
  let Q := G.defaultPathFamily
  let x : G.BoringRootTuple (levels 0) :=
    ⟨fun a => Q.node a (levels 0), Q, (fun _ => rfl), G.defaultPathFamily_boring (fun _ => True) (levels 0)⟩
  exact (O.boringProductRootEquiv B (levels 0)).symm x

/-- At every selected boundary, use all the original ambient default paths. -/
noncomputable def defaultStrongProductPaths (n : Nat) :
    ((O.toLevelEvolution B).tail (levels n + 1)).PathFamily :=
  ((O.toLevelEvolution B).tail (levels n + 1)).defaultPathFamily

/-- The default strong product on the selected levels. -/
noncomputable def defaultStrongProduct : ∀ i, Milliken.GeneralTree.StrongSubtree (T i) :=
  O.selectedForestPaths B levels hlevels (O.defaultStrongProductRoot B levels)
    (O.defaultStrongProductPaths B levels)

theorem defaultStrongProduct_levels : ∀ i, (O.defaultStrongProduct B levels hlevels i).levels = levels :=
  O.selectedForestPaths_levels B levels hlevels (O.defaultStrongProductRoot B levels)
    (O.defaultStrongProductPaths B levels)

/-- Its root product follows the ambient default paths from all original
roots, jointly and simultaneously. -/
theorem defaultStrongProduct_root_path
    (a : Fin ((O.toLevelEvolution B).width 0)) :
    (O.boringProductRootEquiv B (levels 0) (O.defaultStrongProductRoot B levels)).1 a =
      (O.toLevelEvolution B).defaultPathFamily.node a (levels 0) := by
  change ((O.boringProductRootEquiv B (levels 0))
    ((O.boringProductRootEquiv B (levels 0)).symm _)).1 a = _
  rw [Equiv.apply_symm_apply]

/-- Each selected-boundary endpoint is the original ambient default
continuation of that boundary node. -/
theorem defaultStrongProduct_boundary_default (n : Nat)
    (a : Fin (O.width (levels n + 1)))
    (z : Fin (O.width ((levels n + 1) + strongGap levels n)))
    (hz : (O.strongBoundaryMap B (O.defaultStrongProduct B levels hlevels) levels
      (O.defaultStrongProduct_levels B levels hlevels) n (strongGap levels n)
      (strongGap_eq levels hlevels n)).endpoint a = some z) :
    ((O.toLevelEvolution B).tail (levels n + 1)).defaultPath a (strongGap levels n) = z :=
  O.selectedForestPaths_boundary_endpoint B levels hlevels (O.defaultStrongProductRoot B levels)
    (O.defaultStrongProductPaths B levels) n a z hz

/-- Default strong products are boring in every finite dimension. -/
theorem defaultStrongProduct_boring :
    O.BoringStrongProduct B (O.defaultStrongProduct B levels hlevels) levels
      (O.defaultStrongProduct_levels B levels hlevels) hlevels := by
  apply O.selectedForestPaths_boring B levels hlevels (O.defaultStrongProductRoot B levels)
    (O.defaultStrongProductPaths B levels)
  intro n
  exact ((O.toLevelEvolution B).tail (levels n + 1)).defaultPathFamily_boring
    (fun _ => True) (strongGap levels n)

end OrderedForest
end BoringMilliken
