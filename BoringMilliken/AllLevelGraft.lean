import BoringMilliken.AllLevelPaths
import BoringMilliken.ProtectedPathGraft

/-! # Grafting an all-cone strong product onto the ambient prefix

Read the actual cone product's root and boundary maps as jointly boring
original-forest paths, then graft those paths above the protected level.
The resulting synchronized strong product is boring and fixes the finite
prefix. `AllLevelGraftExact` identifies its whole tail with the input product.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution
open Milliken.GeneralTree

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (n : Nat) (R : ∀ i, StrongSubtree (O.allLevelCones n i))
  (levels : Nat → Nat) (hr : ∀ i, (R i).levels = levels) (hl : StrictMono levels)
  (hR : (O.allLevelConeModel B n).ordered.BoringStrongProduct
    (O.allLevelConeModel B n).boringSystem R levels hr hl)

/-- The actual cone roots as one boring tuple on the all-cone forest. -/
noncomputable def allConeStrongRootTuple :
    ((O.allLevelConeModel B n).ordered.toLevelEvolution
      (O.allLevelConeModel B n).boringSystem).BoringRootTuple (levels 0) := by
  let A := O.allLevelConeModel B n
  let r : A.ordered.BoringProductTuple A.boringSystem (levels 0) :=
    ⟨strongRootProduct R levels hr,
      (A.ordered.product_boring_iff_endpoint A.boringSystem (strongRootProduct R levels hr)).2 hR.root_boring⟩
  exact A.ordered.boringProductRootEquiv A.boringSystem (levels 0) r

/-- The same root tuple in the original forest above level `n`. -/
noncomputable def allConeOriginalRootTuple :
    ((O.toLevelEvolution B).tail n).BoringRootTuple (levels 0) :=
  O.allLevelUnlabelRootTuple B n (levels 0) (O.allConeStrongRootTuple B n R levels hr hl hR)

/-- Complete an actual cone-product boundary on all its source nodes. -/
noncomputable def allConeFullBoundaryPaths (j : Nat) :
    (((O.allLevelConeModel B n).ordered.toLevelEvolution
      (O.allLevelConeModel B n).boringSystem).tail (levels j + 1)).PathFamily := by
  let A := O.allLevelConeModel B n
  let E := (A.ordered.toLevelEvolution A.boringSystem).tail (levels j + 1)
  let G := A.ordered.strongBoundaryMap A.boringSystem R levels hr j (strongGap levels j)
    (strongGap_eq levels hl j)
  exact (G.paths A.boringSystem).completeActive E G.active

include hR in
/-- Completed boundary paths are jointly boring on all sources. -/
theorem allConeFullBoundaryPaths_boring (j : Nat) :
    (O.allConeFullBoundaryPaths B n R levels hr hl j).Boring (fun _ => True) (strongGap levels j) := by
  let A := O.allLevelConeModel B n
  let E := (A.ordered.toLevelEvolution A.boringSystem).tail (levels j + 1)
  let G := A.ordered.strongBoundaryMap A.boringSystem R levels hr j (strongGap levels j)
    (strongGap_eq levels hl j)
  exact (G.paths A.boringSystem).completeActive_boring E G.active (strongGap levels j) (hR.boundary_boring j)

/-- Every chosen boundary endpoint survives the completion. -/
theorem allConeFullBoundaryPaths_endpoint (j : Nat)
    (a : Fin ((O.allLevelConeModel B n).ordered.width (levels j + 1)))
    (z : Fin ((O.allLevelConeModel B n).ordered.width ((levels j + 1) + strongGap levels j)))
    (hz : ((O.allLevelConeModel B n).ordered.strongBoundaryMap (O.allLevelConeModel B n).boringSystem
      R levels hr j (strongGap levels j) (strongGap_eq levels hl j)).endpoint a = some z) :
    (O.allConeFullBoundaryPaths B n R levels hr hl j).node a (strongGap levels j) = z := by
  let A := O.allLevelConeModel B n
  let E := (A.ordered.toLevelEvolution A.boringSystem).tail (levels j + 1)
  let G := A.ordered.strongBoundaryMap A.boringSystem R levels hr j (strongGap levels j)
    (strongGap_eq levels hl j)
  have ha : G.active a := by
    intro hn
    rw [hz] at hn
    cases hn
  exact ((G.paths A.boringSystem).completeActive_node E G.active a ha (strongGap levels j)
    (strongGap levels j) (le_refl _)).trans (G.paths_agree A.boringSystem a z hz)

/-- Read the completed boundary paths in the original ambient forest. -/
noncomputable def allConeOriginalBoundaryPaths (j : Nat) :
    ((O.toLevelEvolution B).tail (n + (levels j + 1))).PathFamily :=
  O.allLevelUnlabelPaths B n (levels j + 1) (O.allConeFullBoundaryPaths B n R levels hr hl j)

include hR in
theorem allConeOriginalBoundaryPaths_boring (j : Nat) :
    (O.allConeOriginalBoundaryPaths B n R levels hr hl j).Boring (fun _ => True) (strongGap levels j) :=
  O.allLevelUnlabelPaths_boring B n (levels j + 1) (O.allConeFullBoundaryPaths B n R levels hr hl j)
    (strongGap levels j) (O.allConeFullBoundaryPaths_boring B n R levels hr hl hR j)

/-- The original ambient path keeps every actual chosen cone boundary endpoint. -/
theorem allConeOriginalBoundaryPaths_endpoint (j : Nat)
    (a : Fin ((O.allLevelConeModel B n).ordered.width (levels j + 1)))
    (z : Fin ((O.allLevelConeModel B n).ordered.width ((levels j + 1) + strongGap levels j)))
    (hz : ((O.allLevelConeModel B n).ordered.strongBoundaryMap (O.allLevelConeModel B n).boringSystem
      R levels hr j (strongGap levels j) (strongGap_eq levels hl j)).endpoint a = some z) :
    HEq ((O.allConeOriginalBoundaryPaths B n R levels hr hl j).node a (strongGap levels j)) z := by
  exact (O.allLevelUnlabelPaths_node B n (levels j + 1)
    (O.allConeFullBoundaryPaths B n R levels hr hl j) a (strongGap levels j)).trans
      (heq_of_eq (O.allConeFullBoundaryPaths_endpoint B n R levels hr hl j a z hz))

/-- The cone product's root and boundary paths define an ambient graft. -/
noncomputable def allConePathGraft : ∀ i, StrongSubtree (T i) :=
  O.protectedPathGraft B n levels hl (O.allConeOriginalRootTuple B n R levels hr hl hR)
    (O.allConeOriginalBoundaryPaths B n R levels hr hl)

theorem allConePathGraft_levels :
    ∀ i, (O.allConePathGraft B n R levels hr hl hR i).levels = ProtectedInitialLevels.levels n levels :=
  O.protectedPathGraft_levels B n levels hl (O.allConeOriginalRootTuple B n R levels hr hl hR)
    (O.allConeOriginalBoundaryPaths B n R levels hr hl)

/-- The ambient graft is a boring synchronized strong product. -/
theorem allConePathGraft_boring :
    O.BoringStrongProduct B (O.allConePathGraft B n R levels hr hl hR)
      (ProtectedInitialLevels.levels n levels) (O.allConePathGraft_levels B n R levels hr hl hR)
      (ProtectedInitialLevels.levels_strictMono n levels hl) :=
  O.protectedPathGraft_boring B n levels hl (O.allConeOriginalRootTuple B n R levels hr hl hR)
    (O.allConeOriginalBoundaryPaths B n R levels hr hl) (O.allConeOriginalBoundaryPaths_boring B n R levels hr hl hR)

/-- The entire original finite prefix below level `n` is fixed. -/
theorem allConePathGraft_prefix :
    ∀ i, r n (O.allConePathGraft B n R levels hr hl hR i) = r n (identityStrongSubtree (T i)) :=
  O.protectedPathGraft_prefix B n levels hl (O.allConeOriginalRootTuple B n R levels hr hl hR)
    (O.allConeOriginalBoundaryPaths B n R levels hr hl)

end OrderedForest
end BoringMilliken
