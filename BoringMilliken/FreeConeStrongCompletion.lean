import BoringMilliken.FreeConeCompletion
import BoringMilliken.SelectedForestPaths

/-! # Ambient strong products from completed free-cone gaps

Complete every chosen free gap in the original forest, and use the existing
strong-tree path construction to obtain an actual boring strong product.
The selected free paths and all default paths to their left are retained.
`FreeConeProductCompletion` supplies these data for an actual strong cone
product and protects a fixed initial prefix. Grafting at an arbitrary ambient
level and fusion remain separate obligations.
-/
namespace BoringMilliken
namespace OrderedForest
open LevelEvolution

variable {d : Nat} {T : Forest d} (O : OrderedForest T) (B : O.BoringSystem)
  (levels : Nat → Nat) (hlevels : StrictMono levels)
  (root : O.BoringProductTuple B (levels 0))
  (F : (O.toLevelEvolution B).FreeConeSelection)
  (P : ∀ n, (F.unconditionedEvolution.tail (levels n + 1)).PathFamily)
  (A : ∀ n, Fin ((F.unconditionedEvolution.tail (levels n + 1)).width 0) → Prop)

/-- Complete each free gap simultaneously on the actual ambient source level. -/
noncomputable def freeCompletedStrongPaths (n : Nat) :
    ((O.toLevelEvolution B).tail (levels n + 1)).PathFamily :=
  F.completedFreePaths (levels n + 1) (P n) (A n)

/-- The completed gaps determine actual synchronized strong subtrees. -/
noncomputable def freeCompletedStrongProduct : ∀ i, Milliken.GeneralTree.StrongSubtree (T i) :=
  O.selectedForestPaths B levels hlevels root (O.freeCompletedStrongPaths B levels F P A)

theorem freeCompletedStrongProduct_levels :
    ∀ i, (O.freeCompletedStrongProduct B levels hlevels root F P A i).levels = levels :=
  O.selectedForestPaths_levels B levels hlevels root (O.freeCompletedStrongPaths B levels F P A)

/-- Joint boringness of the selected free gaps gives an actual boring
strong product, without any independence hypothesis. -/
theorem freeCompletedStrongProduct_boring
    (hP : ∀ n, (P n).Boring (A n) (strongGap levels n)) :
    O.BoringStrongProduct B (O.freeCompletedStrongProduct B levels hlevels root F P A) levels
      (O.freeCompletedStrongProduct_levels B levels hlevels root F P A) hlevels := by
  apply O.selectedForestPaths_boring B levels hlevels root (O.freeCompletedStrongPaths B levels F P A)
  intro n
  exact F.completedFreePaths_boring (levels n + 1) (P n) (A n) (strongGap levels n) (hP n)

/-- Every prescribed selected free path survives each completed gap. -/
theorem freeCompletedStrongPaths_selected (n : Nat)
    (a : Fin ((F.unconditionedEvolution.tail (levels n + 1)).width 0)) (ha : A n a)
    (k : Nat) (hk : k ≤ strongGap levels n) :
    (O.freeCompletedStrongPaths B levels F P A n).node ((F.index (levels n + 1)).index a) k =
      (F.index ((levels n + 1) + k)).index ((P n).node a k) :=
  F.completedFreePaths_selected (levels n + 1) (P n) (A n) a ha (strongGap levels n) k hk

/-- Every source to the left of the active free paths follows its original
ambient default path through the entire gap. -/
theorem freeCompletedStrongPaths_left (n : Nat)
    (t : Fin (((O.toLevelEvolution B).tail (levels n + 1)).width 0))
    (ht : ∀ a, A n a → t < (F.index (levels n + 1)).index a)
    (k : Nat) (hk : k ≤ strongGap levels n) :
    (O.freeCompletedStrongPaths B levels F P A n).node t k =
      ((O.toLevelEvolution B).tail (levels n + 1)).defaultPath t k :=
  F.completedFreePaths_left (levels n + 1) (P n) (A n) t ht (strongGap levels n) k hk

/-- A generated strong-product boundary to the left of the selected free
paths is exactly the original ambient default continuation. -/
theorem freeCompletedStrongProduct_boundary_default (n : Nat)
    (t : Fin (((O.toLevelEvolution B).tail (levels n + 1)).width 0))
    (ht : ∀ a, A n a → t < (F.index (levels n + 1)).index a)
    (z : Fin (O.width ((levels n + 1) + strongGap levels n)))
    (hz : (O.strongBoundaryMap B (O.freeCompletedStrongProduct B levels hlevels root F P A)
      levels (O.freeCompletedStrongProduct_levels B levels hlevels root F P A) n
      (strongGap levels n) (strongGap_eq levels hlevels n)).endpoint t = some z) :
    ((O.toLevelEvolution B).tail (levels n + 1)).defaultPath t (strongGap levels n) = z := by
  have he := O.selectedForestPaths_boundary_endpoint B levels hlevels root
    (O.freeCompletedStrongPaths B levels F P A) n t z hz
  have hd := O.freeCompletedStrongPaths_left B levels F P A n t ht
    (strongGap levels n) (le_refl _)
  exact hd.symm.trans he

/-- If a selected free source is on the generated product's boundary, the
prescribed free endpoint is a node of the actual generated strong product. -/
theorem freeCompletedStrongProduct_selected_mem (n : Nat)
    (a : Fin ((F.unconditionedEvolution.tail (levels n + 1)).width 0)) (ha : A n a)
    (hboundary : O.strongBoundary B (O.freeCompletedStrongProduct B levels hlevels root F P A)
      levels n ((F.index (levels n + 1)).index a)) :
    let gap := strongGap levels n
    let z := (F.index ((levels n + 1) + gap)).index ((P n).node a gap)
    let S := O.freeCompletedStrongProduct B levels hlevels root F P A
    (O.enum ((levels n + 1) + gap) z).2.1 ∈
      (S (O.enum ((levels n + 1) + gap) z).1).carrier := by
  have hmem := O.selectedForestPaths_boundary_mem B levels hlevels root
    (O.freeCompletedStrongPaths B levels F P A) n ((F.index (levels n + 1)).index a) hboundary
  have he := O.freeCompletedStrongPaths_selected B levels F P A n a ha
    (strongGap levels n) (le_refl _)
  dsimp only at hmem
  rw [he] at hmem
  exact hmem

end OrderedForest
end BoringMilliken
